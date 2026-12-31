/-
  CheriProofs/MemAndFetchSafety.lean

  Formal verification of RISC-V CHERI (RVY64D) non-capability data memory safety,
  CBO bounds/fault semantics, instruction fetch CHERI bounds, and `SC.Y`
  (`execute_StoreCondCap`) — tag metadata proofs (`__ReadRAM_Meta` / `__WriteRAM_Meta`)
  live in `CheriProofs.Memory.MemorySubsystem`:

  1. Non-capability data & CBO address checking (`ext_data_get_addr`, `ext_pma_check`):
     - `ext_data_get_addr_valid_spec`: Complete characterization across all 6 valid
       `AccessType`s (`Read Data`, `Write Data`, `ReadWrite (Data, Data)`,
       `Cache CleanFlush`, `Cache Inval`, `Cache Zero`):
       state invariance, exact authorizing capability, exact permissions (`R`, `W`, or both),
       exact bounds (`anyByteInCapBounds` for `CBO.CLEAN`/`FLUSH` vs full `inCapBounds`
       for load/store/AMO/`CBO.INVAL`/`CBO.ZERO`), and exact error cause & faulting address
       (`CapCheckType_Ld` vs `CapCheckType_St`; `newAddr - offset` for CBOs vs `newAddr`).
     - `ext_data_get_addr_invalid_acc_err`: All 4 invalid `AccessType`s (`InstructionFetch`,
       `Read Tagged`, `Write Tagged`, `ReadWrite` with `Tagged`) fail with `internal_error`.
     - `ext_pma_check_iff`: Exact iff characterization of PMA taggable-write access faults.
  2. Instruction fetch CHERI checks (`cheri_fetch_addr_check`, `ext_fetch_check_pc`, `fetch`):
     - `cheri_fetch_addr_check_debug_bypass`: Debug mode bypasses fetch capability checks.
     - `cheri_fetch_addr_check_ok_spec` & `cheri_fetch_addr_check_upper_parcel_spec`:
       Exact lower- and upper-parcel bounds checks.
     - `ext_fetch_check_pc_ok_spec`: Exact `PCC` check for both lower and upper 16-bit parcels.
     - `fetch_ext_error_short_circuits`, `fetch_rvc_or_base_requires_pcc_bounds`:
       End-to-end `fetch ()` bounds guarantees (covering both `[pc, pc+2)` and `[pc+2, pc+4)`
       against the same executing `PCC` and state `s` for 32-bit instructions).
  3. `SC.Y` (`execute_StoreCondCap`):
     - `execute_StoreCondCap_cap_error_traps`: Unauthorized/unaligned `SC.Y` traps before
       translation, reservation check, `rd` write, or RAM write.
     - `execute_StoreCondCap_reservation_miss`: On reservation miss, writes `1` to `rd`,
       cancels reservation, returns `RETIRE_SUCCESS`, and never writes RAM.
     - `execute_StoreCondCap_no_C_uses_data_write`: Without `C` permission on the
       authorizing capability, `SC.Y` clears the tag before translation (`Write Data`,
       never `Write Tagged`).
-/

import CheriProofs.Memory.MemorySafety
import LeanRV64D.RiscvFetch

namespace CheriProofs

open LeanRV64D
open LeanRV64D.Functions
open Sail
open CapCheckType virtaddr physaddr Ext_FetchAddr_Check FetchResult CapAccessType AccessType ExecutionResult ext_access_type

theorem pureSail_anyByteInCapBounds (c : Capability) (a : BitVec 64) (w : Nat) :
    PureSail (anyByteInCapBounds c a w) :=
  PureSail.bind (PureSail.assert _ _) fun _ _ =>
    PureSail.bind (pureSail_getCapBounds c) fun opt _ => by cases opt <;> exact PureSail.pure trivial

theorem anyByteInCapBounds_zero_len_false (cap : Capability) (addr : BitVec 64) (size base : Nat)
    (_hsize : size > 0) (hb : capBounds cap = some (base, base)) (_hlt : base < 2 ^ 64) :
    ∀ s res s', (anyByteInCapBounds cap addr size).run s = EStateM.Result.ok res s' → res = false := by
  intro s res s' hrun
  unfold anyByteInCapBounds at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => opt, s1, hgb
  have hopt := (pureSail_getCapBounds cap s opt s1 hgb).2.1
  rw [hb] at hopt; subst hopt; obtain ⟨rfl, _⟩ := pure_ok_iff.mp hrun
  have hinf : decodedBoundsInfinite base base = false := by
    unfold decodedBoundsInfinite; simp only [Functions.xlen, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases hz : base = 0
    · right; subst hz; decide
    · left; exact hz
  simp [hinf]

private theorem orM_validAddr_capBoundsInfinite_stateEq {a : Bool} {c : Capability} {s s' : State}
    (h : ((Pure.pure a : SailM Bool) <||> capBoundsInfinite c).run s = EStateM.Result.ok true s') : s' = s := by
  rcases orM_ok_true h with h1 | ⟨_, h1, h2⟩
  · exact (pure_ok_iff.mp h1).2.symm
  · rw [← (pure_ok_iff.mp h1).2] at h2; exact (pureSail_capBoundsInfinite c).stateEq h2

theorem cheri_fetch_addr_check_ok_spec (addr : BitVec 64) (auth_cap : Capability) (len : Nat) :
    ∀ s vaddr s', s.regs.get? Register.debug_mode_active = some false →
      (cheri_fetch_addr_check addr addr auth_cap len).run s =
        EStateM.Result.ok (Ext_FetchAddr_Check.Ext_FetchAddr_OK vaddr) s' →
      s' = s ∧ vaddr = virtaddr.Virtaddr addr ∧
      capTaggedAndNotMalformed auth_cap = true ∧ capIsSealed auth_cap = false ∧
      (canX auth_cap).run s = EStateM.Result.ok true s ∧
      (inCapBounds auth_cap addr len).run s = EStateM.Result.ok true s := by
  intro s vaddr s' hdbg hrun
  unfold cheri_fetch_addr_check at hrun
  sail_step hrun => dbg, s0, hrd; obtain ⟨hget, hs0⟩ := readReg_ok_elim hrd; rw [hs0] at hrun
  rw [hdbg] at hget; cases hget; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hrun
  sail_step hrun => okCond, s1, hcond
  cases okCond with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    obtain ⟨htm, h1⟩ := andM_pure_ok_true hcond
    obtain ⟨hns, h2⟩ := andM_pure_ok_true h1
    obtain ⟨sc, hx, h3⟩ := andM_ok_true h2
    have hsc := (pureSail_canX auth_cap).stateEq hx; rw [hsc] at hx h3
    obtain ⟨sd, hd1, hinb⟩ := andM_ok_true h3; rw [orM_validAddr_capBoundsInfinite_stateEq hd1] at hinb
    have hs1 := (pureSail_inCapBounds auth_cap _ _).stateEq hinb; rw [hs1] at hinb hrun
    obtain ⟨hv, hs'⟩ := pure_ok_iff.mp hrun
    exact ⟨hs'.symm, by cases hv; rfl, htm, by simpa [Functions.not] using hns, hx, hinb⟩

/-! ### 1. Complete `ext_data_get_addr` Characterization & `ext_pma_check` -/

/-- The 6 architecturally valid data/cache `AccessType`s accepted by `ext_data_get_addr`. -/
def isValidDataAccessType : AccessType ext_access_type → Prop
  | .Read .Data => True
  | .Write .Data => True
  | .ReadWrite (.Data, .Data) => True
  | .Cache .CleanFlush => True
  | .Cache .Inval => True
  | .Cache .Zero => True
  | _ => False

/-- Required CHERI permission predicate for each valid data/cache `AccessType`. -/
def dataAccessRequiredPerms (acc : AccessType ext_access_type) (auth_val : Capability) (s : State) : Prop :=
  match acc with
  | .Read .Data => (canR auth_val).run s = .ok true s
  | .Write .Data => (canW auth_val).run s = .ok true s
  | .ReadWrite (.Data, .Data) =>
      (canR auth_val).run s = .ok true s ∧ (canW auth_val).run s = .ok true s
  | .Cache .CleanFlush =>
      (canR auth_val).run s = .ok true s ∧ (canW auth_val).run s = .ok true s
  | .Cache .Inval =>
      (canR auth_val).run s = .ok true s ∧ (canW auth_val).run s = .ok true s
  | .Cache .Zero => (canW auth_val).run s = .ok true s
  | _ => True

/-- Required CHERI bounds predicate for each valid data/cache `AccessType`:
    - `CBO.CLEAN` / `CBO.FLUSH` (`Cache CleanFlush`): at least one byte in bounds (`anyByteInCapBounds`).
    - All other valid accesses (load, store, AMO, `CBO.INVAL`, `CBO.ZERO`): full range in bounds (`inCapBounds`). -/
def dataAccessRequiredBounds (acc : AccessType ext_access_type) (auth_val : Capability)
    (addr : BitVec 64) (width : Nat) (s : State) : Prop :=
  match acc with
  | .Cache .CleanFlush => (anyByteInCapBounds auth_val addr width).run s = .ok true s
  | _ => (inCapBounds auth_val addr width).run s = .ok true s

/-- Exact CHERI exception cause on `ext_data_get_addr` failure:
    `CapCheckType_Ld` for `Read Data`, `CapCheckType_St` for all other valid access types. -/
def dataAccessFaultCause : AccessType ext_access_type → CapCheckType
  | .Read .Data => CapCheckType_Ld ()
  | _ => CapCheckType_St ()

/-- Exact CHERI faulting address (`xtval`) on `ext_data_get_addr` failure:
    `newAddr - offset` for all 3 CBO operations, `newAddr` for loads/stores/AMOs. -/
def dataAccessFaultAddr (acc : AccessType ext_access_type) (newAddr offset : BitVec 64) : virtaddr :=
  match acc with
  | .Cache _ => Virtaddr (newAddr - offset)
  | _ => Virtaddr newAddr

/-- **Complete `ext_data_get_addr` Specification Across All 6 Valid Access Types**:
    Whenever `ext_data_get_addr base_reg offset acc width` succeeds on any valid data/cache
    access type `acc`, returning `res` and state `s'`:
    1. `s' = s` (read-only — never mutates architectural state).
    2. There exists `(auth_val, Virtaddr newAddr)` returned by `get_cheri_mode_cap_addr base_reg offset`.
    3. If `res = Ext_DataAddr_OK (Virtaddr a)`:
       - `a = newAddr`,
       - `auth_val` is tagged, not malformed, and unsealed,
       - `dataAccessRequiredPerms acc auth_val s` holds, and
       - `dataAccessRequiredBounds acc auth_val newAddr width s` holds.
    4. If `res = Ext_DataAddr_Error err`:
       - `err.cause = dataAccessFaultCause acc` and
       - `err.addr = dataAccessFaultAddr acc newAddr offset`. -/
theorem ext_data_get_addr_valid_spec (base_reg : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat) (hvalid : isValidDataAccessType acc)
    (s : State) (res : Ext_DataAddr_Check ExtDataErr) (s' : State)
    (hrun : (ext_data_get_addr base_reg offset acc width).run s = .ok res s') :
    s' = s ∧
    ∃ auth_val newAddr,
      (get_cheri_mode_cap_addr base_reg offset).run s = .ok (auth_val, Virtaddr newAddr) s ∧
      match res with
      | .Ext_DataAddr_OK (Virtaddr a) =>
          a = newAddr ∧
          capTaggedAndNotMalformed auth_val = true ∧
          capIsSealed auth_val = false ∧
          dataAccessRequiredPerms acc auth_val s ∧
          dataAccessRequiredBounds acc auth_val newAddr width s
      | .Ext_DataAddr_Error err =>
          err.cause = dataAccessFaultCause acc ∧
          err.addr = dataAccessFaultAddr acc newAddr offset := by
  unfold ext_data_get_addr at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  cases vaddr with | Virtaddr newAddr =>
  have hs1 := stateEq_get_cheri_mode_cap_addr base_reg offset s (auth_val, Virtaddr newAddr) s1 hga
  rw [hs1] at hga hrun
  dsimp only at hrun
  have hcond_se : ∀ (hr hw anyb : Bool) s_c b s_c',
      (((pure (capTaggedAndNotMalformed auth_val) : SailM Bool) <&&>
        ((pure (Functions.not (capIsSealed auth_val)) : SailM Bool) <&&>
          ((pure hr : SailM Bool) <&&>
            ((pure hw : SailM Bool) <&&>
              (((pure (validAddrRange newAddr width) : SailM Bool) <||> capBoundsInfinite auth_val) <&&>
                (anyByteInCapBounds auth_val newAddr width <&&>
                  ((pure anyb : SailM Bool) <||> inCapBounds auth_val newAddr width)))))))).run s_c = .ok b s_c' →
      s_c' = s_c := by
    intro hr hw anyb
    refine StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
      (StateEq.andM (StateEq.pure _) (StateEq.andM (StateEq.pure _)
        (StateEq.andM (StateEq.orM (StateEq.pure _) (pureSail_capBoundsInfinite auth_val).toStateEq)
          (StateEq.andM (pureSail_anyByteInCapBounds auth_val newAddr width).toStateEq
            (StateEq.orM (StateEq.pure _) (pureSail_inCapBounds auth_val newAddr width).toStateEq))))))
  have hcond_ok : ∀ (hr hw anyb : Bool) s_c s_c',
      (((pure (capTaggedAndNotMalformed auth_val) : SailM Bool) <&&>
        ((pure (Functions.not (capIsSealed auth_val)) : SailM Bool) <&&>
          ((pure hr : SailM Bool) <&&>
            ((pure hw : SailM Bool) <&&>
              (((pure (validAddrRange newAddr width) : SailM Bool) <||> capBoundsInfinite auth_val) <&&>
                (anyByteInCapBounds auth_val newAddr width <&&>
                  ((pure anyb : SailM Bool) <||> inCapBounds auth_val newAddr width)))))))).run s_c = .ok true s_c' →
      capTaggedAndNotMalformed auth_val = true ∧
      capIsSealed auth_val = false ∧
      hr = true ∧ hw = true ∧
      (anyByteInCapBounds auth_val newAddr width).run s_c = .ok true s_c ∧
      (anyb = false → (inCapBounds auth_val newAddr width).run s_c = .ok true s_c) := by
    intro hr hw anyb s_c s_c' h
    obtain ⟨htm, h1⟩ := andM_pure_ok_true h
    obtain ⟨hns, h2⟩ := andM_pure_ok_true h1
    obtain ⟨hhr, h3⟩ := andM_pure_ok_true h2
    obtain ⟨hhw, h4⟩ := andM_pure_ok_true h3
    obtain ⟨se, he1, h5⟩ := andM_ok_true h4
    have hse : se = s_c := (StateEq.orM (StateEq.pure _) (pureSail_capBoundsInfinite auth_val).toStateEq) s_c true se he1
    rw [hse] at h5
    obtain ⟨sf, hf1, h6⟩ := andM_ok_true h5
    have hsf := (pureSail_anyByteInCapBounds auth_val newAddr width).stateEq hf1
    rw [hsf] at hf1 h6
    refine ⟨htm, by simpa [Functions.not] using hns, hhr, hhw, hf1, fun hany => ?_⟩
    rw [hany, orM_pure_false] at h6
    have hs_c' := (pureSail_inCapBounds auth_val newAddr width).stateEq h6
    rw [hs_c'] at h6; exact h6
  have hfinish : ∀ (hr hw anyb : Bool) (cause : CapCheckType) (faddr : virtaddr),
      ((do
        if (← ((pure (capTaggedAndNotMalformed auth_val) : SailM Bool) <&&>
            ((pure (Functions.not (capIsSealed auth_val)) : SailM Bool) <&&>
              ((pure hr : SailM Bool) <&&>
                ((pure hw : SailM Bool) <&&>
                  (((pure (validAddrRange newAddr width) : SailM Bool) <||> capBoundsInfinite auth_val) <&&>
                    (anyByteInCapBounds auth_val newAddr width <&&>
                      ((pure anyb : SailM Bool) <||> inCapBounds auth_val newAddr width)))))))) = true
        then pure (Ext_DataAddr_Check.Ext_DataAddr_OK (Virtaddr newAddr))
        else pure (Ext_DataAddr_Check.Ext_DataAddr_Error { cause := cause, addr := faddr })) :
          SailM (Ext_DataAddr_Check ExtDataErr)).run s = .ok res s' →
      s' = s ∧
      match res with
      | .Ext_DataAddr_OK (Virtaddr a) =>
          a = newAddr ∧ capTaggedAndNotMalformed auth_val = true ∧ capIsSealed auth_val = false ∧
          hr = true ∧ hw = true ∧
          (anyByteInCapBounds auth_val newAddr width).run s = .ok true s ∧
          (anyb = false → (inCapBounds auth_val newAddr width).run s = .ok true s)
      | .Ext_DataAddr_Error err => err.cause = cause ∧ err.addr = faddr := by
    intro hr hw anyb cause faddr hf
    sail_step hf => okCond, sc, hcond
    rw [hcond_se hr hw anyb s okCond sc hcond] at hf
    cases okCond with
    | false =>
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hf; subst hres
      exact ⟨hs'.symm, rfl, rfl⟩
    | true =>
      obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hf; subst hres
      obtain ⟨htm, hns, hhr, hhw, hany, hinb⟩ := hcond_ok hr hw anyb s sc hcond
      exact ⟨hs'.symm, rfl, htm, hns, hhr, hhw, hany, hinb⟩
  -- Dispatch the 6 valid AccessTypes
  cases acc with
  | InstructionFetch _ => cases hvalid
  | Read rt =>
    cases rt with | Tagged => cases hvalid | Data =>
    simp only [bind_assoc] at hrun
    sail_step hrun => hasR, s2, hr; have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
    simp only [pure_bind, bits_of_virtaddr] at hrun
    obtain ⟨hs', hres⟩ := hfinish hasR true false _ _ hrun
    refine ⟨hs', auth_val, newAddr, hga, ?_⟩
    cases res with
    | Ext_DataAddr_Error _ => exact hres
    | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, rfl, _, _, hinb⟩ := hres; exact ⟨rfl, htm, hns, hr, hinb rfl⟩
  | Write wt =>
    cases wt with | Tagged => cases hvalid | Data =>
    simp only [bind_assoc] at hrun
    sail_step hrun => hasW, s2, hw; have hs2 := (pureSail_canW auth_val).stateEq hw; rw [hs2] at hw hrun
    simp only [pure_bind, bits_of_virtaddr] at hrun
    obtain ⟨hs', hres⟩ := hfinish true hasW false _ _ hrun
    refine ⟨hs', auth_val, newAddr, hga, ?_⟩
    cases res with
    | Ext_DataAddr_Error _ => exact hres
    | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, _, rfl, _, hinb⟩ := hres; exact ⟨rfl, htm, hns, hw, hinb rfl⟩
  | ReadWrite rw_t =>
    cases rw_t with | mk rt wt =>
    cases rt with | Tagged => cases hvalid | Data =>
    cases wt with | Tagged => cases hvalid | Data =>
    simp only [bind_assoc] at hrun
    sail_step hrun => hasR, s2, hr; have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
    sail_step hrun => hasW, s3, hw; have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
    simp only [pure_bind, bits_of_virtaddr] at hrun
    obtain ⟨hs', hres⟩ := hfinish hasR hasW false _ _ hrun
    refine ⟨hs', auth_val, newAddr, hga, ?_⟩
    cases res with
    | Ext_DataAddr_Error _ => exact hres
    | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, rfl, rfl, _, hinb⟩ := hres; exact ⟨rfl, htm, hns, ⟨hr, hw⟩, hinb rfl⟩
  | Cache ct =>
    cases ct with
    | CleanFlush =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasR, s2, hr; have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
      sail_step hrun => hasW, s3, hw; have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      obtain ⟨hs', hres⟩ := hfinish hasR hasW true _ _ hrun
      refine ⟨hs', auth_val, newAddr, hga, ?_⟩
      cases res with
      | Ext_DataAddr_Error _ => exact hres
      | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, rfl, rfl, hany, _⟩ := hres; exact ⟨rfl, htm, hns, ⟨hr, hw⟩, hany⟩
    | Inval =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasR, s2, hr; have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
      sail_step hrun => hasW, s3, hw; have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      obtain ⟨hs', hres⟩ := hfinish hasR hasW false _ _ hrun
      refine ⟨hs', auth_val, newAddr, hga, ?_⟩
      cases res with
      | Ext_DataAddr_Error _ => exact hres
      | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, rfl, rfl, _, hinb⟩ := hres; exact ⟨rfl, htm, hns, ⟨hr, hw⟩, hinb rfl⟩
    | Zero =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasW, s2, hw; have hs2 := (pureSail_canW auth_val).stateEq hw; rw [hs2] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      obtain ⟨hs', hres⟩ := hfinish true hasW false _ _ hrun
      refine ⟨hs', auth_val, newAddr, hga, ?_⟩
      cases res with
      | Ext_DataAddr_Error _ => exact hres
      | Ext_DataAddr_OK v => cases v; obtain ⟨rfl, htm, hns, _, rfl, _, hinb⟩ := hres; exact ⟨rfl, htm, hns, hw, hinb rfl⟩

/-- **Invalid `AccessType`s Always Error in `ext_data_get_addr`**:
    `InstructionFetch`, `Read Tagged`, `Write Tagged`, and any `ReadWrite` with `Tagged`
    NEVER succeed in `ext_data_get_addr` (they always raise `internal_error`). -/
theorem ext_data_get_addr_invalid_acc_err (base_reg : regidx) (offset : BitVec 64)
    (acc : AccessType ext_access_type) (width : Nat) (hinv : ¬ isValidDataAccessType acc)
    (s : State) (res : Ext_DataAddr_Check ExtDataErr) (s' : State)
    (hrun : (ext_data_get_addr base_reg offset acc width).run s = .ok res s') : False := by
  unfold ext_data_get_addr at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => ⟨auth_val, vaddr⟩, s1, hga
  cases acc with
  | InstructionFetch _ =>
    sail_step hrun => _, _, herr; unfold internal_error at herr; cases herr
  | Read rt =>
    cases rt with
    | Data => exact hinv trivial
    | Tagged => sail_step hrun => _, _, herr; unfold internal_error at herr; cases herr
  | Write wt =>
    cases wt with
    | Data => exact hinv trivial
    | Tagged => sail_step hrun => _, _, herr; unfold internal_error at herr; cases herr
  | ReadWrite rw_t =>
    cases rw_t with | mk rt wt =>
    cases rt with
    | Data =>
      cases wt with
      | Data => exact hinv trivial
      | Tagged => sail_step hrun => _, _, herr; unfold internal_error at herr; cases herr
    | Tagged => sail_step hrun => _, _, herr; unfold internal_error at herr; cases herr
  | Cache ct =>
    cases ct <;> exact hinv trivial

/-- **Exact `ext_pma_check` Specification**:
    `ext_pma_check` rejects an access iff the region is non-taggable, configured to
    raise access faults on tagged writes, and the access is a tagged write. -/
theorem ext_pma_check_iff (acc : AccessType ext_access_type) (attr : LeanRV64D.PMA) :
    ext_pma_check acc attr = false ↔
      attr.taggable = false ∧ attr.taggableAccessFaults = true ∧ isTaggedWrite acc = true := by
  unfold ext_pma_check Functions.not
  cases attr.taggable <;> cases attr.taggableAccessFaults <;> cases isTaggedWrite acc <;> simp

/-! ### 2. Instruction Fetch CHERI Bounds (`cheri_fetch_addr_check`, `ext_fetch_check_pc`, `fetch`) -/

/-- **Debug Mode Bypass in `cheri_fetch_addr_check`**:
    When `debug_mode_active = true`, `cheri_fetch_addr_check` unconditionally returns
    `Ext_FetchAddr_OK (Virtaddr addr)` without modifying state. -/
theorem cheri_fetch_addr_check_debug_bypass (start_addr addr : BitVec 64)
    (auth_cap : Capability) (len : Nat) (s : State)
    (hdbg : s.regs.get? Register.debug_mode_active = some true) :
    (cheri_fetch_addr_check start_addr addr auth_cap len).run s =
      .ok (Ext_FetchAddr_OK (Virtaddr addr)) s := by
  unfold cheri_fetch_addr_check
  have hr : (readReg Register.debug_mode_active).run s = .ok true s := by
    sail_run_simp; simp only [hdbg]; rfl
  rw [esm_bind_ok hr]; rfl

/-- **Upper-Parcel (`start_addr ≠ addr`) Specification of `cheri_fetch_addr_check`**:
    Complementing `cheri_fetch_addr_check_ok_spec` (for `start_addr = addr`),
    when `debug_mode_active = false` and `start_addr ≠ addr`, `cheri_fetch_addr_check`
    returns `Ext_FetchAddr_OK (Virtaddr a)` ONLY IF `s' = s`, `a = addr`, and
    `inCapBounds auth_cap addr len = true` (every byte in `[addr, addr + len)` is within bounds). -/
theorem cheri_fetch_addr_check_upper_parcel_spec (start_addr addr : BitVec 64)
    (auth_cap : Capability) (len : Nat) (s : State) (vaddr : virtaddr) (s' : State)
    (hne : start_addr ≠ addr)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (cheri_fetch_addr_check start_addr addr auth_cap len).run s =
      .ok (Ext_FetchAddr_OK vaddr) s') :
    s' = s ∧ vaddr = Virtaddr addr ∧
    (inCapBounds auth_cap addr len).run s = .ok true s ∧
    ∃ b t, capBounds auth_cap = some (b, t) ∧
      ((b ≤ addr.toNat ∧ addr.toNat + len ≤ min t (2 ^ 64)) ∨ (b = 0 ∧ 2 ^ 64 ≤ t)) := by
  unfold cheri_fetch_addr_check at hrun
  sail_step hrun => dbg, s0, hrd; obtain ⟨hget, hs0⟩ := readReg_ok_elim hrd; rw [hs0] at hrun
  rw [hdbg] at hget; cases hget
  have hbeq : (start_addr == addr) = false := beq_false_of_ne hne
  simp only [Bool.false_eq_true, ↓reduceIte, hbeq] at hrun
  sail_step hrun => okCond, s1, hcond
  cases okCond with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    obtain ⟨hv, hs1'⟩ := pure_ok_iff.mp hrun
    obtain ⟨sd, hd1, hinb⟩ := andM_ok_true hcond
    have hsd : sd = s :=
      (StateEq.orM (StateEq.pure _) (pureSail_capBoundsInfinite auth_cap).toStateEq) s true sd hd1
    rw [hsd] at hinb
    have hs1 := (pureSail_inCapBounds auth_cap addr len).stateEq hinb
    rw [hs1] at hinb hs1'
    obtain ⟨_, hbnd, _⟩ := pureSail_inCapBounds_spec auth_cap addr len s true s hinb
    exact ⟨hs1'.symm, by cases hv; rfl, hinb, hbnd rfl⟩

/-- **Exact `ext_fetch_check_pc` Specification**:
    Outside debug mode, `ext_fetch_check_pc start_pc pc` is read-only and on
    `Ext_FetchAddr_OK vaddr` guarantees `vaddr = Virtaddr pc` AND:
    - If `start_pc = pc` (lower 16-bit parcel): `PCC` is tagged, not malformed, unsealed,
      executable (`canX PCC = true`), and `inCapBounds PCC pc 2 = true`.
    - If `start_pc ≠ pc` (upper 16-bit parcel): `inCapBounds PCC pc 2 = true`. -/
theorem ext_fetch_check_pc_ok_spec (start_pc pc : BitVec 64) (s : State) (vaddr : virtaddr) (s' : State)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (ext_fetch_check_pc start_pc pc).run s = .ok (Ext_FetchAddr_OK vaddr) s') :
    s' = s ∧ vaddr = Virtaddr pc ∧
    ∃ pcc, s.regs.get? Register.PCC = some pcc ∧
      (inCapBounds pcc pc 2).run s = .ok true s ∧
      (∃ b t, capBounds pcc = some (b, t) ∧
        ((b ≤ pc.toNat ∧ pc.toNat + 2 ≤ min t (2 ^ 64)) ∨ (b = 0 ∧ 2 ^ 64 ≤ t))) ∧
      (start_pc = pc →
        capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
        (canX pcc).run s = .ok true s) := by
  unfold ext_fetch_check_pc at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => pcc, s1, hpcc; obtain ⟨hget_pcc, hs1⟩ := readReg_ok_elim hpcc; rw [hs1] at hrun
  by_cases heq : start_pc = pc
  · subst heq
    obtain ⟨hs', hv, htm, hns, hcanx, hinb⟩ := cheri_fetch_addr_check_ok_spec start_pc pcc 2 s vaddr s' hdbg hrun
    obtain ⟨_, hbnd, _⟩ := pureSail_inCapBounds_spec pcc start_pc 2 s true s hinb
    exact ⟨hs', hv, pcc, hget_pcc, hinb, hbnd rfl, fun _ => ⟨htm, hns, hcanx⟩⟩
  · obtain ⟨hs', hv, hinb, hbnd⟩ := cheri_fetch_addr_check_upper_parcel_spec start_pc pc pcc 2 s vaddr s' heq hdbg hrun
    exact ⟨hs', hv, pcc, hget_pcc, hinb, hbnd, fun h => absurd h heq⟩

/-- **End-to-End `fetch` Short-Circuit on CHERI Fetch Error**:
    When `ext_fetch_check_pc pc pc` fails with `Ext_FetchAddr_Ext_Error ()`, `fetch ()`
    immediately returns `F_Ext_Error ()` without translating or reading memory. -/
theorem fetch_ext_error_short_circuits (s : State) (pc : BitVec 64)
    (hpc : s.regs.get? Register.PC = some pc)
    (herr : (ext_fetch_check_pc pc pc).run s = .ok (Ext_FetchAddr_Ext_Error ()) s) :
    (fetch ()).run s = .ok (F_Ext_Error ()) s := by
  unfold fetch get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hr : (readReg Register.PC).run s = .ok pc s := readReg_eval hpc
  rw [esm_bind_ok hr, esm_bind_ok hr, esm_bind_ok herr]; rfl

/-- **End-to-End `fetch` PCC Bounds for Compressed (`F_RVC`) and 32-Bit (`F_Base`) Instructions
    (BOTH Svade AND Svadu)**:
    Outside debug mode, if `fetch ()` succeeds returning either `F_RVC ilo` or `F_Base inst`:
    1. `fetch ()` preserves all 43 capability registers, `PC`, and `debug_mode_active`
       (under Svadu, `translateAddr` may update a PTE's `A` bit in RAM and update `Register.tlb`).
    2. At state `s`, `PCC` is tagged, not malformed, unsealed, executable (`canX PCC = true`),
       and the lower 16-bit parcel `[PC, PC + 2)` satisfies `inCapBounds PCC PC 2`.
    3. For a 32-bit instruction (`F_Base inst`), the upper 16-bit parcel `[PC + 2, PC + 4)`
       ALSO satisfies `inCapBounds PCC (PC + 2) 2` against the SAME `PCC` and `PC` in state `s`
       (guaranteeing all 4 bytes of every fetched 32-bit instruction lie within `PCC`'s bounds). -/
theorem fetch_rvc_or_base_requires_pcc_bounds (htag : TagRamContract) (hplat : PlatformExterns)
    (s s' : State) (res : FetchResult)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (fetch ()).run s = .ok res s') :
    match res with
    | .F_RVC _ =>
        CapRegsEq s s' ∧
        s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
        s'.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active ∧
        ∃ pc pcc,
          s.regs.get? Register.PC = some pc ∧
          s.regs.get? Register.PCC = some pcc ∧
          capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
          (canX pcc).run s = .ok true s ∧
          (inCapBounds pcc pc 2).run s = .ok true s
    | .F_Base _ =>
        CapRegsEq s s' ∧
        s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
        s'.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active ∧
        ∃ pc pcc,
          s.regs.get? Register.PC = some pc ∧
          s.regs.get? Register.PCC = some pcc ∧
          capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
          (canX pcc).run s = .ok true s ∧
          (inCapBounds pcc pc 2).run s = .ok true s ∧
          (inCapBounds pcc (Sail.BitVec.addInt pc 2) 2).run s = .ok true s
    | _ => True := by
  unfold fetch get_config_rvfi at hrun
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => pc1, s1, hpc1; obtain ⟨hget_pc1, hs1⟩ := readReg_ok_elim hpc1; rw [hs1] at hrun
  sail_step hrun => pc2, s2, hpc2; obtain ⟨hget_pc2, hs2⟩ := readReg_ok_elim hpc2; rw [hs2] at hrun
  rw [hget_pc1] at hget_pc2; cases hget_pc2
  sail_step hrun => chk1, s3, hchk1
  cases chk1 with
  | Ext_FetchAddr_Error e =>
    sail_step hrun => pc_e, s4, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
  | Ext_FetchAddr_Ext_Error e =>
    obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
  | Ext_FetchAddr_OK use_pc =>
    obtain ⟨hs3, _, pcc, hget_pcc, hinb, _, hstart⟩ :=
      ext_fetch_check_pc_ok_spec pc1 pc1 s use_pc s3 hdbg hchk1
    obtain ⟨htm, hns, hcanx⟩ := hstart rfl
    rw [hs3] at hrun
    sail_step hrun => misalign, s4, hmis
    have hs4 : s4 = s :=
      (StateEq.orM (StateEq.pure _)
        (StateEq.andM (StateEq.pure _) (StateEq.bind (stateEq_currentlyEnabled .Ext_Zca) fun _ => StateEq.pure _)))
        s misalign s4 hmis
    rw [hs4] at hrun
    cases misalign with
    | true =>
      simp only [↓reduceIte] at hrun
      sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => tr1, s5, htr1
      obtain ⟨hcap5, hpc5, hmode5, _⟩ :=
        preservesCapRegsAndRam_translateAddr htag hplat use_pc (InstructionFetch ()) s tr1 s5 htr1
      have hdbg5 : s5.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active := hmode5.1.symm
      cases tr1 with
      | Err _ =>
        sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
      | Ok tr_ok =>
        sail_step hrun => rd1, s6, hrd1
        rw [stateEq_mem_read hplat _ tr_ok.2.1 tr_ok.1 2 false false false s5 rd1 s6 hrd1] at hrun
        cases rd1 with
        | Err _ =>
          sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
        | Ok ilo =>
          cases hrvc : isRVC ilo with
          | true =>
            simp only [hrvc, ↓reduceIte] at hrun
            obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres; subst hs'
            exact ⟨hcap5, hpc5, hdbg5, pc1, pcc, hget_pc1, hget_pcc, htm, hns, hcanx, hinb⟩
          | false =>
            simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hrun
            sail_step hrun => pc_hi_base, s7, hpc7
            obtain ⟨hget_pc7, hs7⟩ := readReg_ok_elim hpc7; rw [hs7] at hrun
            rw [hpc5, hget_pc1] at hget_pc7; cases hget_pc7
            simp only [pure_bind] at hrun
            sail_step hrun => pc_hi_s, s8, hpc8
            obtain ⟨hget_pc8, hs8⟩ := readReg_ok_elim hpc8; rw [hs8] at hrun
            rw [hpc5, hget_pc1] at hget_pc8; cases hget_pc8
            sail_step hrun => chk2, s9, hchk2
            cases chk2 with
            | Ext_FetchAddr_Error _ =>
              obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
            | Ext_FetchAddr_Ext_Error _ =>
              obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
            | Ext_FetchAddr_OK use_pc_hi =>
              have hdbg_s5 : s5.regs.get? Register.debug_mode_active = some false := by rw [hdbg5, hdbg]
              obtain ⟨hs9, _, pcc2, hget_pcc2, hinb_hi5, _, _⟩ :=
                ext_fetch_check_pc_ok_spec pc1 (Sail.BitVec.addInt pc1 2) s5 use_pc_hi s9 hdbg_s5 hchk2
              have hpcc5 : s5.regs.get? Register.PCC = s.regs.get? Register.PCC := (hcap5 Register.PCC rfl).symm
              rw [hpcc5, hget_pcc] at hget_pcc2; cases hget_pcc2
              have hinb_hi : (inCapBounds pcc (Sail.BitVec.addInt pc1 2) 2).run s = .ok true s :=
                (pureSail_inCapBounds pcc (Sail.BitVec.addInt pc1 2) 2).transfer hinb_hi5 s
              rw [hs9] at hrun
              sail_step hrun => tr2, s10, htr2
              obtain ⟨hcap10, hpc10, hmode10, _⟩ :=
                preservesCapRegsAndRam_translateAddr htag hplat use_pc_hi (InstructionFetch ()) s5 tr2 s10 htr2
              have hdbg10 : s10.regs.get? Register.debug_mode_active = s5.regs.get? Register.debug_mode_active := hmode10.1.symm
              cases tr2 with
              | Err _ =>
                obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
              | Ok tr2_ok =>
                sail_step hrun => rd2, s11, hrd2
                rw [stateEq_mem_read hplat _ tr2_ok.2.1 tr2_ok.1 2 false false false s10 rd2 s11 hrd2] at hrun
                cases rd2 with
                | Err _ =>
                  obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
                | Ok ihi =>
                  obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres; subst hs'
                  exact ⟨fun r hr => (hcap5 r hr).trans (hcap10 r hr), hpc10.trans hpc5, hdbg10.trans hdbg5,
                         pc1, pcc, hget_pc1, hget_pcc, htm, hns, hcanx, hinb, hinb_hi⟩

/-! ### 3. `SC.Y` (`execute_StoreCondCap`) Exact Semantics -/

/-- **`SC.Y` Capability/Alignment Error Traps Before Translation or Memory Access**:
    Whenever `cap_mem_standard_errors auth_val vaddr Cap_Write` returns `some r`,
    `execute_StoreCondCap` immediately returns `r` with `s' = s` (no translation,
    no `rd` write, no reservation cancellation, no RAM write). -/
theorem execute_StoreCondCap_cap_error_traps (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (auth_val : Capability) (vaddr : virtaddr) (r : ExecutionResult)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s)
    (herr : (cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok (some r) s) :
    (execute_StoreCondCap rd rs2 rs1 aq rl).run s = .ok r s := by
  unfold execute_StoreCondCap
  rw [esm_bind_ok hga, esm_bind_ok herr]; rfl

/-- **`SC.Y` Reservation Miss Writes `1` to `rd`, Cancels Reservation, Never Writes RAM**:
    When `cap_mem_standard_errors` returns `none`, `translateAddr` returns `Ok (addr, pbmt, ptw)`,
    and `match_reservation (bits_of_physaddr addr) = false`, `execute_StoreCondCap` is
    literally identical to writing `1#64` to `rd`, calling `cancel_reservation ()`, and
    returning `RETIRE_SUCCESS` (no `mem_write_ea_cap` or `mem_write_cap` call occurs). -/
theorem execute_StoreCondCap_reservation_miss (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s s_tr : State) (auth_val rs2_cap stored_cap : Capability) (vaddr : virtaddr)
    (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (hasC : Bool)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s)
    (hnoerr : (cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok none s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hcanC : (canC auth_val).run s = .ok hasC s)
    (hleg : (legalizeStoredPermissions (clearTagIf rs2_cap (Functions.not hasC)) auth_val).run s = .ok stored_cap s)
    (htr : (translateAddr vaddr (Write (if stored_cap.tag then Tagged else Data))).run s =
      .ok (.Ok (addr, pbmt, ptw)) s_tr)
    (hmiss : match_reservation (bits_of_physaddr addr) = false) :
    (execute_StoreCondCap rd rs2 rs1 aq rl).run s =
      (do wX_bits rd (zero_extend (m := 64) 1#1); cancel_reservation (); pure RETIRE_SUCCESS).run s_tr := by
  unfold execute_StoreCondCap
  rw [esm_bind_ok hga, esm_bind_ok hnoerr, esm_bind_ok hrs2, esm_bind_ok hcanC]
  simp only [pure_bind]
  rw [esm_bind_ok hleg, esm_bind_ok htr]
  simp only [hmiss, Functions.not, Bool.not_false, ↓reduceIte]

/-- **`SC.Y` Without `C` Permission Clears Tag Before Translation (`Write Data`)**:
    When `canC auth_val = false`, `execute_StoreCondCap` clears `rs2_cap.tag` before calling
    `translateAddr`, so translation is invoked with `Write Data` (NEVER `Write Tagged`)
    and any capability written to memory has `tag = false`. -/
theorem execute_StoreCondCap_no_C_uses_data_write (rd rs2 rs1 : regidx) (aq rl : Bool)
    (s : State) (auth_val rs2_cap stored_cap : Capability) (vaddr : virtaddr)
    (hga : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s)
    (hnoerr : (cap_mem_standard_errors auth_val vaddr Cap_Write).run s = .ok none s)
    (hrs2 : (rY_bits rs2).run s = .ok rs2_cap s)
    (hnoC : (canC auth_val).run s = .ok false s)
    (hleg : (legalizeStoredPermissions (clearTagIf rs2_cap true) auth_val).run s = .ok stored_cap s) :
    stored_cap.tag = false ∧
    (execute_StoreCondCap rd rs2 rs1 aq rl).run s =
      (do
        match (← translateAddr vaddr (Write Data)) with
        | .Err (e, ext_ptw) => pure (Translate_Exception (vaddr, e, ext_ptw))
        | .Ok (addr, pbmt, _) =>
          if (Functions.not (match_reservation (bits_of_physaddr addr))) then do
            wX_bits rd (zero_extend (m := 64) 1#1)
            cancel_reservation ()
            pure RETIRE_SUCCESS
          else
            match mem_write_ea_cap addr (aq && rl) rl true with
            | .Err e => pure (Memory_Exception (vaddr, e))
            | .Ok _ =>
              match (← mem_write_cap addr pbmt stored_cap (aq && rl) rl true) with
              | .Ok true => do wX_bits rd (zero_extend (m := 64) 0#1); cancel_reservation (); pure RETIRE_SUCCESS
              | .Ok false => do wX_bits rd (zero_extend (m := 64) 1#1); cancel_reservation (); pure RETIRE_SUCCESS
              | .Err e => pure (Memory_Exception (vaddr, e))).run s := by
  have htag_false : stored_cap.tag = false := by
    unfold legalizeStoredPermissions legalizeSL at hleg
    sail_step hleg => sl, s1, hsl
    obtain ⟨heq, _⟩ := pure_ok_iff.mp hleg
    rw [← heq]; simp [clearTagIf, Functions.not]
  refine ⟨htag_false, ?_⟩
  unfold execute_StoreCondCap
  rw [esm_bind_ok hga, esm_bind_ok hnoerr, esm_bind_ok hrs2, esm_bind_ok hnoC]
  simp only [Functions.not, Bool.not_false, pure_bind]
  rw [esm_bind_ok hleg, htag_false]
  simp only [Bool.false_eq_true, ↓reduceIte]; rfl

end CheriProofs
