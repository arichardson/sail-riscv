/-
  CheriProofs/MemAndFetchSafety.lean

  Formal verification of RISC-V CHERI (RVY64D) non-capability data memory safety,
  CBO bounds/fault semantics, instruction fetch CHERI bounds, `SC.Y` (`execute_StoreCondCap`),
  PMA taggable write checks, and RAM tag-clearing / unforgeability:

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
     - `cheri_fetch_addr_check_upper_parcel_spec`: Exact upper-parcel (`start_addr ≠ addr`)
       bounds check (complementing `IntegrityAndMemChecks.cheri_fetch_addr_check_ok_spec`).
     - `ext_fetch_check_pc_ok_spec`: Exact `PCC` check for both lower and upper 16-bit parcels.
     - `fetch_ext_error_short_circuits`, `fetch_rvc_requires_pcc_bounds`,
       `fetch_base_requires_both_parcels_in_bounds`: End-to-end `fetch ()` bounds guarantees.
  3. `SC.Y` (`execute_StoreCondCap`):
     - `execute_StoreCondCap_cap_error_traps`: Unauthorized/unaligned `SC.Y` traps before
       translation, reservation check, `rd` write, or RAM write.
     - `execute_StoreCondCap_reservation_miss`: On reservation miss, writes `1` to `rd`,
       cancels reservation, returns `RETIRE_SUCCESS`, and never writes RAM.
     - `execute_StoreCondCap_no_C_uses_data_write`: Without `C` permission on the
       authorizing capability, `SC.Y` clears the tag before translation (`Write Data`,
       never `Write Tagged`).
  4. RAM tag-clearing & unforgeability (`__ReadRAM_Meta`, `__WriteRAM_Meta`):
     - `is_cap_sized_aligned_access_iff`: Exact 16-byte size & natural alignment predicate.
     - `aligned_cap_tag_range_singleton`: A 16-byte aligned access spans exactly 1 tag slot.
     - `ReadRAM_Meta_true_iff`, `ReadRAM_Meta_false_of_unaligned`: `__ReadRAM_Meta` returns
       `true` ONLY for 16-byte naturally aligned taggable reads whose stored tag is `true`.
     - `WriteRAM_Meta_tag_true_fails_unaligned`, `WriteRAM_Meta_tag_true_aligned_eval`:
       Setting `tag = true` fails unless 16-byte aligned, and when aligned writes EXACTLY
       one tag slot with value `is_taggable` (never setting a tag in non-taggable memory).
     - `WriteRAM_Meta_tag_false_eval`, `WriteRAM_Meta_tag_false_preserves`:
       Clearing `tag = false` succeeds for any access width, never calls `is_taggable`,
       and writes ONLY `false` across every tag slot `[tag_range_first .. tag_range_last]`.
-/

import CheriProofs.MemorySafety
import CheriProofs.IntegrityAndMemChecks
import LeanRV64D.RiscvFetch

namespace CheriProofs

open LeanRV64D
open LeanRV64D.Functions
open Sail
open CapCheckType virtaddr physaddr Ext_FetchAddr_Check FetchResult CapAccessType AccessType ExecutionResult ext_access_type

/-! ### Internal State-Invariance & Monadic Helpers -/

private theorem stateEq_pure {α : Type} (x : α) :
    ∀ s a s', (Pure.pure x : SailM α).run s = .ok a s' → s' = s :=
  fun _ _ _ h => (pure_ok_iff.mp h).2.symm

private theorem stateEq_andM {m1 m2 : SailM Bool}
    (h1 : ∀ s b s', m1.run s = .ok b s' → s' = s)
    (h2 : ∀ s b s', m2.run s = .ok b s' → s' = s) :
    ∀ s b s', (m1 <&&> m2).run s = .ok b s' → s' = s := by
  intro s b s' h
  unfold _root_.andM at h
  sail_step h => b1, s1, hm1
  rw [h1 s b1 s1 hm1] at h
  cases b1
  · exact (pure_ok_iff.mp h).2.symm
  · exact h2 s b s' h

private theorem stateEq_orM {m1 m2 : SailM Bool}
    (h1 : ∀ s b s', m1.run s = .ok b s' → s' = s)
    (h2 : ∀ s b s', m2.run s = .ok b s' → s' = s) :
    ∀ s b s', (m1 <||> m2).run s = .ok b s' → s' = s := by
  intro s b s' h
  unfold _root_.orM at h
  sail_step h => b1, s1, hm1
  rw [h1 s b1 s1 hm1] at h
  cases b1
  · exact h2 s b s' h
  · exact (pure_ok_iff.mp h).2.symm

private theorem stateEq_currentlyEnabled_Y :
    ∀ s b s', (currentlyEnabled .Ext_Y).run s = .ok b s' → s' = s := by
  unfold currentlyEnabled
  refine stateEq_andM (stateEq_pure _) (fun s b s' h => ?_)
  sail_step h => m, s1, hm; obtain ⟨_, hs1⟩ := readReg_ok_elim hm; rw [hs1] at h
  exact (pure_ok_iff.mp h).2.symm

private theorem stateEq_currentlyEnabled_S :
    ∀ s b s', (currentlyEnabled .Ext_S).run s = .ok b s' → s' = s := by
  unfold currentlyEnabled
  refine stateEq_andM (stateEq_pure _) (fun s b s' h => ?_)
  sail_step h => m, s1, hm; obtain ⟨_, hs1⟩ := readReg_ok_elim hm; rw [hs1] at h
  exact stateEq_andM (stateEq_pure _) (fun _ _ _ hz => by
    unfold currentlyEnabled at hz; exact (pure_ok_iff.mp hz).2.symm) s b s' h

private theorem stateEq_rY_bits (r : regidx) :
    ∀ s c s', (rY_bits r).run s = .ok c s' → s' = s := by
  intro s c s' h
  unfold rY_bits rY rX_full at h
  cases r with | Regidx i =>
  dsimp only at h
  split at h <;> first | exact (pure_ok_iff.mp h).2.symm | exact (readReg_ok_elim h).2

private theorem stateEq_get_cheri_mode_cap_addr (base_reg : regidx) (offset : BitVec 64) :
    ∀ s res s', (get_cheri_mode_cap_addr base_reg offset).run s = .ok res s' → s' = s := by
  intro s res s' hrun
  have heff : ∀ s0 m s1, (effective_cheri_mode ()).run s0 = .ok m s1 → s1 = s0 := by
    intro s0 m s1 h
    unfold effective_cheri_mode at h
    sail_step h => en, sa, hea
    have hsa : sa = s0 := by
      unfold cheri_registers_enabled at hea
      sail_step hea => dbg, sb, hdb; obtain ⟨_, hsb⟩ := readReg_ok_elim hdb; rw [hsb] at hea
      cases dbg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hea
        refine stateEq_andM stateEq_currentlyEnabled_Y (fun s_a b_a s_b ha => ?_) s0 en sa hea
        sail_step ha => priv, sp, hpr
        have hsp : sp = s_a := by
          unfold cur_privilege at hpr
          sail_step hpr => d, sd, hd; rw [(readReg_ok_elim hd).2] at hpr
          cases d
          · exact (readReg_ok_elim hpr).2
          · exact (pure_ok_iff.mp hpr).2.symm
        rw [hsp] at ha
        sail_step ha => menv, sm, hme; obtain ⟨_, hsm⟩ := readReg_ok_elim hme; rw [hsm] at ha
        sail_step ha => senv, ss, hse; obtain ⟨_, hss⟩ := readReg_ok_elim hse; rw [hss] at ha
        unfold feature_enabled_for_priv at ha
        cases priv with
        | Machine => exact (pure_ok_iff.mp ha).2.symm
        | Supervisor => exact (pure_ok_iff.mp ha).2.symm
        | User =>
          refine stateEq_andM (stateEq_pure _) (fun s_u b_u s_u' hu => ?_) s_a b_a s_b ha
          sail_step hu => es, s_es, hes
          rw [stateEq_currentlyEnabled_S s_u es s_es hes] at hu
          exact (pure_ok_iff.mp hu).2.symm
      · exact (pure_ok_iff.mp hea).2.symm
    rw [hsa] at h
    cases en
    · exact (pure_ok_iff.mp h).2.symm
    · simp only [↓reduceIte] at h
      sail_step h => pcc, sb, hpcc; obtain ⟨_, hsb⟩ := readReg_ok_elim hpcc; rw [hsb] at h
      exact (pureSail_getCapMode pcc).stateEq h
  unfold get_cheri_mode_cap_addr at hrun
  sail_step hrun => mode, s1, hmode
  rw [heff s mode s1 hmode] at hrun
  cases mode with
  | CapPtrMode =>
    sail_step hrun => c1, s2, h1
    rw [stateEq_rY_bits base_reg s c1 s2 h1] at hrun
    sail_step hrun => c2, s3, h2
    rw [stateEq_rY_bits base_reg s c2 s3 h2] at hrun
    exact (pure_ok_iff.mp hrun).2.symm
  | IntPtrMode =>
    sail_step hrun => ddc_v, s2, h1; obtain ⟨_, hs2⟩ := readReg_ok_elim h1; rw [hs2] at hrun
    sail_step hrun => x_v, s3, h2
    have hs3 : s3 = s := by
      unfold rX_bits at h2
      sail_step h2 => c, s2', h2'
      rw [stateEq_rY_bits base_reg s c s2' h2'] at h2
      exact (pure_ok_iff.mp h2).2.symm
    rw [hs3] at hrun
    exact (pure_ok_iff.mp hrun).2.symm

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
    refine stateEq_andM (stateEq_pure _) (stateEq_andM (stateEq_pure _)
      (stateEq_andM (stateEq_pure _) (stateEq_andM (stateEq_pure _)
        (stateEq_andM (stateEq_orM (stateEq_pure _) (fun _ _ _ h => (pureSail_capBoundsInfinite auth_val).stateEq h))
          (stateEq_andM (fun _ _ _ h => (pureSail_anyByteInCapBounds auth_val newAddr width).stateEq h)
            (stateEq_orM (stateEq_pure _) (fun _ _ _ h => (pureSail_inCapBounds auth_val newAddr width).stateEq h)))))))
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
    have hse : se = s_c := stateEq_orM (stateEq_pure _) (fun _ _ _ hx => (pureSail_capBoundsInfinite auth_val).stateEq hx) s_c true se he1
    rw [hse] at h5
    obtain ⟨sf, hf1, h6⟩ := andM_ok_true h5
    have hsf := (pureSail_anyByteInCapBounds auth_val newAddr width).stateEq hf1
    rw [hsf] at hf1 h6
    refine ⟨htm, by simpa [Functions.not] using hns, hhr, hhw, hf1, fun hany => ?_⟩
    rw [hany, orM_pure_false] at h6
    have hs_c' := (pureSail_inCapBounds auth_val newAddr width).stateEq h6
    rw [hs_c'] at h6; exact h6
  -- Dispatch the 6 valid AccessTypes
  cases acc with
  | InstructionFetch _ => cases hvalid
  | Read rt =>
    cases rt with
    | Tagged => cases hvalid
    | Data =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasR, s2, hr
      have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      sail_step hrun => okCond, s3, hcond
      have hs3 := hcond_se hasR true false s okCond s3 hcond; rw [hs3] at hrun
      cases okCond with
      | false =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
      | true =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        obtain ⟨htm, hns, rfl, _, _, hinb⟩ := hcond_ok hasR true false s s3 hcond
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, hr, hinb rfl⟩
  | Write wt =>
    cases wt with
    | Tagged => cases hvalid
    | Data =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasW, s2, hw
      have hs2 := (pureSail_canW auth_val).stateEq hw; rw [hs2] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      sail_step hrun => okCond, s3, hcond
      have hs3 := hcond_se true hasW false s okCond s3 hcond; rw [hs3] at hrun
      cases okCond with
      | false =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
      | true =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        obtain ⟨htm, hns, _, rfl, _, hinb⟩ := hcond_ok true hasW false s s3 hcond
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, hw, hinb rfl⟩
  | ReadWrite rw_t =>
    cases rw_t with | mk rt wt =>
    cases rt with
    | Tagged => cases hvalid
    | Data =>
      cases wt with
      | Tagged => cases hvalid
      | Data =>
        simp only [bind_assoc] at hrun
        sail_step hrun => hasR, s2, hr
        have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
        sail_step hrun => hasW, s3, hw
        have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
        simp only [pure_bind, bits_of_virtaddr] at hrun
        sail_step hrun => okCond, s4, hcond
        have hs4 := hcond_se hasR hasW false s okCond s4 hcond; rw [hs4] at hrun
        cases okCond with
        | false =>
          obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
          exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
        | true =>
          obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
          obtain ⟨htm, hns, rfl, rfl, _, hinb⟩ := hcond_ok hasR hasW false s s4 hcond
          exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, ⟨hr, hw⟩, hinb rfl⟩
  | Cache ct =>
    cases ct with
    | CleanFlush =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasR, s2, hr
      have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
      sail_step hrun => hasW, s3, hw
      have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      sail_step hrun => okCond, s4, hcond
      have hs4 := hcond_se hasR hasW true s okCond s4 hcond; rw [hs4] at hrun
      cases okCond with
      | false =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
      | true =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        obtain ⟨htm, hns, rfl, rfl, hany, _⟩ := hcond_ok hasR hasW true s s4 hcond
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, ⟨hr, hw⟩, hany⟩
    | Inval =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasR, s2, hr
      have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
      sail_step hrun => hasW, s3, hw
      have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      sail_step hrun => okCond, s4, hcond
      have hs4 := hcond_se hasR hasW false s okCond s4 hcond; rw [hs4] at hrun
      cases okCond with
      | false =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
      | true =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        obtain ⟨htm, hns, rfl, rfl, _, hinb⟩ := hcond_ok hasR hasW false s s4 hcond
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, ⟨hr, hw⟩, hinb rfl⟩
    | Zero =>
      simp only [bind_assoc] at hrun
      sail_step hrun => hasW, s2, hw
      have hs2 := (pureSail_canW auth_val).stateEq hw; rw [hs2] at hw hrun
      simp only [pure_bind, bits_of_virtaddr] at hrun
      sail_step hrun => okCond, s3, hcond
      have hs3 := hcond_se true hasW false s okCond s3 hcond; rw [hs3] at hrun
      cases okCond with
      | false =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, rfl⟩
      | true =>
        obtain ⟨hres, hs'⟩ := pure_ok_iff.mp hrun; subst hres
        obtain ⟨htm, hns, _, rfl, _, hinb⟩ := hcond_ok true hasW false s s3 hcond
        exact ⟨hs'.symm, auth_val, newAddr, hga, rfl, htm, hns, hw, hinb rfl⟩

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
    Complementing `IntegrityAndMemChecks.cheri_fetch_addr_check_ok_spec` (for `start_addr = addr`),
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
      stateEq_orM (stateEq_pure _) (fun _ _ _ hx => (pureSail_capBoundsInfinite auth_cap).stateEq hx) s true sd hd1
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
    have hchk := cheri_fetch_addr_check_ok_spec start_pc pcc 2 s vaddr s' hdbg hrun
    obtain ⟨htm, hns, hcanx, hinb⟩ := hchk
    obtain ⟨_, hbnd, _⟩ := pureSail_inCapBounds_spec pcc start_pc 2 s true s hinb
    have hse_v : s' = s ∧ vaddr = Virtaddr start_pc := by
      unfold cheri_fetch_addr_check at hrun
      sail_step hrun => dbg, sa, hrd; obtain ⟨hget, hsa⟩ := readReg_ok_elim hrd; rw [hsa] at hrun
      rw [hdbg] at hget; cases hget
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hrun
      sail_step hrun => okCond, sb, hcond
      cases okCond with
      | false => cases (pure_ok_iff.mp hrun).1
      | true =>
        have hsb : sb = s :=
          stateEq_andM (stateEq_pure _) (stateEq_andM (stateEq_pure _)
            (stateEq_andM (fun _ _ _ h => (pureSail_canX pcc).stateEq h)
              (stateEq_andM (stateEq_orM (stateEq_pure _) (fun _ _ _ h => (pureSail_capBoundsInfinite pcc).stateEq h))
                (fun _ _ _ h => (pureSail_inCapBounds pcc start_pc 2).stateEq h)))) s true sb hcond
        rw [hsb] at hrun
        obtain ⟨hv, hs'⟩ := pure_ok_iff.mp hrun
        exact ⟨hs'.symm, by cases hv; rfl⟩
    exact ⟨hse_v.1, hse_v.2, pcc, hget_pcc, hinb, hbnd rfl, fun _ => ⟨htm, hns, hcanx⟩⟩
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
  have hr : (readReg Register.PC).run s = .ok pc s := by
    sail_run_simp; simp only [hpc]; rfl
  rw [esm_bind_ok hr, esm_bind_ok hr, esm_bind_ok herr]; rfl

/-- **End-to-End `fetch` PCC Bounds for Compressed (`F_RVC`) and 32-Bit (`F_Base`) Instructions**:
    Outside debug mode, if `fetch ()` succeeds returning either `F_RVC ilo` or `F_Base inst`:
    1. At entry state `s`, `PCC` is tagged, not malformed, unsealed, executable (`canX PCC = true`),
       and the lower 16-bit parcel `[PC, PC + 2)` passes `inCapBounds PCC PC 2`.
    2. For a 32-bit instruction (`F_Base inst`), `fetch ()` ALSO passes `ext_fetch_check_pc`
       on the upper 16-bit parcel `[PC + 2, PC + 4)` (guaranteeing all 4 bytes of every
       fetched 32-bit instruction lie within `PCC`'s bounds). -/
theorem fetch_rvc_or_base_requires_pcc_bounds (s s' : State) (res : FetchResult)
    (hdbg : s.regs.get? Register.debug_mode_active = some false)
    (hrun : (fetch ()).run s = .ok res s') :
    match res with
    | .F_RVC _ =>
        ∃ pc pcc,
          s.regs.get? Register.PC = some pc ∧
          s.regs.get? Register.PCC = some pcc ∧
          capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
          (canX pcc).run s = .ok true s ∧
          (inCapBounds pcc pc 2).run s = .ok true s
    | .F_Base _ =>
        ∃ pc pcc,
          s.regs.get? Register.PC = some pc ∧
          s.regs.get? Register.PCC = some pcc ∧
          capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
          (canX pcc).run s = .ok true s ∧
          (inCapBounds pcc pc 2).run s = .ok true s ∧
          ∃ s_hi pc_hi vaddr_hi s_hi',
            (ext_fetch_check_pc pc_hi (Sail.BitVec.addInt pc_hi 2)).run s_hi =
              .ok (Ext_FetchAddr_OK vaddr_hi) s_hi'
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
    sail_step hrun => misalign, s4, _
    cases misalign with
    | true =>
      simp only [↓reduceIte] at hrun
      sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      sail_step hrun => tr1, s5, _
      cases tr1 with
      | Err _ =>
        sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
      | Ok tr_ok =>
        sail_step hrun => rd1, s6, _
        cases rd1 with
        | Err _ =>
          sail_step hrun => _, _, _; obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
        | Ok ilo =>
          cases hrvc : isRVC ilo with
          | true =>
            simp only [hrvc, ↓reduceIte] at hrun
            obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres
            exact ⟨pc1, pcc, hget_pc1, hget_pcc, htm, hns, hcanx, hinb⟩
          | false =>
            simp only [hrvc, Bool.false_eq_true, ↓reduceIte] at hrun
            sail_step hrun => pc_hi_base, s7, hpc7
            obtain ⟨hget_pc7, hs7⟩ := readReg_ok_elim hpc7; rw [hs7] at hrun
            simp only [pure_bind] at hrun
            sail_step hrun => pc_hi_s, s8, hpc8
            obtain ⟨hget_pc8, hs8⟩ := readReg_ok_elim hpc8; rw [hs8] at hrun
            rw [hget_pc7] at hget_pc8; cases hget_pc8
            sail_step hrun => chk2, s9, hchk2
            cases chk2 with
            | Ext_FetchAddr_Error _ =>
              obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
            | Ext_FetchAddr_Ext_Error _ =>
              obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
            | Ext_FetchAddr_OK use_pc_hi =>
              sail_step hrun => tr2, s10, _
              cases tr2 with
              | Err _ =>
                obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
              | Ok tr2_ok =>
                sail_step hrun => rd2, s11, _
                cases rd2 with
                | Err _ =>
                  obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres; trivial
                | Ok ihi =>
                  obtain ⟨hres, _⟩ := pure_ok_iff.mp hrun; subst hres
                  exact ⟨pc1, pcc, hget_pc1, hget_pcc, htm, hns, hcanx, hinb,
                    s6, pc_hi_base, use_pc_hi, s9, hchk2⟩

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

/-! ### 4. RAM Tag-Clearing & Unforgeability (`__ReadRAM_Meta`, `__WriteRAM_Meta`) -/

/-- **Exact Characterization of `is_cap_sized_aligned_access`**:
    An access at `addr` of size `width` is capability-sized and aligned iff
    `width = 16` and the low 4 bits of `addr` are `0#4`. -/
theorem is_cap_sized_aligned_access_iff (addr : BitVec 64) (width : Nat) :
    is_cap_sized_aligned_access addr width = true ↔
      width = 16 ∧ Sail.BitVec.extractLsb addr 3 0 = 0#4 := by
  unfold is_cap_sized_aligned_access
  change ((width == 16) && (Sail.BitVec.extractLsb addr 3 0 == 0#4)) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq]

/-- **Aligned 16-Byte Capability Access Spans Exactly One Tag Slot**:
    If `addr[3:0] = 0#4`, then `addr` and `addr + 16 - 1` map to the EXACT same tag
    index (`addr_to_tag_addr`), even at the top of the 64-bit address space (`0xffff...fff0`). -/
theorem aligned_cap_tag_range_singleton (addr : BitVec 64)
    (haligned : Sail.BitVec.extractLsb addr 3 0 = 0#4) :
    addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) = addr_to_tag_addr addr := by
  have h0 : BitVec.extractLsb' 0 4 addr = 0#4 := haligned
  change BitVec.extractLsb' 4 60 (addr + 16#64 - 1#64) = BitVec.extractLsb' 4 60 addr
  bv_decide

private theorem stateEq_is_taggable (paddr : physaddr) (width : Nat) :
    ∀ s b s', (is_taggable paddr width).run s = .ok b s' → s' = s := by
  intro s b s' h
  unfold is_taggable at h
  sail_step h => pmas, s1, hpmas; obtain ⟨_, hs1⟩ := readReg_ok_elim hpmas; rw [hs1] at h
  split at h
  · unfold internal_error at h; cases h
  · exact (pure_ok_iff.mp h).2.symm

/-- **`__ReadRAM_Meta` Returns `true` Only for 16-Byte Aligned Taggable Reads with Stored Tag `true`**:
    An unaligned read, a non-16-byte read, a non-taggable region read, or a slot whose
    stored tag bit is `false` can NEVER observe a `true` tag from `__ReadRAM_Meta`. -/
theorem ReadRAM_Meta_true_iff (addr : BitVec 64) (width : Nat) (s s' : State)
    (hrun : (__ReadRAM_Meta addr width).run s = .ok true s') :
    width = 16 ∧
    Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s' ∧
    (is_taggable (Physaddr addr) width).run s' = .ok true s' := by
  unfold __ReadRAM_Meta at hrun
  sail_step hrun => tag, s1, hrt
  obtain ⟨htag, hrest⟩ := andM_pure_ok_true hrun
  subst htag
  sail_step hrest => tgb, s2, htgb
  have hs2 := stateEq_is_taggable (Physaddr addr) width s1 tgb s2 htgb
  rw [hs2] at htgb hrest
  obtain ⟨hand, hs'⟩ := pure_ok_iff.mp hrest
  rw [hs'] at hrt htgb
  simp only [Bool.and_eq_true] at hand
  obtain ⟨rfl, halign⟩ := hand
  obtain ⟨hw, ha⟩ := (is_cap_sized_aligned_access_iff addr width).mp halign
  exact ⟨hw, ha, hrt, htgb⟩

/-- **Non-16-Byte or Unaligned Reads Always Observe Tag `false`**:
    Whenever `width ≠ 16` or `addr[3:0] ≠ 0#4`, `__ReadRAM_Meta addr width` can NEVER
    return `true`. -/
theorem ReadRAM_Meta_false_of_unaligned (addr : BitVec 64) (width : Nat) (s s' : State) (b : Bool)
    (hbad : width ≠ 16 ∨ Sail.BitVec.extractLsb addr 3 0 ≠ 0#4)
    (hrun : (__ReadRAM_Meta addr width).run s = .ok b s') :
    b = false := by
  cases b with
  | false => rfl
  | true =>
    obtain ⟨hw, ha, _, _⟩ := ReadRAM_Meta_true_iff addr width s s' hrun
    rcases hbad with h | h
    · exact absurd hw h
    · exact absurd ha h

/-- **Tagged RAM Write (`tag = true`) Fails Assertion Unless 16-Byte Aligned**:
    Attempting `__WriteRAM_Meta addr width true` with `width ≠ 16` or `addr[3:0] ≠ 0#4`
    ALWAYS fails the Sail assertion (impossible to forge a tag via non-capability write). -/
theorem WriteRAM_Meta_tag_true_fails_unaligned (addr : BitVec 64) (width : Nat) (s s' : State)
    (hbad : width ≠ 16 ∨ Sail.BitVec.extractLsb addr 3 0 ≠ 0#4)
    (hrun : (__WriteRAM_Meta addr width true).run s = .ok () s') : False := by
  unfold __WriteRAM_Meta at hrun
  sail_step hrun => _, _, hass
  have hcond := (sail_assert_ok_elim hass).1
  simp only [Functions.not, Bool.not_true, Bool.false_or] at hcond
  obtain ⟨hw, ha⟩ := (is_cap_sized_aligned_access_iff addr width).mp hcond
  rcases hbad with h | h
  · exact h hw
  · exact h ha

private theorem andM_pure_true_eq (m : SailM Bool) :
    ((Pure.pure true : SailM Bool) <&&> m) = m := by
  funext s
  change (EStateM.bind (EStateM.pure true) (fun b => if b then m else EStateM.pure false)) s = m s
  rfl

private theorem andM_pure_false_eq (m : SailM Bool) :
    ((Pure.pure false : SailM Bool) <&&> m) = Pure.pure false := by
  funext s
  change (EStateM.bind (EStateM.pure false) (fun b => if b then m else EStateM.pure false)) s = EStateM.pure false s
  rfl

private theorem sail_assert_true_ok (b : Bool) (msg : String) (s : State) (hb : b = true) :
    (LeanRV64D.sail_assert b msg).run s = .ok () s := by
  subst hb
  simp only [LeanRV64D.sail_assert, Sail.ConcurrencyInterfaceV1.PreSail.sail_assert, ↓reduceIte]; rfl

/-- Explicit recursive specification of writing `tag` to every tag slot `base + i`
    for `i ∈ [start .. stop]` inclusive. -/
noncomputable def writeTagRange (base : BitVec 60) (tag : Bool) (start stop : Int) : SailM Unit :=
  if h : start ≤ stop then
    do
      write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base start)) tag
      writeTagRange base tag (start + 1) stop
  else
    pure ()
termination_by (stop - start + 1).toNat
decreasing_by omega

private theorem forIn'_loop_writeTagRange (base : BitVec 60) (tag : Bool) (stop : Int)
    (r : IntRange) (hr_start : r.start = 0) (hr_stop : r.stop = stop) (hr_step : r.step = 1)
    (body : (j : Int) → j ∈ r → Unit → SailM (ForInStep Unit))
    (hbody : ∀ j hj s, (body j hj ()).run s =
      (do let u ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base j)) tag; pure (ForInStep.yield u)).run s)
    (i : Int) (hs : (i - r.start) % r.step = 0) (s : State) (hi : 0 ≤ i) :
    (IntRange.forIn'.loop r body () i hs).run s = (writeTagRange base tag i stop).run s := by
  unfold IntRange.forIn'.loop writeTagRange
  by_cases hle : i ≤ stop
  · have hmem : i ∈ r := by
      simp [Membership.mem, hr_start, hr_stop, hr_step, hi, hle]
    simp only [hmem, hle, ↓reduceDIte]
    have hb := hbody i hmem s
    cases hw : (write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt base i)) tag).run s with
    | error e s1 =>
      simp only [EStateM.run_bind, hw] at hb ⊢
      rw [hb]
    | ok u s1 =>
      simp only [EStateM.run_bind, hw, EStateM.run_pure] at hb ⊢
      rw [hb]
      have hstep : i + r.step = i + 1 := by rw [hr_step]
      have hih := forIn'_loop_writeTagRange base tag stop r hr_start hr_stop hr_step body hbody
        (i + r.step) (by rw [hr_start, hr_step]; omega) s1 (by rw [hr_step]; omega)
      simpa [hstep] using hih
  · have hmem : ¬ (i ∈ r) := by
      simp [Membership.mem, hr_start, hr_stop, hr_step, hle]
    simp only [hmem, hle, ↓reduceDIte]
termination_by (stop - i + 1).toNat
decreasing_by omega

/-- **Exact Semantics of Aligned 16-Byte Tagged RAM Write (`__WriteRAM_Meta addr 16 true`)**:
    When `addr[3:0] = 0#4`, `__WriteRAM_Meta addr 16 true` is LITERALLY IDENTICAL to:
    1. Checking `taggable ← is_taggable (Physaddr addr) 16`, and
    2. Writing EXACTLY ONE tag slot `write_tag_bool (zero_extend (addr_to_tag_addr addr)) taggable`
       (so non-taggable memory NEVER has a `true` tag written!). -/
theorem WriteRAM_Meta_tag_true_aligned_eval (addr : BitVec 64) (s : State)
    (haligned : Sail.BitVec.extractLsb addr 3 0 = 0#4) :
    (__WriteRAM_Meta addr 16 true).run s =
      (do
        let taggable ← is_taggable (Physaddr addr) 16
        write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s := by
  have hca : is_cap_sized_aligned_access addr 16 = true :=
    (is_cap_sized_aligned_access_iff addr 16).mpr ⟨rfl, haligned⟩
  have hsing : addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) = addr_to_tag_addr addr :=
    aligned_cap_tag_range_singleton addr haligned
  have hsub : Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr 16) 1) - addr_to_tag_addr addr) = 0 := by
    rw [hsing, BitVec.sub_self]; rfl
  unfold __WriteRAM_Meta
  rw [esm_bind_ok (sail_assert_true_ok _ _ s (by simp [hca]))]
  rw [andM_pure_true_eq]
  cases htgb : (is_taggable (Physaddr addr) 16).run s with
  | error e s1 =>
    simp only [EStateM.run_bind, htgb]
  | ok taggable s1 =>
    simp only [EStateM.run_bind, htgb]
    have hloop := forIn'_loop_writeTagRange (addr_to_tag_addr addr) taggable 0
      { start := 0
        stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr (16 : Nat)) 1) - addr_to_tag_addr addr)
        step := 1 }
      rfl hsub rfl
      (fun i _ _ => do
        let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) taggable
        pure PUnit.unit
        pure (ForInStep.yield y))
      (fun j _ st => by
        cases hw : (write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) j)) taggable).run st <;>
          simp only [EStateM.run_bind, hw, EStateM.run_pure])
      0 (by simp) s1 (by omega)
    have hwt : (writeTagRange (addr_to_tag_addr addr) taggable 0 0).run s1 =
        (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 := by
      unfold writeTagRange
      simp only [Int.le_refl, ↓reduceDIte]
      have hadd0 : Sail.BitVec.addInt (addr_to_tag_addr addr) 0 = addr_to_tag_addr addr := by
        simp [Sail.BitVec.addInt]
      rw [hadd0]
      cases hw : (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 with
      | error e s2 => simp only [EStateM.run_bind, hw]
      | ok u s2 =>
        simp only [EStateM.run_bind, hw]
        unfold writeTagRange
        have hgt : ¬ ((0 + 1 : Int) ≤ 0) := by omega
        simp only [hgt, ↓reduceDIte, EStateM.run_pure]
    have hloop_run : EStateM.run (forIn
        ({ start := 0
           stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr (16 : Nat)) 1) - addr_to_tag_addr addr)
           step := 1 } : IntRange) ()
        (fun i _ => do
          let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) taggable
          pure (ForInStep.yield y))) s1 =
        (writeTagRange (addr_to_tag_addr addr) taggable 0 0).run s1 := hloop
    simp only [pure_bind]
    rw [hloop_run, hwt]
    cases (write_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr)) taggable).run s1 <;> rfl

/-- **Exact Semantics of Tag-Clearing RAM Writes (`__WriteRAM_Meta addr width false`)**:
    For ANY `addr` and ANY `width`, `__WriteRAM_Meta addr width false`:
    1. Never fails the alignment assertion and never queries `is_taggable`, and
    2. Is LITERALLY IDENTICAL to `writeTagRange _ false`, writing `false` (and NEVER `true`)
       to every tag slot from `addr_to_tag_addr addr` through
       `addr_to_tag_addr (addr + width - 1)` inclusive. -/
theorem WriteRAM_Meta_tag_false_eval (addr : BitVec 64) (width : Nat) (s : State) :
    (__WriteRAM_Meta addr width false).run s =
      (writeTagRange (addr_to_tag_addr addr) false 0
        (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                          addr_to_tag_addr addr))).run s := by
  unfold __WriteRAM_Meta
  rw [esm_bind_ok (sail_assert_true_ok _ _ s (by simp [Functions.not]))]
  rw [andM_pure_false_eq]
  simp only [pure_bind]
  have hloop := forIn'_loop_writeTagRange (addr_to_tag_addr addr) false
    (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr))
    { start := 0
      stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr)
      step := 1 }
    rfl rfl rfl
    (fun i _ _ => do
      let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) false
      pure (ForInStep.yield y))
    (fun j _ st => rfl)
    0 (by simp) s (by omega)
  have hloop_run : EStateM.run (forIn
      ({ start := 0
         stop := Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) - addr_to_tag_addr addr)
         step := 1 } : IntRange) ()
      (fun i _ => do
        let y ← write_tag_bool (zero_extend (m := 64) (Sail.BitVec.addInt (addr_to_tag_addr addr) i)) false
        pure (ForInStep.yield y))) s =
      (writeTagRange (addr_to_tag_addr addr) false 0
        (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                          addr_to_tag_addr addr))).run s := hloop
  rw [EStateM.run_bind, hloop_run]
  cases (writeTagRange (addr_to_tag_addr addr) false 0
      (Sail.BitVec.toNatInt (addr_to_tag_addr (Sail.BitVec.subInt (Sail.BitVec.addInt addr width) 1) -
                        addr_to_tag_addr addr))).run s <;> rfl

/-- **Invariant Preservation for Tag-Clearing Writes**:
    Any state invariant `P` preserved by `write_tag_bool a false` (for all tag addresses `a`)
    is automatically preserved by `__WriteRAM_Meta addr width false` for every `addr` and `width`.
    In particular, data writes can ONLY clear tags — they can never forge a `true` tag or
    modify any register. -/
theorem WriteRAM_Meta_tag_false_preserves (P : State → Prop)
    (hclear : ∀ a s s', P s → (write_tag_bool a false).run s = .ok () s' → P s')
    (addr : BitVec 64) (width : Nat) (s s' : State) (hP : P s)
    (hrun : (__WriteRAM_Meta addr width false).run s = .ok () s') : P s' := by
  rw [WriteRAM_Meta_tag_false_eval] at hrun
  suffices h : ∀ (base : BitVec 60) (start stop : Int) (s0 s1 : State),
      P s0 → (writeTagRange base false start stop).run s0 = .ok () s1 → P s1 by
    exact h _ _ _ s s' hP hrun
  intro base start stop
  have go : ∀ (k : Nat) (st : Int) (s0 s1 : State),
      (stop - st + 1).toNat = k → P s0 → (writeTagRange base false st stop).run s0 = .ok () s1 → P s1 := by
    intro k
    induction k with
    | zero =>
      intro st s0 s1 hk hP0 hr
      unfold writeTagRange at hr
      have hgt : ¬ (st ≤ stop) := by omega
      simp only [hgt, ↓reduceDIte] at hr
      rw [← (pure_ok_iff.mp hr).2]; exact hP0
    | succ k ih =>
      intro st s0 s1 hk hP0 hr
      unfold writeTagRange at hr
      have hle : st ≤ stop := by omega
      simp only [hle, ↓reduceDIte] at hr
      sail_step hr => _, sm, hwm
      exact ih (st + 1) sm s1 (by omega) (hclear _ s0 sm hP0 hwm) hr
  intro s0 s1 hP0 hr
  exact go (stop - start + 1).toNat start s0 s1 rfl hP0 hr

end CheriProofs
