/-
  CheriProofs.IntegrityAndMemChecks
  ==================================
  Formal security proofs directly covering historical CHERI-Alliance `sail-riscv` bug fixes:
  1. Input-agnostic destination well-formedness (`DestCapWF`): `YSEALE`, `YMODEW`, `YPERMC`, `YADDRW`, `YHIW`.
  2. Permission legalization (`SL → C ∧ W`), malformed zeroing (`G`/`SDP`), and Load-Global (`LG`).
  3. Zero-length CBO, whole-line `cbo.inval`, and instruction fetch integrity checks.
  4. `AMOSwapCap` PTE read check, U-bit priority over `CheriPage_St`, and trap-before-write ordering.
-/

import CheriProofs.Monotonicity

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

/-! ### 1. Input-Agnostic Destination Well-Formedness (`DestCapWF`) -/

def DestCapWF {α : Type} (rd : regidx) (m : SailM α) : Prop :=
  ∀ s a s', m.run s = EStateM.Result.ok a s' →
    ∀ v s'', (rY_bits rd).run s' = EStateM.Result.ok v s'' → capWellFormed v

private theorem destCapWF_bind_preserves {α β : Type} {rd : regidx} {P : α → Prop}
    {m : SailM α} {f : α → SailM β} (hm : PreservesRegs m P) (hf : ∀ a, P a → DestCapWF rd (f a)) :
    DestCapWF rd (m >>= f) := by
  intro s b s' hrun v s'' hr
  sail_step hrun => a, s1, h
  exact hf a (hm s a s1 h).2 s1 b s' hrun v s'' hr

private theorem destCapWF_bind_pure {α : Type} {rd : regidx} {m : SailM α} {b : ExecutionResult}
    (hm : DestCapWF rd m) : DestCapWF rd (m >>= fun _ => Pure.pure b) := by
  intro s res s' hrun v s'' hr
  sail_step hrun => a, s1, h; obtain ⟨_, rfl⟩ := pure_ok_iff.mp hrun
  exact hm s a s1 h v s'' hr

theorem wY_bits_destCapWF (rd : regidx) {c : Capability} (hwf : capWellFormed c) :
    DestCapWF rd (wY_bits rd c) := fun _ _ _ hw _ _ hr => by
  rcases wY_bits_read_eq rd c hw hr with rfl | rfl
  · exact capWellFormed_null_cap
  · exact hwf

private theorem preservesRegs_rY_bits (r : regidx) : PreservesRegs (rY_bits r) := by
  cases r; exact preservesRegs_rX_full _

theorem execute_YSEALE_dest_wf (rd rs2 : regidx) : DestCapWF rd (execute_YSEALE rd rs2) :=
  destCapWF_bind_preserves (preservesRegs_rY_bits rs2) fun c2 _ =>
    destCapWF_bind_pure (wY_bits_destCapWF rd (capWellFormed_sealCap (capWellFormed_clearTagIf_malformed c2 (capIsSealed c2))))

theorem execute_YMODEW_dest_wf (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YMODEW rd rs1 rs2) := by
  unfold execute_YMODEW
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
    destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ => ?_
  simp only [pure_bind]
  refine destCapWF_bind_preserves (pureSail_canX _).toPreservesRegs fun _ _ => ?_
  have hwf1 := capWellFormed_clearTagIf_malformed c1 (capIsSealed c1)
  split
  · exact destCapWF_bind_preserves (pureSail_setCapMode _ _).toPreservesRegs fun _ hm =>
      destCapWF_bind_pure (wY_bits_destCapWF rd (hm.1 hwf1))
  · exact destCapWF_bind_pure (wY_bits_destCapWF rd hwf1)

theorem execute_YPERMC_dest_wf (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YPERMC rd rs1 rs2) := by
  unfold execute_YPERMC
  refine destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
    destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ =>
    destCapWF_bind_preserves (pureSail_getCapPermsLegalized c1).toPreservesRegs fun _ _ =>
    destCapWF_bind_preserves (pureSail_setArchPerms c1 _).toPreservesRegs fun _ ⟨_, hwf_imp, _⟩ => ?_
  simp only [pure_bind]
  refine destCapWF_bind_pure (wY_bits_destCapWF rd fun ht' => ?_)
  obtain ⟨ht_c, hcond⟩ := clearTagIf_tag_eq_true ht'
  simp only [Bool.or_eq_false_iff] at hcond
  exact hwf_imp (fun _ => hcond.2) ht_c

theorem execute_YADDRW_dest_wf (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YADDRW rd rs1 rs2) :=
  destCapWF_bind_preserves (preservesRegs_rY_bits rs1) fun c1 _ =>
  destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun a _ =>
  destCapWF_bind_preserves (pureSail_setCapAddrChecked_full c1 a false).toPreservesRegs fun _ ⟨hwf', _⟩ =>
  destCapWF_bind_pure (wY_bits_destCapWF rd hwf')

theorem execute_YHIW_dest_wf (rd rs1 rs2 : regidx) : DestCapWF rd (execute_YHIW rd rs1 rs2) :=
  destCapWF_bind_preserves (preservesRegs_rX_bits rs1) fun _ _ =>
  destCapWF_bind_preserves (preservesRegs_rX_bits rs2) fun _ _ =>
  destCapWF_bind_pure (wY_bits_destCapWF rd (capWellFormed_bitsToCap_false _))

/-! ### 2. Permission Legalization, Malformed Zeroing, and Load-Global (PR #43, #34, #45) -/

theorem legalizePermsAndMode_64_rules (p : ArchPerms) (m : PointerMode) :
    let r := legalizePermsAndMode_64 p m
    (r.1.C = true → r.1.R = true ∨ r.1.W = true) ∧
    (r.1.LG = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.LM = true → r.1.C = true ∧ r.1.R = true) ∧
    (r.1.SL = true → r.1.C = true ∧ r.1.W = true) ∧
    (r.1.ASR = true → r.1.X = true) ∧
    (r.2 = PointerMode.IntPtrMode → r.1.X = true) := by
  rcases p with ⟨_, _, _, _, _, _, _, _⟩
  cases m <;> simp only [legalizePermsAndMode_64, pointer_mode_encdec_backwards,
    Bool.or_eq_true, Bool.and_eq_true] <;> grind

theorem getCapPermsLegalized_malformed_zero (c : Capability) (hm : capIsMalformed c = true) :
    ∀ s res s', (getCapPermsLegalized c).run s = EStateM.Result.ok res s' →
      res = packPerms null_perms (zeros (n := 1)) (zeros (n := 4)) ∧
      _get_BitPerms_G res = 0#1 ∧ _get_BitPerms_SDP res = 0#4 := by
  intro s res s' hrun
  unfold getCapPermsLegalized at hrun; simp only [hm, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, by rw [← hrun.1]; decide, by rw [← hrun.1]; decide⟩

private theorem legalizeLoadedArchPerms_preserves_g (c auth : Capability) :
    PureSail (legalizeLoadedArchPerms c auth) (fun c' => c'.g = c.g) := by
  unfold legalizeLoadedArchPerms
  refine PureSail.bind (PureSail.andM (PureSail.pure trivial) (PureSail.bind (pureSail_canLM auth) fun _ _ => PureSail.pure trivial)) fun clearWLM _ =>
    PureSail.bind (PureSail.andM (PureSail.pure trivial) (PureSail.bind (pureSail_canLG auth) fun _ _ => PureSail.pure trivial)) fun clearLG _ => ?_
  dsimp only; cases (clearWLM || clearLG)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact PureSail.pure rfl
  · simp only [↓reduceIte]
    exact PureSail.bind (pureSail_getArchPermsLegalized c) fun _ _ =>
      (pureSail_setArchPerms c _).weaken fun _ ⟨hg, _⟩ => by rw [hg]

theorem legalizeLoadedPermissions_clears_g_without_LG (loaded auth : Capability) (ht : loaded.tag = true) :
    ∀ s res s', (legalizeLoadedPermissions loaded auth).run s = EStateM.Result.ok res s' →
      (canLG auth).run s = EStateM.Result.ok false s → res.g = 0#1 := by
  intro s res s' hrun hlg
  have hrg : (restrictLoadedG loaded auth).run s = EStateM.Result.ok { loaded with g := 0#1 } s := by
    unfold restrictLoadedG; simp only [EStateM.run] at hlg ⊢
    simp [ht, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hlg, Functions.not]
  unfold legalizeLoadedPermissions at hrun
  rw [esm_bind_ok hrg] at hrun; dsimp only at hrun; split at hrun
  · exact (legalizeLoadedArchPerms_preserves_g _ auth s res s' hrun).2.1
  · exact (pure_ok_iff.mp hrun).1 ▸ rfl

/-! ### 3. Zero-Length CBO, Whole-Line `cbo.inval`, and Fetch Checks (PR #51, `840093c`, `04367e2`) -/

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

theorem ext_data_get_addr_cbo_inval_spec (base_reg : regidx) (offset : BitVec 64) (width : Nat) :
    ∀ s vaddr s',
      (ext_data_get_addr base_reg offset (AccessType.Cache CacheAccessType.Inval) width).run s =
        EStateM.Result.ok (Ext_DataAddr_Check.Ext_DataAddr_OK vaddr) s' →
      ∃ auth_val, capTaggedAndNotMalformed auth_val = true ∧ capIsSealed auth_val = false ∧
        (canR auth_val).run s' = EStateM.Result.ok true s' ∧
        (canW auth_val).run s' = EStateM.Result.ok true s' ∧
        (inCapBounds auth_val (bits_of_virtaddr vaddr) width).run s' = EStateM.Result.ok true s' := by
  intro s vaddr s' hrun
  unfold ext_data_get_addr at hrun
  sail_step hrun => _, s0, ha; rw [(sail_assert_ok_elim ha).2] at hrun
  sail_step hrun => ⟨auth_val, newAddr⟩, s1, _; dsimp only at hrun; simp only [bind_assoc] at hrun
  sail_step hrun => hasR, s2, hr
  have hs2 := (pureSail_canR auth_val).stateEq hr; rw [hs2] at hr hrun
  sail_step hrun => hasW, s3, hw
  have hs3 := (pureSail_canW auth_val).stateEq hw; rw [hs3] at hw hrun
  simp only [pure_bind] at hrun; sail_step hrun => okCond, s4, hcond
  cases okCond with
  | false => cases (pure_ok_iff.mp hrun).1
  | true =>
    simp only [↓reduceIte, pure_ok_iff] at hrun; obtain ⟨hvaddr, hs4'⟩ := hrun; cases hvaddr
    obtain ⟨htm, h1⟩ := andM_pure_ok_true hcond
    obtain ⟨hns, h2⟩ := andM_pure_ok_true h1
    obtain ⟨rfl, h3⟩ := andM_pure_ok_true h2
    obtain ⟨rfl, h4⟩ := andM_pure_ok_true h3
    obtain ⟨se, he1, h5⟩ := andM_ok_true h4; rw [orM_validAddr_capBoundsInfinite_stateEq he1] at h5
    obtain ⟨sf, hf1, h6⟩ := andM_ok_true h5
    rw [(pureSail_anyByteInCapBounds auth_val _ _).stateEq hf1, orM_pure_false] at h6
    have hs4 := (pureSail_inCapBounds auth_val _ _).stateEq h6
    rw [hs4] at h6 hs4'; rw [← hs4']
    exact ⟨auth_val, htm, by simpa [Functions.not] using hns, hr, hw, h6⟩

theorem cheri_fetch_addr_check_ok_spec (addr : BitVec 64) (auth_cap : Capability) (len : Nat) :
    ∀ s vaddr s', s.regs.get? Register.debug_mode_active = some false →
      (cheri_fetch_addr_check addr addr auth_cap len).run s =
        EStateM.Result.ok (Ext_FetchAddr_Check.Ext_FetchAddr_OK vaddr) s' →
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
    have hs1 := (pureSail_inCapBounds auth_cap _ _).stateEq hinb; rw [hs1] at hinb
    exact ⟨htm, by simpa [Functions.not] using hns, hx, hinb⟩

/-! ### 4. PTE Permissions & `AMOSwapCap` Trap-Before-Write (PR #44, #40, #38) -/

theorem pte_permission_ok_amoswap_checks_read
    (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : ∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_YRGE ms = 1#1)
    (hyr : _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1)
    (hyrg : _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1)
    (hrun : (pte_permission_ok (AccessType.ReadWrite (ext_access_type.Tagged, ext_access_type.Tagged))
              priv mxr do_sum pte (some ext) ptw).run s = EStateM.Result.ok (ok, ptw') s') :
    ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadClear := by
  unfold pte_permission_ok at hrun; obtain ⟨ms, hms_get, hyrge⟩ := hms
  cases priv with
  | Machine => sail_step hrun => _, _, h; exact False.elim (internal_error_not_ok h)
  | User | Supervisor =>
    unfold pte_rwxu_permission_ok at hrun
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms_get, hyrge, show (1#1 == 0#1) = false by decide,
               Bool.false_eq_true, ↓reduceIte, isTaggedRead, hyr, hyrg] at hrun
    cases hrun; rfl

theorem pte_permission_ok_u_before_cheri_st
    (ac : AccessType ext_access_type) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10)
    (ptw : ext_ptw) (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hu0 : _get_PTE_Flags_U pte = 0#1)
    (hrun : (pte_permission_ok ac Privilege.User mxr do_sum pte (some ext) ptw).run s =
      EStateM.Result.ok (ok, ptw') s') : ptw'.cheri_page_fault = none := by
  unfold pte_permission_ok at hrun; sail_step hrun => _, s1, _
  simp only [pure_bind, bind_assoc, hu0, show (0#1 == 1#1) = false by decide,
             Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
  sail_step hrun => ms, s2, _
  cases hy : (_get_Mstatus_YRGE ms == 0#1)
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hrun
    sail_step hrun => _, _, _; cases (pure_ok_iff.mp hrun).1; rfl
  · simp only [hy, ↓reduceIte] at hrun
    cases hp : (_get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) == 0#1) <;>
      (simp only [hp, Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at hrun; cases hrun.1; rfl)

theorem execute_AMOSwapCap_trap_before_write
    (rd rs2 rs1 : regidx) (aq rl : Bool) (s : State) (res : ExecutionResult) (s' : State)
    (vaddr : virtaddr) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (v : Capability)
    (auth_val rs2_cap : Capability) (typ : AccessType ext_access_type)
    (s1 s2 s3 s4 s5 : State)
    (h1 : (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = EStateM.Result.ok (auth_val, vaddr) s1)
    (h2 : (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 = EStateM.Result.ok none s2)
    (h3 : (do let c ← rY_bits rs2
              let c ← pure (clearTagIf c (Functions.not (← canC auth_val)))
              let c ← legalizeStoredPermissions c auth_val
              let t ← pure (AccessType.ReadWrite (← if ← canC auth_val then pure ext_access_type.Tagged else pure ext_access_type.Data,
                                                  if c.tag then ext_access_type.Tagged else ext_access_type.Data))
              pure (c, t)).run s2 = EStateM.Result.ok (rs2_cap, typ) s3)
    (h4 : (translateAddr vaddr typ).run s3 = EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s4)
    (h5 : (mem_read_cap typ addr pbmt aq (aq && rl) false).run s4 = EStateM.Result.ok (.Ok v) s5)
    (hea : mem_write_ea_cap addr (aq && rl) rl false = .Ok ())
    (htrap : cap_load_should_trap ptw v.tag = true)
    (hrun : (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = EStateM.Result.ok res s') :
    res = ExecutionResult.Translate_Exception
            (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ptw) ∧
    s' = s5 := by
  unfold execute_AMOSwapCap at hrun
  rw [esm_bind_ok h1, esm_bind_ok h2] at hrun; dsimp only at hrun
  sail_step h3 => c0, s2a, hr2; rw [esm_bind_ok hr2] at hrun
  sail_step h3 => b1, s2b, hc1; rw [esm_bind_ok hc1] at hrun
  simp only [pure_bind] at h3 hrun
  sail_step h3 => c1, s2c, hls; rw [esm_bind_ok hls] at hrun
  simp only [bind_assoc] at h3 hrun
  sail_step h3 => b2, s2d, hc2; rw [esm_bind_ok hc2] at hrun
  cases b2 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pure_ok_iff] at h3 hrun
    obtain ⟨hpair, rfl⟩ := h3; cases hpair
    rw [esm_bind_ok h4] at hrun; dsimp only at hrun; rw [hea] at hrun; dsimp only at hrun
    rw [esm_bind_ok h5] at hrun; dsimp only at hrun
    simp only [htrap, ↓reduceIte, pure_ok_iff] at hrun
    exact ⟨hrun.1.symm, hrun.2.symm⟩)

end CheriProofs
