/-
  CheriProofs.Memory.VmemContract
  ========================
  Lightweight, mode-independent virtual-memory contract shared by the sandboxing,
  confidentiality, and mutual-distrust proofs across both Svadu and Svade.

  TODO(svadu-vmem): Hardware page-table walking, TLB fills, and Svadu A/D/YD PTE
  updates are currently assumed semantically well-behaved via the `VmemContract`
  hypothesis (an explicit `Prop` record, with zero custom postulates). Bare translation mode
  (`satp.MODE = 0`) is discharged unconditionally under both Svadu and Svade via
  `VmemContract.ofBare` and `SharedVmemContract.ofBare`.
-/

import CheriProofs.Auto.NonCapEffect

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open virtaddr physaddr

/-! ### 1. Region Definitions, Disjointness & `MemTagsEqOn` -/

/-- Physical address regions `P` and `Q` are disjoint. -/
def DisjointPAddr (P Q : BitVec 64 → Prop) : Prop :=
  ∀ pa, P pa → ¬ Q pa

/-- Virtual/physical sandbox region paired with a disjoint protected host region. -/
structure VmemRegions where
  sandboxVAddr : BitVec 64 → Prop
  sandboxPAddr : BitVec 64 → Prop
  hostPAddr : BitVec 64 → Prop

/-- Complement of a granule-closed physical address predicate is granule-closed. -/
theorem GranuleClosed.compl {P : BitVec 64 → Prop} (h : GranuleClosed P) :
    GranuleClosed (fun a => ¬ P a) :=
  fun a b hab hna hb => hna (h b a hab.symm hb)

/-- Union of two granule-closed physical address predicates is granule-closed. -/
theorem GranuleClosed.union {P Q : BitVec 64 → Prop}
    (hP : GranuleClosed P) (hQ : GranuleClosed Q) : GranuleClosed (fun a => P a ∨ Q a) :=
  fun a b hab h => h.elim (fun ha => Or.inl (hP a b hab ha)) (fun ha => Or.inr (hQ a b hab ha))

/-- Every raw byte and capability-tag slot inside `Region` agrees between `s1` and `s2`. -/
structure MemTagsEqOn (Region : BitVec 64 → Prop) (s1 s2 : State) : Prop where
  memEqOn : ∀ addr : BitVec 64, Region addr → s2.mem[addr.toNat]? = s1.mem[addr.toNat]?
  tagsEqOn : ∀ addr : BitVec 64, Region addr → ∀ b : Bool,
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s2 = .ok b s2 ↔
    (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok b s1

theorem MemTagsEqOn.refl (Region : BitVec 64 → Prop) (s : State) : MemTagsEqOn Region s s :=
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem MemTagsEqOn.symm {Region : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEqOn Region s1 s2) : MemTagsEqOn Region s2 s1 :=
  ⟨fun a ha => (h.memEqOn a ha).symm, fun a ha b => (h.tagsEqOn a ha b).symm⟩

theorem MemTagsEqOn.trans {Region : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : MemTagsEqOn Region s1 s2) (h23 : MemTagsEqOn Region s2 s3) :
    MemTagsEqOn Region s1 s3 :=
  ⟨fun a ha => (h23.memEqOn a ha).trans (h12.memEqOn a ha),
   fun a ha b => (h23.tagsEqOn a ha b).trans (h12.tagsEqOn a ha b)⟩

theorem MemTagsEqOn.weaken {R1 R2 : BitVec 64 → Prop} {s1 s2 : State}
    (hsub : ∀ a, R1 a → R2 a) (h : MemTagsEqOn R2 s1 s2) : MemTagsEqOn R1 s1 s2 :=
  ⟨fun a ha => h.memEqOn a (hsub a ha), fun a ha b => h.tagsEqOn a (hsub a ha) b⟩

theorem MemTagsEqOutside.toMemTagsEqOn {Outside Region : BitVec 64 → Prop} {s1 s2 : State}
    (hdisj : ∀ a, Outside a → ¬ Region a) (h : MemTagsEqOutside Outside s1 s2) :
    MemTagsEqOn Region s1 s2 :=
  ⟨fun a ha => h.memEqOutside a (fun ho => hdisj a ho ha),
   fun a ha b => h.tagsEqOutside a (fun ho => hdisj a ho ha) b⟩

theorem MemTagsEq.toMemTagsEqOn {Region : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEq s1 s2) : MemTagsEqOn Region s1 s2 :=
  ⟨fun _ _ => by rw [h.memEq], fun _ _ b => h.tagsEq _ b⟩

theorem MemTagsEqOutside.of_compl_toOn {Target : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEqOutside (fun a => ¬ Target a) s1 s2) :
    MemTagsEqOn Target s1 s2 :=
  ⟨fun a ha => h.memEqOutside a (fun hn => hn ha),
   fun a ha b => h.tagsEqOutside a (fun hn => hn ha) b⟩

/-! ### 2. Minimal Control-Register Congruence for `translationMode` -/

private theorem mstatus_masked_eq_of_ctrl {s0 s : State} {m : BitVec 64}
    (hctrl : MstatusCtrlEq s0 s) (hgm : s.regs.get? Register.mstatus = some m) :
    ∃ m0, s0.regs.get? Register.mstatus = some m0 ∧
      m0 &&& mstatusCtrlMask = m &&& mstatusCtrlMask := by
  unfold MstatusCtrlEq at hctrl
  rw [hgm] at hctrl
  cases hg0 : s0.regs.get? Register.mstatus with
  | none => rw [hg0] at hctrl; cases hctrl
  | some m0 =>
    rw [hg0] at hctrl
    exact ⟨m0, rfl, Option.some.inj hctrl⟩

private theorem mstatus_sxl_eq_of_masked {m0 m : BitVec 64}
    (h : m0 &&& mstatusCtrlMask = m &&& mstatusCtrlMask) :
    _get_Mstatus_SXL m0 = _get_Mstatus_SXL m := by
  unfold _get_Mstatus_SXL mstatusCtrlMask Sail.BitVec.extractLsb at *
  bv_decide

private theorem pureSail_architecture_backwards (b : BitVec 2) :
    PureSail (architecture_backwards b) := by
  intro s a s' hr
  unfold architecture_backwards at hr ⊢
  match b with
  | 0b01#2 | 0b10#2 | 0b11#2 =>
    obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp hr; exact ⟨rfl, trivial, fun _ => rfl⟩
  | 0b00#2 => exact False.elim (internal_error_not_ok hr)

/-- `translationMode` depends only on `CtrlRegsEq` (`mstatus.SXL` and `satp`). -/
theorem translationMode_congr {s0 s : State} (hctrl : CtrlRegsEq s0 s)
    (priv : Privilege) {mode : SATPMode} (hrun : (translationMode priv).run s = .ok mode s) :
    (translationMode priv).run s0 = .ok mode s0 := by
  unfold translationMode at hrun ⊢
  cases priv with
  | Machine => exact (pure_ok_iff.mp hrun).1 ▸ rfl
  | Supervisor | User =>
    dsimp only at hrun ⊢
    rw [ite_eq_right (by decide)] at hrun ⊢
    sail_step hrun => m, sm, hm
    obtain ⟨hgm, hsm⟩ := readReg_ok_elim hm; rw [hsm] at hrun
    obtain ⟨m0, hgm0, hmask⟩ := mstatus_masked_eq_of_ctrl hctrl.2 hgm
    rw [esm_bind_ok (readReg_eval hgm0)]
    unfold get_mstatus_SXL at hrun ⊢
    rw [← mstatus_sxl_eq_of_masked hmask] at hrun
    sail_step hrun => arch, sarch, harch
    rw [(pureSail_architecture_backwards _).stateEq harch] at hrun
    simp only [esm_bind_ok ((pureSail_architecture_backwards _).transfer harch s0)]
    have hsatp_eq : s0.regs.get? Register.satp = s.regs.get? Register.satp :=
      (hctrl.regs Register.satp (by decide)).symm
    cases arch with
    | RV64 =>
      dsimp only at hrun ⊢
      simp only [bind_assoc] at hrun ⊢
      sail_step hrun => _, sa, ha; obtain ⟨hca, hsa⟩ := sail_assert_ok_elim ha; subst sa
      have ha0 : (sail_assert (Functions.xlen ≥b 64) "riscv_vmem.sail:178.25-178.26").run s0 = .ok () s0 := by
        unfold sail_assert PreSail.sail_assert; simp only [hca, ↓reduceIte]; rfl
      sail_step hrun => satp_v, ssatp, hsatp
      obtain ⟨hgs, hss⟩ := readReg_ok_elim hsatp; subst ssatp
      simp only [pure_bind] at hrun
      simp only [esm_bind_ok ha0, esm_bind_ok (readReg_eval (hsatp_eq ▸ hgs)), pure_bind]
      cases hsm : satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 satp_v)) with
      | some _ => simp only [hsm] at hrun; exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | none => simp only [hsm] at hrun; exact False.elim (internal_error_not_ok hrun)
    | RV32 =>
      dsimp only at hrun ⊢
      simp only [bind_assoc] at hrun ⊢
      sail_step hrun => satp_v, ssatp, hsatp
      obtain ⟨hgs, hss⟩ := readReg_ok_elim hsatp; subst ssatp
      simp only [pure_bind] at hrun
      simp only [esm_bind_ok (readReg_eval (hsatp_eq ▸ hgs)), pure_bind]
      cases hsm : satpMode_of_bits .RV32 (0b000#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb satp_v 31 0))) with
      | some _ => simp only [hsm] at hrun; exact (pure_ok_iff.mp hrun).1 ▸ rfl
      | none => simp only [hsm] at hrun; exact False.elim (internal_error_not_ok hrun)
    | RV128 =>
      dsimp only at hrun
      sail_step hrun => _, _, herr
      exact False.elim (internal_error_not_ok herr)

/-! ### 3. Mode-Independent `VmemContract` & Bare-Mode Discharge -/

/-- Explicit virtual-memory contract capturing the semantic invariance properties
    needed by sandbox, confidentiality, and mutual-distrust proofs.

    TODO(svadu-vmem): Discharge for paged translation modes by showing hardware
    page-table walking and Svadu A/D/YD PTE updates preserve translation soundness
    and do not touch `R.hostPAddr`. Already discharged unconditionally for Bare
    mode (`satp.MODE = 0`) via `VmemContract.ofBare`. -/
structure VmemContract (R : VmemRegions) where
  inv : State → Prop
  translate_step :
    ∀ vAddr ac s res s',
      inv s →
      (translateAddr vAddr ac).run s = .ok res s' →
      NonCapStep s s' ∧ CtrlRegsEq s s' ∧ inv s' ∧ MemTagsEqOn R.hostPAddr s s'
  translate_subpage :
    ∀ va bytes ac pa pbmt ep s s',
      inv s →
      0 < bytes →
      va.toNat % 4096 + bytes ≤ 4096 →
      (∀ k < bytes, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k))) →
      (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s' →
      pa.toNat + bytes ≤ 2 ^ 64 ∧
      ∀ k < bytes, R.sandboxPAddr (BitVec.ofNat 64 (pa.toNat + k))
  preserves_mem_write :
    ∀ s s',
      s'.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active →
      s'.regs.get? Register.true_cur_privilege = s.regs.get? Register.true_cur_privilege →
      CtrlRegsEq s s' →
      TlbSubset s s' →
      MemTagsEqOutside R.sandboxPAddr s s' →
      inv s → inv s'

/-- Pointwise (`bytes = 1`) specialization of `VmemContract.translate_subpage`. -/
theorem VmemContract.translate_pointwise {R : VmemRegions} (vc : VmemContract R)
    {va : BitVec 64} {ac : AccessType ext_access_type}
    {pa : BitVec 64} {pbmt : PBMT} {ep : ext_ptw} {s s' : State}
    (hinv : vc.inv s)
    (hva : R.sandboxVAddr va)
    (hrun : (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s') :
    R.sandboxPAddr pa := by
  have hsub : va.toNat % 4096 + 1 ≤ 4096 := by have := Nat.mod_lt va.toNat (by decide : 0 < 4096); omega
  have hvin : ∀ k < 1, R.sandboxVAddr (BitVec.ofNat 64 (va.toNat + k)) := by
    intro k hk; rw [Nat.lt_one_iff.mp hk]; simpa [BitVec.ofNat_toNat] using hva
  have hpa := (vc.translate_subpage va 1 ac pa pbmt ep s s' hinv (by omega) hsub hvin hrun).2 0 (by omega)
  simpa [BitVec.ofNat_toNat] using hpa

/-- Updating only `hart_state` preserves `vc.inv`. -/
theorem VmemContract.insert_hart_state {R : VmemRegions} (vc : VmemContract R)
    (htag : TagRamContract) (hs : HartState) {s : State} (hinv : vc.inv s) :
    vc.inv { s with regs := s.regs.insert Register.hart_state hs } := by
  refine vc.preserves_mem_write s _ ?_ ?_ ?_ ?_ ?_ hinv
  · simp [Std.ExtDHashMap.get?_insert]
  · simp [Std.ExtDHashMap.get?_insert]
  · exact ⟨fun r hr => by
      have hne : (Register.hart_state == r) = false :=
        beq_eq_false_iff_ne.mpr fun h => by subst h; simp [isCtrlReg] at hr
      simp [Std.ExtDHashMap.get?_insert, hne],
      by unfold MstatusCtrlEq; simp [Std.ExtDHashMap.get?_insert]⟩
  · intro i hi ent ⟨t, ht, hent⟩
    have hne : (Register.hart_state == Register.tlb) = false := by decide
    simp only [Std.ExtDHashMap.get?_insert, hne, Bool.false_eq_true, ↓reduceDIte] at ht
    exact ⟨t, ht, hent⟩
  · exact MemTagsEq.toOutside R.sandboxPAddr ⟨rfl, fun ta b => htag.read_indep_regs_mem ta s _ s.mem b⟩

/-- Helper: in Bare translation mode (`satp.MODE = 0`), `translateAddr` is pure identity. -/
theorem translateAddr_bare_eq {s s' : State} {vAddr : virtaddr}
    {ac : AccessType ext_access_type}
    {res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)}
    (hbare : ∀ p, (translationMode p).run s = .ok .Bare s)
    (hrun : (translateAddr vAddr ac).run s = .ok res s') :
    res = .Ok (Physaddr (zero_extend (m := 64) (bits_of_virtaddr vAddr)), PBMT.PMA, init_ext_ptw) ∧
    s' = s := by
  unfold translateAddr at hrun
  sail_step hrun => m, s1, hm
  rw [(readReg_ok_elim hm).2] at hrun
  sail_step hrun => p, s2, hp
  rw [stateEq_cur_privilege s p s2 hp] at hrun
  sail_step hrun => eff, s3, heff
  rw [stateEq_effectivePrivilege ac m p s eff s3 heff] at hrun
  rw [esm_bind_ok (hbare eff)] at hrun
  simp only [show (SATPMode.Bare == SATPMode.Bare) = true by decide, ↓reduceIte, pure_ok_iff] at hrun
  exact ⟨hrun.1.symm, hrun.2.symm⟩

/-- Unconditional mode-independent `VmemContract` for Bare translation mode (`satp.MODE = 0`),
    valid under both Svadu and Svade. -/
def VmemContract.ofBare (R : BitVec 64 → Prop) : VmemContract ⟨R, R, fun a => ¬ R a⟩ where
  inv s := ∀ p, (translationMode p).run s = .ok .Bare s
  translate_step vAddr ac s res s' hbare hrun := by
    have hs' : s' = s := (translateAddr_bare_eq hbare hrun).2
    subst s'
    exact ⟨NonCapStep.refl s, CtrlRegsEq.refl s, hbare, MemTagsEqOn.refl _ s⟩
  translate_subpage va bytes ac pa pbmt ep s s' hbare _ hsub hvin hrun := by
    obtain ⟨hres, _⟩ := translateAddr_bare_eq hbare hrun
    have hpa_eq : pa = va := by
      have h := congrArg (fun r => match r with | .Ok (Physaddr p, _, _) => p | _ => 0#64) hres
      simpa [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend] using h
    have hnowrap : va.toNat + bytes ≤ 2 ^ 64 := by
      have hlt := va.isLt
      have h4096 : va.toNat % 4096 + bytes ≤ 4096 := hsub
      omega
    subst pa
    exact ⟨hnowrap, hvin⟩
  preserves_mem_write s s' _ _ hctrl _ _ hbare p :=
    translationMode_congr hctrl.symm p (hbare p)

/-! ### 4. `SharedVmemContract` for Local-Capability Non-Leakage -/

/-- Mode-independent reverse virtual-memory contract for local-capability non-leakage:
    every translation targeting `SharedPAddr` must originate from a VA in `SharedVAddr`. -/
structure SharedVmemContract {R : VmemRegions} (vc : VmemContract R)
    (SharedVAddr SharedPAddr : BitVec 64 → Prop) : Prop where
  translate_reverse :
    ∀ va ac pa pbmt ep s s',
      vc.inv s →
      (translateAddr (Virtaddr va) ac).run s = .ok (.Ok (Physaddr pa, pbmt, ep)) s' →
      SharedPAddr pa →
      SharedVAddr va

/-- In Bare mode, `SharedVmemContract (VmemContract.ofBare R) R R` holds unconditionally. -/
theorem SharedVmemContract.ofBare (R : BitVec 64 → Prop) :
    SharedVmemContract (VmemContract.ofBare R) R R :=
  ⟨fun va _ pa _ _ _ _ hbare hrun hpa => by
    obtain ⟨hres, _⟩ := translateAddr_bare_eq hbare hrun
    have hpa_eq : pa = va := by
      have h := congrArg (fun r => match r with | .Ok (Physaddr p, _, _) => p | _ => 0#64) hres
      simpa [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend] using h
    exact hpa_eq ▸ hpa⟩

/-- When `SharedVAddr` covers all virtual addresses, `SharedVmemContract` holds vacuously. -/
theorem SharedVmemContract.univ {R : VmemRegions} (vc : VmemContract R)
    (SharedPAddr : BitVec 64 → Prop) :
    SharedVmemContract vc (fun _ => True) SharedPAddr :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

end CheriProofs
