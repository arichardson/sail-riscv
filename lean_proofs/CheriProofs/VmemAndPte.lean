/-
  CheriProofs.VmemAndPte
  ======================
  Complete VATP (Virtual Address Translation Process) and CHERI PTE properties
  verified directly against `riscv/riscv-cheri` (`cheri-pte-ext.adoc`):

  1. Exact iff characterization of `ext_pte_is_invalid` (non-leaf `rvy ≠ 0`,
     `YRGE = 0` reserved bits `[57:55]`).
  2. Exact VATP fault-priority theorems on `pte_permission_ok` + `translationException`:
     - Step 6 (`pte.U` / `SUM`) outranks Step 7 (`CheriPage_St`).
     - Step 7 (`CheriPage_St`: `Y=0` when `YRGE=0`, or `YW=0` when `YRGE=1`)
       intentionally outranks Step 9 (`pte.W = 0` → `E_SAMO_Page_Fault`), per
       `cheri-pte-ext.adoc:228-258`.
     - Complete iff characterization of `pte_permission_ok` acceptance (`ok = true`)
       and Sv32 (`ext = none`) transparency.
  3. Exact bit-level preservation of `updated_cheri_pte_bits` (`pte' = pte ||| (1#64 <<< 58)`
     — ONLY bit 58 (`YD`) is set, preserving all PPN/PBMT/N/flags/YW/YR/YRG bits)
     and complete specifications of `update_pte` for BOTH **Svade** (`update_pte_svade_spec`)
     and **Svadu** (`update_pte_svadu_spec`, atomically updating `A`, `D`, and `YD` via
     `write_pte` while preserving all other 61 bits).
  4. End-to-end `translate_TLB_hit` Svade and Svadu `YD` vs `A/D` theorems across Sv39/Sv48/Sv57:
     - Svade positive theorem: when `A=1 ∧ D=1`, `YW=1`, `YD=0` on a tagged store/AMO,
       `translate_TLB_hit` reaches `update_pte` and raises `CheriPage_St`.
     - Svade formal discrepancy theorem: when `A=0 ∨ D=0` with `YW=1 ∧ YD=0`,
       `translate_TLB_hit` short-circuits in `pte_permission_ok` with
       `cheri_page_fault = none` (raising standard `E_SAMO_Page_Fault` instead of
       `CheriPage_St`, contradicting `cheri-pte-ext.adoc:237` Step 10).
     - Svadu positive theorem (`translate_TLB_hit_svadu_yd0_updates_pte_and_tlb`):
       when `YW=1 ∧ YD=0` (regardless of `A`/`D`), `translate_TLB_hit` writes
       `ent.pte ||| (1 <<< 6) ||| (1 <<< 7) ||| (1 <<< 58)` via `write_pte`, updates
       `Register.tlb`, and succeeds (or raises `E_SAMO_Access_Fault` on `write_pte` error).
  5. Exhaustive `translationException` mapping for `InstructionFetch`, `Cache .Zero`,
     `PTW_Invalid_PTE`, `PTW_Misaligned`, and `PTW_PTE_Update`.
-/

import CheriProofs.CapLoadStorePermissions

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs

private theorem bv1_eq_zero_or_one (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem sailME_lift_bind_run {α β : Type} (m : SailM α) (f : α → SailME β β)
    {s s1 : State} {a : α} (hm : m.run s = .ok a s1) :
    (SailME.run ((liftM m : SailME β α) >>= f)).run s =
      (SailME.run (f a)).run s1 := by
  unfold EStateM.run at hm
  unfold SailME.run PreSail.PreSailME.run EStateM.run
  simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
             Functor.map, EStateM.map, liftM, monadLift, MonadLiftT.monadLift,
             MonadLift.monadLift, ExceptT.lift, EStateM.bind, Pure.pure, hm]

private theorem sailME_throw_bind_run {α β : Type} (e : β) (f : α → SailME β β) (s : State) :
    (SailME.run (SailME.throw e >>= f)).run s = .ok e s := rfl

private theorem sailME_pure_run {β : Type} (b : β) (s : State) :
    (SailME.run (Pure.pure b : SailME β β)).run s = .ok b s := rfl

/-! ### 1. Complete Exact Iff Characterization of `ext_pte_is_invalid` -/

/-- Exact iff characterization of `ext_pte_is_invalid` for 64-bit PTEs (`some ext`):
    `ext_pte_is_invalid` returns `true` iff EITHER:
    - the PTE is a non-leaf pointer (`pte_is_ptr pte_flags = true`) with `ext.rvy ≠ 0`, OR
    - `mstatus.YRGE = 0` and the reserved lower 3 bits of `rvy` (`bits [57:55]`) are nonzero. -/
theorem ext_pte_is_invalid_iff (pte_flags : BitVec 8) (ext : BitVec 10) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) :
    (ext_pte_is_invalid pte_flags (some ext)).run s =
      .ok ((((_get_PTE_Ext_rvy ext) != 0#4) && pte_is_ptr pte_flags) ||
           ((_get_Mstatus_YRGE ms == 0#1) &&
            (_get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) != 0#3))) s := by
  unfold ext_pte_is_invalid
  have hz4 : zeros (n := 4) = 0#4 := BitVec.zero_eq (n := 4)
  have hz3 : zeros (n := 3) = 0#3 := BitVec.zero_eq (n := 3)
  simp only [hz4, hz3]
  cases h1 : ((_get_PTE_Ext_rvy ext != 0#4) && pte_is_ptr pte_flags)
  · simp only [orM, toBool, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
               hms, Bool.false_or]
  · simp only [orM, toBool, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               Bool.true_or]

/-! ### 1b. CHERI PTE `Y` / `YW` / `YR` / `YRG` / `YD` Proofs & Svade Bug Witness -/

def pteUOk (ac : AccessType ext_access_type) (priv : Privilege) (do_sum : Bool) (pte : BitVec 8) : Bool :=
  match (ac, priv) with
  | (_, Privilege.User) => _get_PTE_Flags_U pte == 1#1
  | (AccessType.InstructionFetch (), Privilege.Supervisor) => _get_PTE_Flags_U pte == 0#1
  | (_, Privilege.Supervisor) => (_get_PTE_Flags_U pte == 0#1) || do_sum
  | (_, Privilege.Machine) => false

private theorem pte_u_ok_step (ac : AccessType ext_access_type) (priv : Privilege) (do_sum : Bool) (pte : BitVec 8)
    {file : String} {line : Int} {msg : String} {s s' : State} {b : Bool}
    (h : (match (ac, priv) with
      | (_, Privilege.User) => (Pure.pure (_get_PTE_Flags_U pte == 1#1) : SailM Bool)
      | (AccessType.InstructionFetch (), Privilege.Supervisor) => Pure.pure (_get_PTE_Flags_U pte == 0#1)
      | (_, Privilege.Supervisor) => Pure.pure ((_get_PTE_Flags_U pte == 0#1) || do_sum)
      | (_, Privilege.Machine) => internal_error file line msg).run s = .ok b s') :
    s' = s ∧ b = pteUOk ac priv do_sum pte := by
  cases priv with
  | Machine => exact False.elim (internal_error_not_ok h)
  | User => obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩
  | Supervisor => cases ac <;> (obtain ⟨rfl, rfl⟩ := pure_ok_iff.mp h; exact ⟨rfl, rfl⟩)

private theorem some_cheri_st_beq_none : ((some CheriPageAccess.CheriPage_St : Option CheriPageAccess) == none) = false := rfl

theorem pte_permission_ok_YRGE0_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge0 : _get_Mstatus_YRGE ms = 0#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext))
    let pte_u_ok := pteUOk ac priv do_sum pte
    (y = 0#1 →
      ptw'.cap_load_behaviour = (if isTaggedRead ac then .CapLoadClear else .CapLoadOk) ∧
      ptw'.cheri_page_fault = (if pte_u_ok && isTaggedWrite ac then some .CheriPage_St else none) ∧
      ((pte_u_ok && isTaggedWrite ac) = true → ok = false)) ∧
    (y = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk ∧ ptw'.cheri_page_fault = none) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => _, s1, hrwx; rw [stateEq_pte_rwxu_permission_ok ac priv mxr do_sum pte _ _ _ hrwx] at hrun
  simp only [pure_bind] at hrun; sail_step hrun => _, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             hms, hyrge0, beq_self_eq_true, ↓reduceIte] at hrun
  dsimp only; constructor
  · intro hy0; simp only [hy0, beq_self_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨hok, hptw⟩, _⟩; rw [← hptw]
    refine ⟨by cases isTaggedRead ac <;> rfl, by cases (_ && isTaggedWrite ac) <;> rfl, fun hst => ?_⟩
    rw [← hok]; simp only [hst, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false]
  · intro hy1; simp only [hy1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      EStateM.Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨_, hptw⟩, _⟩; rw [← hptw]; exact ⟨rfl, rfl⟩

private theorem pte_yr1_clb_eval (pte : BitVec 8) (yrg : BitVec 1) (s s4 : State) (ms : BitVec 64)
    (clb : CapLoadBehaviour) (hms : s.regs.get? Register.mstatus = some ms)
    (h : (if (_get_PTE_Flags_U pte == 1#1) = true then do
        let m ← readReg Register.mstatus
        if (yrg != _get_Mstatus_UYRG m) = true then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure .CapLoadOk
      else do
        let m ← readReg Register.mstatus
        if (yrg != _get_Mstatus_SYRG m) = true then Pure.pure CapLoadBehaviour.CapLoadTrap else Pure.pure .CapLoadOk).run s =
      .ok clb s4) :
    clb = if yrg != (if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms)
          then .CapLoadTrap else .CapLoadOk := by
  cases hu : (_get_PTE_Flags_U pte == 1#1)
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sail_step h => m', _, hm'; obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
    cases hne : (yrg != _get_Mstatus_SYRG ms) <;>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h ⊢ <;> exact h.1.symm
  · simp only [hu, ↓reduceIte] at h ⊢
    sail_step h => m', _, hm'; obtain ⟨hgm, _⟩ := readReg_ok_elim hm'; rw [hms] at hgm; cases hgm
    cases hne : (yrg != _get_Mstatus_UYRG ms) <;>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h ⊢ <;> exact h.1.symm

theorem pte_permission_ok_YRGE1_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
    let yw := _get_PTE_RVY_SVYRG_YW rvy; let yr := _get_PTE_RVY_SVYRG_YR rvy; let yrg := _get_PTE_RVY_SVYRG_YRG rvy
    let xYRG := if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
    let pte_u_ok := pteUOk ac priv do_sum pte
    ptw'.cheri_page_fault = (if (pte_u_ok && isTaggedWrite ac) && (yw == 0#1) then some .CheriPage_St else none) ∧
    (((pte_u_ok && isTaggedWrite ac) && (yw == 0#1)) = true → ok = false) ∧
    (isTaggedRead ac = false → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw'.cap_load_behaviour = .CapLoadClear) ∧
    (isTaggedRead ac = true → yr = 0#1 → yrg = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg = xYRG → ptw'.cap_load_behaviour = .CapLoadOk) ∧
    (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw'.cap_load_behaviour = .CapLoadTrap) := by
  unfold pte_permission_ok at hrun
  sail_step hrun => _, s1, hrwx; rw [stateEq_pte_rwxu_permission_ok ac priv mxr do_sum pte _ _ _ hrwx] at hrun
  simp only [pure_bind] at hrun; sail_step hrun => _, s2, hu_ok
  have ⟨hs2, hu_eq⟩ := pte_u_ok_step ac priv do_sum pte hu_ok; subst s2; subst hu_eq
  simp only [bind_assoc] at hrun; sail_step hrun => ms', s3, hms'
  obtain ⟨hget, hs3⟩ := readReg_ok_elim hms'; subst hs3; rw [hms] at hget; cases hget
  simp only [hyrge1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, bind_assoc] at hrun
  sail_step hrun => clb, s4, hclb; simp only [pure_bind, pure_ok_iff] at hrun
  obtain ⟨hpair, _⟩ := hrun; cases hpair; dsimp only
  refine ⟨by cases (_ && isTaggedWrite ac) <;> cases (_ == 0#1) <;> rfl,
    fun h => by simp only [Bool.and_eq_true] at h; simp only [h.1.1, h.1.2, h.2, Bool.and_self, ↓reduceIte, some_cheri_st_beq_none, Bool.and_false],
    fun htr => by simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h0 g0 => by simp only [htr, ↓reduceIte, h0, g0, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h0 g1 => by simp only [htr, ↓reduceIte, h0, g1, pure_ok_iff] at hclb; exact hclb.1.symm,
    fun htr h1 heq => by
      simp only [htr, ↓reduceIte, h1] at hclb
      rw [pte_yr1_clb_eval pte _ s3 s4 ms clb hms hclb, heq]; simp,
    fun htr h1 hne => by
      simp only [htr, ↓reduceIte, h1] at hclb
      rw [pte_yr1_clb_eval pte _ s3 s4 ms clb hms hclb, bne_iff_ne.mpr hne]; rfl⟩

theorem updated_cheri_pte_bits_spec (pte : BitVec 64) (ac : AccessType ext_access_type) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) :
    let ext := Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext))
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      ∃ pte', (updated_cheri_pte_bits pte ac).run s = .ok (some pte') s ∧
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte' 63 54)))) = 1#1) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (updated_cheri_pte_bits pte ac).run s = .ok none s) := by
  dsimp only; constructor
  · intro htw hyrge hyd0; unfold updated_cheri_pte_bits ext_bits_of_PTE
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
               sail_assert, PreSail.sail_assert, Sail.BitVec.length, andM, toBool,
               beq_self_eq_true, ↓reduceIte, htw, hms, hyrge, hyd0, Bool.and_self]
    refine ⟨_, rfl, ?_⟩
    unfold _get_PTE_RVY_SVYRG_YD Mk_PTE_RVY_SVYRG _get_PTE_Ext_rvy Mk_PTE_Ext _update_PTE_Ext_rvy
      _update_PTE_RVY_SVYRG_YD Sail.BitVec.extractLsb Sail.BitVec.updateSubrange BitVec.updateSubrange'
    bv_decide
  · intro hnone; unfold updated_cheri_pte_bits ext_bits_of_PTE
    cases htw : isTaggedWrite ac with
    | false =>
      simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                 Sail.BitVec.length, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    | true =>
      rcases hnone with h | hyrge0 | hyd1
      · rw [htw] at h; cases h
      · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                   readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                   Sail.BitVec.length, beq_self_eq_true, hms, hyrge0,
                   show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure, andM, toBool,
                   readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
                   Sail.BitVec.length, beq_self_eq_true, hms, hyd1,
                   show (1#1 == 0#1) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem translationException_spec (s : State) (ptw : ext_ptw) :
    (∀ t1 t2, (translationException (.Write t1) (.PTW_Access ()) ptw).run s = .ok (.E_SAMO_Access_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_Access ()) ptw).run s = .ok (.E_SAMO_Access_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_Access ()) ptw).run s = .ok (.E_Load_Access_Fault ()) s) ∧
    (∀ e, ptw.cheri_page_fault = some e → ∀ t1 t2,
      (translationException (.Write t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s ∧
      (translationException (.Write t1) (.PTW_PTE_Update ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s) ∧
    (ptw.cheri_page_fault = none → ∀ t1 t2,
      (translationException (.Write t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_No_Permission ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_No_Permission ()) ptw).run s = .ok (.E_Load_Page_Fault ()) s) :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩,
   fun _ h _ _ => by unfold translationException; simp [h],
   fun h _ _ => by unfold translationException; simp [h]⟩

theorem cap_load_should_trap_spec (ptw : ext_ptw) :
    (ptw.cap_load_behaviour ≠ .CapLoadTrap → ∀ tag, cap_load_should_trap ptw tag = false) ∧
    (cap_load_should_trap ptw true = true ↔ ptw.cap_load_behaviour = .CapLoadTrap) := by
  unfold cap_load_should_trap; cases ptw.cap_load_behaviour <;>
    exact ⟨(fun h tag => by first | exact absurd rfl h | rfl),
      ⟨(fun h => by first | rfl | cases h), (fun h => by first | rfl | cases h)⟩⟩

theorem bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms) (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hSvade : Functions.plat_enable_dirty_update = false) :
    ∃ (ptw' : ext_ptw),
      (pte_permission_ok (AccessType.Write ext_access_type.Tagged) Privilege.User false false
        0x57#8 (some 0x008#10) init_ext_ptw).run s = .ok (false, ptw') s ∧
      ptw'.cheri_page_fault = none ∧
      (translationException (AccessType.Write ext_access_type.Tagged) (.PTW_No_Permission ()) ptw').run s =
        .ok (.E_SAMO_Page_Fault ()) s := by
  refine ⟨init_ext_ptw, ?_, rfl, rfl⟩
  unfold pte_permission_ok pte_rwxu_permission_ok
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             hms, hyrge1, hSvade, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
             isWriteAc, isTaggedWrite, isTaggedRead]; rfl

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

/-! ### 2. Complete `pte_permission_ok` Fault-Priority & Acceptance Theorems -/

private theorem pte_permission_ok_eval_prefix
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ptw : ext_ptw)
    (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte ext ptw).run s = .ok (ok, ptw') s') :
    ∃ rwxu : Bool,
      (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = .ok rwxu s ∧
      priv ≠ Privilege.Machine ∧
      s' = s ∧
      (ext = none →
        ptw' = { ptw with cap_load_behaviour := .CapLoadOk, cheri_page_fault := none } ∧
        ok = (rwxu && (Functions.plat_enable_dirty_update ||
                       (((_get_PTE_Flags_A pte) == 1#1) &&
                        (((_get_PTE_Flags_D pte) == 1#1) || !(isWriteAc ac)))))) := by
  have hs' : s' = s := stateEq_pte_permission_ok ac priv mxr do_sum pte ext ptw s (ok, ptw') s' hrun
  unfold pte_permission_ok at hrun
  sail_step hrun => rwxu, s1, hrwx
  have hs1 : s1 = s := by
    unfold pte_rwxu_permission_ok at hrwx
    cases ac with
    | Cache c => cases c <;> cases priv <;> first | exact (pure_ok_iff.mp hrwx).2.symm | exact absurd hrwx internal_error_not_ok
    | _ => cases priv <;> first | exact (pure_ok_iff.mp hrwx).2.symm | exact absurd hrwx internal_error_not_ok
  subst s1
  simp only [pure_bind] at hrun
  sail_step hrun => u_ok, s2, hu
  have hpriv : priv ≠ Privilege.Machine := by
    intro hm; subst hm; exact internal_error_not_ok hu
  have hs2 : s2 = s := by
    cases priv with
    | Machine => exact absurd rfl hpriv
    | User => exact (pure_ok_iff.mp hu).2.symm
    | Supervisor => cases ac <;> exact (pure_ok_iff.mp hu).2.symm
  subst s2
  refine ⟨rwxu, hrwx, hpriv, hs', ?_⟩
  · intro hnone; subst hnone
    simp only [pure_bind, pure_ok_iff] at hrun
    have hpair := hrun.1
    obtain ⟨hok, hptw⟩ := Prod.mk.inj hpair
    have hnone_beq : ((none : Option CheriPageAccess) == none) = true := rfl
    simp only [Functions.not, hnone_beq, Bool.and_true] at hok
    exact ⟨hptw.symm, hok.symm⟩

/-- **Sv32 (`ext = none`) Transparency (BOTH Svade AND Svadu)**:
    When `ext = none`, `pte_permission_ok` never sets `cheri_page_fault`, always leaves
    `cap_load_behaviour = CapLoadOk`, and accepts iff `pte_rwxu_permission_ok` and
    either `plat_enable_dirty_update = true` (Svadu) or `pte.A = 1 ∧ (pte.D = 1 ∨ ¬isWriteAc ac)` (Svade). -/
theorem pte_permission_ok_sv32_none_spec
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ptw : ext_ptw)
    (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte none ptw).run s = .ok (ok, ptw') s') :
    s' = s ∧
    ptw' = { ptw with cap_load_behaviour := .CapLoadOk, cheri_page_fault := none } ∧
    ∃ rwxu, (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = .ok rwxu s ∧
      ok = (rwxu && (Functions.plat_enable_dirty_update ||
                     (((_get_PTE_Flags_A pte) == 1#1) &&
                      (((_get_PTE_Flags_D pte) == 1#1) || !(isWriteAc ac))))) := by
  obtain ⟨rwxu, hrwx, _, hs', hnone⟩ := pte_permission_ok_eval_prefix ac priv mxr do_sum pte none ptw s ok ptw' s' hrun
  obtain ⟨hptw, hok⟩ := hnone rfl
  exact ⟨hs', hptw, rwxu, hrwx, hok⟩

/-- **VATP Step 6 Outranks Step 7 (`cheri-pte-ext.adoc:228-230`)**:
    When `pte_u_ok = false` (User accessing a `U=0` page, or Supervisor with `SUM=0`
    accessing a `U=1` page), `pte_permission_ok` NEVER sets `cheri_page_fault` (even
    when `Y=0` under `YRGE=0` or `YW=0` under `YRGE=1` on a tagged write/AMO), and
    rejects with `ok = false` and `cheri_page_fault = none` so `translationException`
    raises a standard RISC-V page fault (`E_SAMO_Page_Fault` for stores/AMOs). -/
theorem vatp_step6_u_outranks_step7_cheri_st
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hu_fail : pteUOk ac priv do_sum pte = false)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    ok = false ∧ ptw'.cheri_page_fault = none ∧
    (∀ t, ac = .Write t →
      (translationException ac (.PTW_No_Permission ()) ptw').run s = .ok (.E_SAMO_Page_Fault ()) s) ∧
    (∀ t1 t2, ac = .ReadWrite (t1, t2) →
      (translationException ac (.PTW_No_Permission ()) ptw').run s = .ok (.E_SAMO_Page_Fault ()) s) := by
  have hcf : ptw'.cheri_page_fault = none := by
    rcases bv1_eq_zero_or_one (_get_Mstatus_YRGE ms) with hyrge | hyrge
    · have hspec := pte_permission_ok_YRGE0_spec ac priv mxr do_sum pte ext ptw s ms ok ptw' s' hms hyrge hrun
      rcases bv1_eq_zero_or_one (_get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext))) with hy | hy
      · simpa [hu_fail] using (hspec.1 hy).2.1
      · exact (hspec.2 hy).2
    · have hspec := pte_permission_ok_YRGE1_spec ac priv mxr do_sum pte ext ptw s ms ok ptw' s' hms hyrge hrun
      simpa [hu_fail] using hspec.1
  have hok_false : ok = false := by
    obtain ⟨rwxu, hrwx, hpriv, _, _⟩ := pte_permission_ok_eval_prefix ac priv mxr do_sum pte (some ext) ptw s ok ptw' s' hrun
    have hrwx_false : rwxu = false := by
      unfold pte_rwxu_permission_ok at hrwx
      unfold pteUOk at hu_fail
      cases priv with
      | Machine => exact absurd rfl hpriv
      | User =>
        cases ac with
        | Cache c =>
          cases c <;> first
            | exact absurd hrwx internal_error_not_ok
            | (have := (pure_ok_iff.mp hrwx).1; simp only [hu_fail, Bool.false_and] at this; exact this.symm)
        | _ =>
          have := (pure_ok_iff.mp hrwx).1; simp only [hu_fail, Bool.false_and] at this; exact this.symm
      | Supervisor =>
        cases ac with
        | Cache c =>
          cases c <;> first
            | exact absurd hrwx internal_error_not_ok
            | (have := (pure_ok_iff.mp hrwx).1; simp only [hu_fail, Bool.false_and] at this; exact this.symm)
        | _ =>
          have := (pure_ok_iff.mp hrwx).1; simp only [hu_fail, Bool.false_and] at this; exact this.symm
    unfold pte_permission_ok at hrun
    rw [esm_bind_ok hrwx] at hrun
    simp only [pure_bind] at hrun
    sail_step hrun => _, s2, _
    sail_step hrun => pair, s3, _
    obtain ⟨hpair, _⟩ := pure_ok_iff.mp hrun
    have h1 := (Prod.mk.inj hpair).1
    simp only [hrwx_false, Bool.false_and] at h1
    exact h1.symm
  refine ⟨hok_false, hcf, ?_, ?_⟩
  · intro t hac; subst hac; unfold translationException; simp [hcf]
  · intro t1 t2 hac; subst hac; unfold translationException; simp [hcf]

/-- **VATP Step 7 (`CheriPage_St`) Outranks Step 9 (`pte.W = 0`) (`cheri-pte-ext.adoc:228-258`)**:
    When `pte_u_ok = true`, `isTaggedWrite ac = true`, and capability stores are
    disallowed by the PTE (`YRGE=0 ∧ Y=0` or `YRGE=1 ∧ YW=0`), `pte_permission_ok`
    ALWAYS sets `cheri_page_fault = some CheriPage_St` and `ok = false` — EVEN WHEN
    `pte.W = 0` (copy-on-write page) or `pte.A = 0` or `pte.D = 0` — so
    `translationException` raises `E_Extension (EXC_CHERI (CapCheckType_Pte CheriPage_St))`.
    This is explicitly spec-intended (`cheri-pte-ext.adoc:254-258`) so an OS can handle
    copy-on-write alongside capability store permission checks in a single trap. -/
theorem vatp_step7_cheri_st_outranks_step9_pte_w
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hu_ok : pteUOk ac priv do_sum pte = true)
    (htw : isTaggedWrite ac = true)
    (hno_st : (_get_Mstatus_YRGE ms = 0#1 ∧ _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) = 0#1) ∨
              (_get_Mstatus_YRGE ms = 1#1 ∧ _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1))
    (hrun : (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s') :
    ok = false ∧ ptw'.cheri_page_fault = some .CheriPage_St ∧
    (translationException ac (.PTW_No_Permission ()) ptw').run s =
      .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) s := by
  have ⟨hok, hcf⟩ : ok = false ∧ ptw'.cheri_page_fault = some .CheriPage_St := by
    rcases hno_st with ⟨hy0, hcap0⟩ | ⟨hy1, hyw0⟩
    · have hspec := (pte_permission_ok_YRGE0_spec ac priv mxr do_sum pte ext ptw s ms ok ptw' s' hms hy0 hrun).1 hcap0
      exact ⟨hspec.2.2 (by simp [hu_ok, htw]), by simpa [hu_ok, htw] using hspec.2.1⟩
    · have hspec := pte_permission_ok_YRGE1_spec ac priv mxr do_sum pte ext ptw s ms ok ptw' s' hms hy1 hrun
      exact ⟨hspec.2.1 (by simp [hu_ok, htw, hyw0]), by simpa [hu_ok, htw, hyw0] using hspec.1⟩
  refine ⟨hok, hcf, ?_⟩
  cases ac with
  | Write t => unfold translationException; simp [hcf]
  | ReadWrite p => rcases p with ⟨t1, t2⟩; unfold translationException; simp [hcf]
  | Read _ => simp [isTaggedWrite] at htw
  | InstructionFetch _ => simp [isTaggedWrite] at htw
  | Cache _ => simp [isTaggedWrite] at htw

/-- **Complete Acceptance Condition of `pte_permission_ok` (BOTH Svade AND Svadu)**:
    `pte_permission_ok` returns `ok = true` iff `pte_rwxu_permission_ok = true`,
    either `plat_enable_dirty_update = true` (Svadu) or `pte.A = 1 ∧ (pte.D = 1 ∨ ¬isWriteAc ac)` (Svade),
    and `ptw'.cheri_page_fault = none`. -/
theorem pte_permission_ok_complete_ok_iff
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ptw : ext_ptw)
    (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State)
    (hrun : (pte_permission_ok ac priv mxr do_sum pte ext ptw).run s = .ok (ok, ptw') s') :
    ∃ rwxu, (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = .ok rwxu s ∧
      (ok = true ↔
        rwxu = true ∧
        (Functions.plat_enable_dirty_update = true ∨
          (_get_PTE_Flags_A pte = 1#1 ∧ (_get_PTE_Flags_D pte = 1#1 ∨ isWriteAc ac = false))) ∧
        ptw'.cheri_page_fault = none) := by
  obtain ⟨rwxu, hrwx, _, _, _⟩ := pte_permission_ok_eval_prefix ac priv mxr do_sum pte ext ptw s ok ptw' s' hrun
  refine ⟨rwxu, hrwx, ?_⟩
  unfold pte_permission_ok at hrun
  rw [esm_bind_ok hrwx] at hrun
  simp only [pure_bind, Functions.not] at hrun
  sail_step hrun => _, s2, _
  sail_step hrun => pair, s3, _
  obtain ⟨hpair, _⟩ := pure_ok_iff.mp hrun
  obtain ⟨hok_eq, hptw_eq⟩ := Prod.mk.inj hpair
  have hcf_eq : ptw'.cheri_page_fault = pair.2 := by rw [← hptw_eq]
  have hopt_none : ∀ o : Option CheriPageAccess, (o == none) = true ↔ o = none := fun o => by
    cases o <;> simp
  rw [← hok_eq, hcf_eq]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', hopt_none]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-! ### 3. `updated_cheri_pte_bits` Bit Preservation & Complete `update_pte` Svade + Svadu Specs -/

/-- Pure bit-vector theorem: setting `PTE_RVY_SVYRG.YD = 1` inside a 64-bit PTE
    sets **ONLY** bit 58 (`pte ||| (1#64 <<< 58)`), preserving every other bit
    (PPN, R/W/X/U/G/A/D, PBMT, N, YW, YR, YRG, and all reserved bits). -/
private theorem update_pte_yd_eq_or_bit58 (pte : BitVec 64) :
    Sail.BitVec.updateSubrange pte 63 54
      (_update_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))
        (_update_PTE_RVY_SVYRG_YD
          (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))) 1#1)) =
      pte ||| (1#64 <<< 58) := by
  unfold _update_PTE_Ext_rvy _update_PTE_RVY_SVYRG_YD _get_PTE_Ext_rvy Mk_PTE_Ext Mk_PTE_RVY_SVYRG
         Sail.BitVec.updateSubrange Sail.BitVec.extractLsb BitVec.updateSubrange'
  bv_decide

/-- Pure bit-vector theorem: setting `PTE_Flags.A = 1` and `PTE_Flags.D = 1` inside a
    64-bit PTE sets **ONLY** bits 6 (`A`) and 7 (`D`), preserving every other bit. -/
private theorem update_pte_ad_write_eq_or_bits67 (pte : BitVec 64) :
    Sail.BitVec.updateSubrange pte 7 0
      (_update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) 1#1)
        (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) ||| bool_to_bits true)) =
      pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) := by
  rw [show bool_to_bits true = 1#1 from rfl]
  unfold _update_PTE_Flags_D _update_PTE_Flags_A _get_PTE_Flags_D Mk_PTE_Flags
         Sail.BitVec.updateSubrange Sail.BitVec.extractLsb BitVec.updateSubrange'
  bv_decide

/-- **`updated_cheri_pte_bits` Exact Bit-Preservation Specification**:
    Whenever `updated_cheri_pte_bits` updates a 64-bit PTE (`isTaggedWrite ac`,
    `mstatus.YRGE = 1`, `pte.YD = 0`), the resulting PTE equals `pte ||| (1#64 <<< 58)`,
    so bit 58 (`YD`) becomes `1` and all other 63 bits are completely unchanged. -/
theorem updated_cheri_pte_bits_preserves_other_bits (pte : BitVec 64)
    (ac : AccessType ext_access_type) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (htw : isTaggedWrite ac = true)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hyd0 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))) = 0#1) :
    (updated_cheri_pte_bits pte ac).run s = .ok (some (pte ||| (1#64 <<< 58))) s := by
  unfold updated_cheri_pte_bits ext_bits_of_PTE
  simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
             readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
             sail_assert, PreSail.sail_assert, Sail.BitVec.length, andM, toBool,
             beq_self_eq_true, ↓reduceIte, htw, hms, hyrge1, hyd0, Bool.and_self]
  rw [update_pte_yd_eq_or_bit58]

private theorem updated_pte_bits_preserves_ext (pte : BitVec 64) (ac : AccessType ext_access_type)
    (s s' : State) (pte' : BitVec 64)
    (hrun : (updated_pte_bits pte ac).run s = .ok (some pte') s') :
    s' = s ∧ Sail.BitVec.extractLsb pte' 63 54 = Sail.BitVec.extractLsb pte 63 54 := by
  unfold updated_pte_bits at hrun
  sail_step hrun => is_w, s1, hisw
  have hs1 : s1 = s := by
    cases ac with
    | Cache c => cases c <;> first | exact (pure_ok_iff.mp hisw).2.symm | exact absurd hisw internal_error_not_ok
    | _ => exact (pure_ok_iff.mp hisw).2.symm
  subst s1
  cases hne : (Sail.BitVec.updateSubrange pte 7 0
      (_update_PTE_Flags_D (_update_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) 1#1)
        (_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0)) ||| bool_to_bits is_w)) != pte)
  · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hrun; cases hrun.1
  · simp only [hne, ↓reduceIte, pure_ok_iff] at hrun
    obtain ⟨hopt, hs'⟩ := hrun; cases hopt
    refine ⟨hs'.symm, ?_⟩
    cases is_w <;> (
      unfold _update_PTE_Flags_D _update_PTE_Flags_A _get_PTE_Flags_D Mk_PTE_Flags bool_to_bits
             Sail.BitVec.updateSubrange Sail.BitVec.extractLsb BitVec.updateSubrange'
      bv_decide)

private theorem updated_pte_bits_64_tagged_write (pte : BitVec 64)
    (ac : AccessType ext_access_type) (s : State) (htw : isTaggedWrite ac = true) :
    let pte_ad := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)
    (pte_ad ≠ pte → (updated_pte_bits pte ac).run s = .ok (some pte_ad) s) ∧
    (pte_ad = pte → (updated_pte_bits pte ac).run s = .ok none s) := by
  cases ac with
  | Write _ | ReadWrite _ =>
    constructor <;> intro h <;> (
      unfold updated_pte_bits
      simp only [pure_bind, update_pte_ad_write_eq_or_bits67])
    · have hne : ((pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) != pte) = true := bne_iff_ne.mpr h
      simp only [hne, ↓reduceIte]; rfl
    · have heq : ((pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)) != pte) = false := by
        rw [h]; exact bne_self_eq_false pte
      simp only [heq, Bool.false_eq_true, ↓reduceIte]; rfl
  | _ => simp [isTaggedWrite] at htw

private theorem update_pte_run_of_steps (pteAddr : physaddr) (pte : BitVec 64)
    (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State)
    (opt1 opt2 : Option (BitVec 64))
    (h1 : (updated_pte_bits pte ac).run s = .ok opt1 s)
    (h2 : (updated_cheri_pte_bits (opt1.getD pte) ac).run s = .ok opt2 s) :
    (update_pte 8 pteAddr pte ac ptw).run s =
      let pte_opt := match opt2 with | some p => some p | none => opt1
      let fc := if opt2.isSome then some CheriPageAccess.CheriPage_St else none
      match pte_opt with
      | none => .ok (.Ok none, ptw) s
      | some p =>
        if Functions.not Functions.plat_enable_dirty_update then
          .ok (.Err (.PTW_PTE_Update ()), { ptw with cheri_page_fault := fc }) s
        else
          (SailME.run (do
            match (← (write_pte pteAddr 8 p : SailME _ _)) with
            | .Ok _ => pure ((Result.Ok (some p), ptw))
            | .Err _ => pure ((Result.Err (PTW_Error.PTW_Access ()), { ptw with cheri_page_fault := fc })))).run s := by
  unfold update_pte
  simp only [bind_assoc]
  rw [sailME_lift_bind_run (updated_pte_bits pte ac) _ h1]
  cases opt1 <;> cases opt2 <;> simp only [Option.getD_none, Option.getD_some, Option.isSome_none,
      Option.isSome_some, ↓reduceIte, Bool.false_eq_true, bind_assoc] at h2 ⊢ <;>
    rw [sailME_lift_bind_run (updated_cheri_pte_bits _ ac) _ h2]
  · exact sailME_throw_bind_run _ _ s
  · simp only [pure_bind]; split
    · exact sailME_pure_run _ s
    · rfl
  · simp only [pure_bind]; split
    · exact sailME_pure_run _ s
    · rfl
  · simp only [pure_bind]; split
    · exact sailME_pure_run _ s
    · rfl

/-- **Complete Svade Specification of `update_pte` on 64-bit PTEs**:
    When `plat_enable_dirty_update = false` (Svade):
    1. If `updated_cheri_pte_bits` needs a `YD` update (`isTaggedWrite ac`, `YRGE = 1`, `YD = 0`),
       `update_pte` ALWAYS returns `Err (PTW_PTE_Update ())` with `cheri_page_fault = some CheriPage_St`,
       regardless of whether `A/D` also needed an update!
    2. If `updated_cheri_pte_bits` returns `none` and `updated_pte_bits` returns `some _`,
       `update_pte` returns `Err (PTW_PTE_Update ())` with `cheri_page_fault = none`.
    3. If neither needs an update, `update_pte` returns `Ok none` with `ext_ptw` unchanged. -/
theorem update_pte_svade_spec (pteAddr : physaddr) (pte : BitVec 64)
    (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hvalid_ac : ac ≠ .Cache .CleanFlush ∧ ac ≠ .Cache .Inval)
    (hSvade : Functions.plat_enable_dirty_update = false) :
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      (update_pte 8 pteAddr pte ac ptw).run s =
        .ok (.Err (.PTW_PTE_Update ()), { ptw with cheri_page_fault := some .CheriPage_St }) s) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (∀ pte', (updated_pte_bits pte ac).run s = .ok (some pte') s →
        (update_pte 8 pteAddr pte ac ptw).run s =
          .ok (.Err (.PTW_PTE_Update ()), { ptw with cheri_page_fault := none }) s) ∧
      ((updated_pte_bits pte ac).run s = .ok none s →
        (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok none, ptw) s)) := by
  dsimp only
  have hup_total : ∃ opt, (updated_pte_bits pte ac).run s = .ok opt s := by
    unfold updated_pte_bits
    cases ac with
    | Cache c =>
      cases c with
      | Zero => simp only [pure_bind]; split <;> exact ⟨_, rfl⟩
      | CleanFlush => exact absurd rfl hvalid_ac.1
      | Inval => exact absurd rfl hvalid_ac.2
    | _ => simp only [pure_bind]; split <;> exact ⟨_, rfl⟩
  constructor
  · intro htw hyrge1 hyd0
    obtain ⟨opt, hopt⟩ := hup_total
    have hyd' : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb (opt.getD pte) 63 54)))) = 0#1 := by
      cases opt with
      | none => exact hyd0
      | some pte1 =>
        dsimp only [Option.getD_some]
        rw [(updated_pte_bits_preserves_ext pte ac s s pte1 hopt).2]; exact hyd0
    have hch := updated_cheri_pte_bits_preserves_other_bits (opt.getD pte) ac s ms hms htw hyrge1 hyd'
    have h := update_pte_run_of_steps pteAddr pte ac ptw s opt (some (opt.getD pte ||| 1#64 <<< 58)) hopt hch
    dsimp only at h
    simp only [Option.isSome_some, ↓reduceIte, hSvade, Functions.not, Bool.not_false] at h
    exact h
  · intro hno_yd
    constructor
    · intro pte1 hopt
      have hch := (updated_cheri_pte_bits_spec pte1 ac s ms hms).2
        (by rw [(updated_pte_bits_preserves_ext pte ac s s pte1 hopt).2]; exact hno_yd)
      have h := update_pte_run_of_steps pteAddr pte ac ptw s (some pte1) none hopt hch
      dsimp only at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSvade, Functions.not, Bool.not_false] at h
      exact h
    · intro hopt
      have hch := (updated_cheri_pte_bits_spec pte ac s ms hms).2 hno_yd
      have h := update_pte_run_of_steps pteAddr pte ac ptw s none none hopt hch
      dsimp only at h; exact h

/-- **Complete Svadu Specification of `update_pte` on 64-bit PTEs**:
    When `plat_enable_dirty_update = true` (Svadu):
    1. If a `YD` update is needed (`isTaggedWrite ac`, `YRGE = 1`, `YD = 0`), `update_pte`
       computes `pte_new = pte ||| (1 <<< 6) ||| (1 <<< 7) ||| (1 <<< 58)` (updating `A`,
       `D`, and `YD` atomically while preserving all other 61 bits) and calls
       `write_pte pteAddr 8 pte_new`:
       - returning `Ok (some pte_new)` with `ptw` unchanged on `write_pte` success (`Ok _`),
       - returning `Err (PTW_Access ())` with `cheri_page_fault = some CheriPage_St` on `write_pte` error (`Err _`).
    2. If no `YD` update is needed and `updated_pte_bits` returns `some pte1`, `update_pte`
       calls `write_pte pteAddr 8 pte1` (returning `Ok (some pte1)` or `Err (PTW_Access ())`
       with `cheri_page_fault = none`).
    3. If neither needs an update, `update_pte` performs NO memory write and returns `Ok none`. -/
theorem update_pte_svadu_spec (pteAddr : physaddr) (pte : BitVec 64)
    (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hSvadu : Functions.plat_enable_dirty_update = true) :
    let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
    let pte_new := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
    (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
      (∀ b s', (write_pte pteAddr 8 pte_new).run s = .ok (.Ok b) s' →
        (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte_new), ptw) s') ∧
      (∀ e s', (write_pte pteAddr 8 pte_new).run s = .ok (.Err e) s' →
        (update_pte 8 pteAddr pte ac ptw).run s =
          .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := some .CheriPage_St }) s')) ∧
    ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
      (∀ pte1, (updated_pte_bits pte ac).run s = .ok (some pte1) s →
        (∀ b s', (write_pte pteAddr 8 pte1).run s = .ok (.Ok b) s' →
          (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte1), ptw) s') ∧
        (∀ e s', (write_pte pteAddr 8 pte1).run s = .ok (.Err e) s' →
          (update_pte 8 pteAddr pte ac ptw).run s =
            .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := none }) s')) ∧
      ((updated_pte_bits pte ac).run s = .ok none s →
        (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok none, ptw) s)) := by
  dsimp only
  let pte_ad := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7)
  let pte_new := pte_ad ||| (1#64 <<< 58)
  have hwr_step : ∀ (p : BitVec 64) (fc : Option CheriPageAccess),
      (∀ b s', (write_pte pteAddr 8 p).run s = .ok (.Ok b) s' →
        (SailME.run (do
          match (← (write_pte pteAddr 8 p : SailME _ _)) with
          | .Ok _ => pure ((Result.Ok (some p), ptw))
          | .Err _ => pure ((Result.Err (PTW_Error.PTW_Access ()), { ptw with cheri_page_fault := fc })))).run s =
          .ok (.Ok (some p), ptw) s') ∧
      (∀ e s', (write_pte pteAddr 8 p).run s = .ok (.Err e) s' →
        (SailME.run (do
          match (← (write_pte pteAddr 8 p : SailME _ _)) with
          | .Ok _ => pure ((Result.Ok (some p), ptw))
          | .Err _ => pure ((Result.Err (PTW_Error.PTW_Access ()), { ptw with cheri_page_fault := fc })))).run s =
          .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := fc }) s') := fun p fc =>
    ⟨fun _ s' hwr => by rw [sailME_lift_bind_run (write_pte pteAddr 8 p) _ hwr]; exact sailME_pure_run _ s',
     fun _ s' hwr => by rw [sailME_lift_bind_run (write_pte pteAddr 8 p) _ hwr]; exact sailME_pure_run _ s'⟩
  constructor
  · intro htw hyrge1 hyd0
    have hstep_yd :
        (update_pte 8 pteAddr pte ac ptw).run s =
          (SailME.run (do
            match (← (write_pte pteAddr 8 pte_new : SailME _ _)) with
            | .Ok _ => pure ((Result.Ok (some pte_new), ptw))
            | .Err _ => pure ((Result.Err (PTW_Error.PTW_Access ()), { ptw with cheri_page_fault := some .CheriPage_St })))).run s := by
      by_cases had : pte_ad = pte
      · have hopt := (updated_pte_bits_64_tagged_write pte ac s htw).2 had
        have hch := updated_cheri_pte_bits_preserves_other_bits pte ac s ms hms htw hyrge1 hyd0
        have hpeq : pte ||| 1#64 <<< 58 = pte_new := by dsimp only [pte_new]; rw [had]
        have h := update_pte_run_of_steps pteAddr pte ac ptw s none (some (pte ||| 1#64 <<< 58)) hopt hch
        dsimp only at h
        rw [hpeq] at h
        simp only [Option.isSome_some, ↓reduceIte, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true] at h
        exact h
      · have hopt := (updated_pte_bits_64_tagged_write pte ac s htw).1 had
        have hyd1 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte_ad 63 54)))) = 0#1 := by
          rw [(updated_pte_bits_preserves_ext pte ac s s pte_ad hopt).2]; exact hyd0
        have hch := updated_cheri_pte_bits_preserves_other_bits pte_ad ac s ms hms htw hyrge1 hyd1
        have h := update_pte_run_of_steps pteAddr pte ac ptw s (some pte_ad) (some pte_new) hopt hch
        dsimp only at h
        simp only [Option.isSome_some, ↓reduceIte, hSvadu, Functions.not, Bool.not_true, Bool.false_eq_true] at h
        exact h
    rw [hstep_yd]; exact hwr_step pte_new (some .CheriPage_St)
  · intro hno_yd
    constructor
    · intro pte1 hopt
      have hch := (updated_cheri_pte_bits_spec pte1 ac s ms hms).2
        (by rw [(updated_pte_bits_preserves_ext pte ac s s pte1 hopt).2]; exact hno_yd)
      have h := update_pte_run_of_steps pteAddr pte ac ptw s (some pte1) none hopt hch
      dsimp only at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSvadu, Functions.not, Bool.not_true] at h
      rw [h]; exact hwr_step pte1 none
    · intro hopt
      have hch := (updated_cheri_pte_bits_spec pte ac s ms hms).2 hno_yd
      have h := update_pte_run_of_steps pteAddr pte ac ptw s none none hopt hch
      dsimp only at h; exact h

/-! ### 4. End-to-End `translate_TLB_hit` Svade & Svadu `YD` vs `A/D` Theorems (Sv39 / Sv48 / Sv57) -/

private theorem get_pte_pbmt_ok_of_valid (ext : BitVec 10) (s : State)
    (hpbmt : _get_PTE_Ext_PBMT ext ≠ 0b11#2) :
    ∃ pbmt, (get_pte_pbmt (some ext)).run s = .ok pbmt s := by
  unfold get_pte_pbmt pbmt_enc_backwards
  have hne : (_get_PTE_Ext_PBMT ext != 3#2) = true := bne_iff_ne.mpr hpbmt
  simp only [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
             hne, ↓reduceIte, Pure.pure, EStateM.pure]
  have h2 : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
  rcases h2 (_get_PTE_Ext_PBMT ext) with h | h | h | h
  · rw [h]; exact ⟨PBMT.PMA, rfl⟩
  · rw [h]; exact ⟨PBMT.NC, rfl⟩
  · rw [h]; exact ⟨PBMT.IO, rfl⟩
  · exact absurd h hpbmt

/-- Shared helper for evaluating `pte_permission_ok` when `YRGE = 1` and `YW = 1`
    (mode-parametric: works for both Svade and Svadu without unfolding `plat_enable_dirty_update`). -/
private theorem pte_permission_ok_YRGE1_YW1_eval
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
    (s : State) (ms : BitVec 64) (rwxu : Bool)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (hpriv : priv ≠ Privilege.Machine)
    (hrwxu : (pte_rwxu_permission_ok ac priv mxr do_sum pte).run s = .ok rwxu s)
    (hYW1 : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 1#1) :
    ∃ clb : CapLoadBehaviour,
      let non_cheri := rwxu && (Functions.plat_enable_dirty_update ||
                                (((_get_PTE_Flags_A pte) == 1#1) &&
                                 (((_get_PTE_Flags_D pte) == 1#1) || !(isWriteAc ac))))
      (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s =
        .ok (non_cheri, { ptw with cap_load_behaviour := clb, cheri_page_fault := none }) s := by
  have h10 : (1#1 == 0#1) = false := by decide
  have hnone_beq : ((none : Option CheriPageAccess) == none) = true := rfl
  have hmreg := readReg_eval hms
  unfold pte_permission_ok
  rw [esm_bind_ok hrwxu]
  simp only [pure_bind, Functions.not]
  cases ac <;> cases priv
  all_goals (try exact absurd rfl hpriv)
  all_goals (
    simp only [pure_bind, bind_assoc]
    rw [esm_bind_ok hmreg]
    simp only [hyrge1, h10, Bool.false_eq_true, ↓reduceIte, bind_assoc, hYW1, ite_self]
    cases isTaggedRead _
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hnone_beq, Bool.and_true]; exact ⟨_, rfl⟩
    · simp only [↓reduceIte]
      rcases bv1_eq_zero_or_one (_get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext))) with hyr | hyr
      · rcases bv1_eq_zero_or_one (_get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext))) with hyg | hyg <;>
          (simp only [hyr, hyg, pure_bind, hnone_beq, Bool.and_true]; exact ⟨_, rfl⟩)
      · simp only [hyr]
        split
        · rename_i h; cases h
        · rename_i h; cases h
        · cases (_get_PTE_Flags_U pte == 1#1) <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc];
             rw [esm_bind_ok hmreg];
             split <;> (simp only [pure_bind, hnone_beq, Bool.and_true]; exact ⟨_, rfl⟩)))

private theorem translate_TLB_hit_64_step
    (sv_width : Nat) (hsv : sv_width ≠ 32)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (ptw ptw1 : ext_ptw) (idx : Nat) (ent : TLB_Entry) (s : State) (pbmt : PBMT) (ok : Bool)
    (hpbmt : (get_pte_pbmt (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54))).run s = .ok pbmt s)
    (hperm : (pte_permission_ok ac priv mxr do_sum
      (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))
      (some (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54))) ptw).run s = .ok (ok, ptw1) s) :
    (ok = false →
      (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
        .ok (.Err (.PTW_No_Permission (), ptw1)) s) ∧
    (ok = true → ∀ e ptw2 s1,
      (update_pte 8 ent.pteAddr ent.pte ac ptw1).run s = .ok (.Err e, ptw2) s1 →
      (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
        .ok (.Err (e, ptw2)) s1) ∧
    (ok = true → ∀ pte' ptw2 s1 s2,
      (update_pte 8 ent.pteAddr ent.pte ac ptw1).run s = .ok (.Ok (some pte'), ptw2) s1 →
      (write_TLB idx (tlb_set_pte ent pte')).run s1 = .ok () s2 →
      (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
        .ok (.Ok (tlb_get_ppn sv_width ent vpn, pbmt, ptw2)) s2) := by
  unfold translate_TLB_hit
  have hsv_beq : (sv_width == 32) = false := beq_false_of_ne hsv
  generalize hw : (if (sv_width == 32) = true then 4 else 8) = w
  have hw8 : w = 8 := by rw [← hw, hsv_beq]; rfl
  subst hw8
  have hpte_eq : tlb_get_pte 8 ent = ent.pte := by
    unfold tlb_get_pte Sail.BitVec.extractLsb; change BitVec.extractLsb 63 0 ent.pte = ent.pte; bv_decide
  have hext : ext_bits_of_PTE ent.pte = some (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) := rfl
  simp only [hpte_eq, hext]
  rw [esm_bind_ok hpbmt, esm_bind_ok hperm]
  refine ⟨?_, ?_, ?_⟩
  · intro hok; simp only [hok, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro hok e ptw2 s1 hup; simp only [hok, ↓reduceIte]; rw [esm_bind_ok hup]; rfl
  · intro hok pte' ptw2 s1 s2 hup hwtlb
    simp only [hok, ↓reduceIte]; rw [esm_bind_ok hup, esm_bind_ok hwtlb]; rfl

/-- **End-to-End `translate_TLB_hit` Positive Svade Theorem (Sv39 / Sv48 / Sv57)**:
    Under Svade (`plat_enable_dirty_update = false`), when `pte.A = 1 ∧ pte.D = 1`,
    `mstatus.YRGE = 1`, `pte.YW = 1`, `pte.YD = 0`, and standard RWXU permissions hold
    on a tagged store/AMO (`Write Tagged` or `ReadWrite (_, Tagged)`), `translate_TLB_hit`
    reaches `update_pte` and returns `Err (PTW_PTE_Update (), ptw')` with
    `ptw'.cheri_page_fault = some CheriPage_St`, which `translationException` maps to
    `E_Extension (EXC_CHERI (CapCheckType_Pte CheriPage_St))`. -/
theorem translate_TLB_hit_svade_yd0_ad1_raises_cheri_st
    (sv_width : Nat) (hsv : sv_width ≠ 32)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (ptw : ext_ptw) (idx : Nat) (ent : TLB_Entry)
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (htw : isTaggedWrite ac = true)
    (hpbmt : _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ≠ 0b11#2)
    (hrwxu : (pte_rwxu_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))).run s = .ok true s)
    (hA1 : _get_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) = 1#1)
    (hD1 : _get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) = 1#1)
    (hYW1 : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 1#1)
    (hYD0 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 0#1)
    (hSvade : Functions.plat_enable_dirty_update = false) :
    ∃ ptw',
      (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
        .ok (.Err (.PTW_PTE_Update (), ptw')) s ∧
      ptw'.cheri_page_fault = some .CheriPage_St ∧
      (translationException ac (.PTW_PTE_Update ()) ptw').run s =
        .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) s := by
  have hvalid_ac : ac ≠ .Cache .CleanFlush ∧ ac ≠ .Cache .Inval :=
    ⟨fun h => by subst h; simp [isTaggedWrite] at htw, fun h => by subst h; simp [isTaggedWrite] at htw⟩
  have hpriv_ne : priv ≠ Privilege.Machine := by
    intro hm; subst hm; unfold pte_rwxu_permission_ok at hrwxu
    cases ac with | Cache _ => simp [isTaggedWrite] at htw | _ => exact internal_error_not_ok hrwxu
  obtain ⟨pbmt, hpbmt_run⟩ := get_pte_pbmt_ok_of_valid (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) s hpbmt
  obtain ⟨clb, hperm⟩ := pte_permission_ok_YRGE1_YW1_eval ac priv mxr do_sum
    (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))
    (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ptw s ms true hms hyrge1 hpriv_ne hrwxu hYW1
  simp only [hSvade, Bool.false_or, hA1, hD1, beq_self_eq_true, Bool.true_or, Bool.and_self] at hperm
  let ptw1 : ext_ptw := { ptw with cap_load_behaviour := clb, cheri_page_fault := none }
  have hup := (update_pte_svade_spec ent.pteAddr ent.pte ac ptw1 s ms hms hvalid_ac hSvade).1 htw hyrge1 hYD0
  refine ⟨{ ptw1 with cheri_page_fault := some .CheriPage_St }, ?_, rfl, ?_⟩
  · exact (translate_TLB_hit_64_step sv_width hsv asid vpn ac priv mxr do_sum ptw ptw1 idx ent s pbmt true hpbmt_run hperm).2.1 rfl _ _ _ hup
  · cases ac with | Write _ | ReadWrite _ => rfl | _ => simp [isTaggedWrite] at htw

/-- **End-to-End `translate_TLB_hit` Svade `YD` vs `A/D` Discrepancy Witness (Sv39 / Sv48 / Sv57)**:
    Under Svade (`plat_enable_dirty_update = false`), for ANY `sv_width ≠ 32`
    (Sv39/Sv48/Sv57), ANY TLB entry whose 64-bit PTE has valid PBMT, `mstatus.YRGE = 1`,
    `pte.YW = 1`, `pte.YD = 0`, and EITHER `pte.A = 0` OR `pte.D = 0`, executing
    `translate_TLB_hit` on a tagged store/AMO short-circuits in `pte_permission_ok`
    with `PTW_No_Permission ()` and `cheri_page_fault = none`, NEVER reaching
    `update_pte` — so `translationException` raises a standard `E_SAMO_Page_Fault`
    instead of `E_Extension (EXC_CHERI (CapCheckType_Pte CheriPage_St))`, directly
    contradicting `cheri-pte-ext.adoc:237` (VATP Step 10 under Svade). -/
theorem translate_TLB_hit_svade_yd0_a0_or_d0_discrepancy
    (sv_width : Nat) (hsv : sv_width ≠ 32)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (ptw : ext_ptw) (idx : Nat) (ent : TLB_Entry)
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (htw : isTaggedWrite ac = true)
    (hpriv : priv ≠ Privilege.Machine)
    (hpbmt : _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ≠ 0b11#2)
    (hYW1 : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 1#1)
    (_hYD0 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 0#1)
    (hAD0 : _get_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) = 0#1 ∨
            _get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) = 0#1)
    (hSvade : Functions.plat_enable_dirty_update = false) :
    ∃ ptw',
      (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
        .ok (.Err (.PTW_No_Permission (), ptw')) s ∧
      ptw'.cheri_page_fault = none ∧
      (translationException ac (.PTW_No_Permission ()) ptw').run s =
        .ok (.E_SAMO_Page_Fault ()) s := by
  have hwa : isWriteAc ac = true := by
    cases ac with | Write _ | ReadWrite _ => rfl | _ => simp [isTaggedWrite] at htw
  obtain ⟨pbmt, hpbmt_run⟩ := get_pte_pbmt_ok_of_valid (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) s hpbmt
  have ⟨rwxu, hrwxu⟩ : ∃ b, (pte_rwxu_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))).run s = .ok b s := by
    unfold pte_rwxu_permission_ok
    cases priv with
    | Machine => exact absurd rfl hpriv
    | User | Supervisor => cases ac with | Cache _ => simp [isTaggedWrite] at htw | _ => exact ⟨_, rfl⟩
  obtain ⟨clb, hperm⟩ := pte_permission_ok_YRGE1_YW1_eval ac priv mxr do_sum
    (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))
    (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ptw s ms rwxu hms hyrge1 hpriv hrwxu hYW1
  have hfalse : (rwxu && (Functions.plat_enable_dirty_update ||
      (((_get_PTE_Flags_A (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) == 1#1) &&
      ((_get_PTE_Flags_D (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0)) == 1#1) || !(isWriteAc ac)))))) = false := by
    rcases hAD0 with hA0 | hD0
    · simp [hSvade, hA0]
    · simp [hSvade, hD0, hwa]
  simp only [hfalse] at hperm
  let ptw1 : ext_ptw := { ptw with cap_load_behaviour := clb, cheri_page_fault := none }
  refine ⟨ptw1, ?_, rfl, ?_⟩
  · exact (translate_TLB_hit_64_step sv_width hsv asid vpn ac priv mxr do_sum ptw ptw1 idx ent s pbmt false hpbmt_run hperm).1 rfl
  · cases ac with | Write _ | ReadWrite _ => rfl | _ => simp [isTaggedWrite] at htw

/-- **End-to-End `translate_TLB_hit` Svadu Hardware-Update Theorem (Sv39 / Sv48 / Sv57)**:
    Under Svadu (`plat_enable_dirty_update = true`), for ANY 64-bit TLB entry with
    valid PBMT, `mstatus.YRGE = 1`, `pte.YW = 1`, `pte.YD = 0`, and `pte_rwxu_permission_ok = true`
    on a tagged store/AMO — **REGARDLESS of whether `pte.A` or `pte.D` are `0` or `1`** —
    `translate_TLB_hit` computes `pte_new = ent.pte ||| (1 <<< 6) ||| (1 <<< 7) ||| (1 <<< 58)`
    (setting `A`, `D`, and `YD` atomically while preserving all other 61 bits), calls
    `write_pte ent.pteAddr 8 pte_new`, and:
    1. On `write_pte` success (`Ok b` at state `s1`) and `write_TLB idx (tlb_set_pte ent pte_new)`
       succeeding at `s2`, returns `Ok (tlb_get_ppn sv_width ent vpn, pbmt, ptw1)` with
       `ptw1.cheri_page_fault = none`.
    2. On `write_pte` failure (`Err e` at state `s1`), returns
       `Err (PTW_Access (), { ptw1 with cheri_page_fault := some CheriPage_St })`, which
       `translationException` maps to `E_SAMO_Access_Fault ()`. -/
theorem translate_TLB_hit_svadu_yd0_updates_pte_and_tlb
    (sv_width : Nat) (hsv : sv_width ≠ 32)
    (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (ptw : ext_ptw) (idx : Nat) (ent : TLB_Entry)
    (s : State) (ms : BitVec 64)
    (hms : s.regs.get? Register.mstatus = some ms)
    (hyrge1 : _get_Mstatus_YRGE ms = 1#1)
    (htw : isTaggedWrite ac = true)
    (hpbmt : _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ≠ 0b11#2)
    (hrwxu : (pte_rwxu_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))).run s = .ok true s)
    (hYW1 : _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 1#1)
    (hYD0 : _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 0#1)
    (hSvadu : Functions.plat_enable_dirty_update = true) :
    let pte_new := ent.pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
    ∃ pbmt ptw1,
      ptw1.cheri_page_fault = none ∧
      (∀ b s1 s2,
        (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Ok b) s1 →
        (write_TLB idx (tlb_set_pte (k_n := 8) ent pte_new)).run s1 = .ok () s2 →
        (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
          .ok (.Ok (tlb_get_ppn sv_width ent vpn, pbmt, ptw1)) s2) ∧
      (∀ e s1,
        (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Err e) s1 →
        (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
          .ok (.Err (.PTW_Access (), { ptw1 with cheri_page_fault := some .CheriPage_St })) s1 ∧
        (translationException ac (.PTW_Access ()) { ptw1 with cheri_page_fault := some .CheriPage_St }).run s1 =
          .ok (.E_SAMO_Access_Fault ()) s1) := by
  dsimp only
  have hpriv_ne : priv ≠ Privilege.Machine := by
    intro hm; subst hm; unfold pte_rwxu_permission_ok at hrwxu
    cases ac with | Cache _ => simp [isTaggedWrite] at htw | _ => exact internal_error_not_ok hrwxu
  obtain ⟨pbmt, hpbmt_run⟩ := get_pte_pbmt_ok_of_valid (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) s hpbmt
  obtain ⟨clb, hperm⟩ := pte_permission_ok_YRGE1_YW1_eval ac priv mxr do_sum
    (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))
    (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ptw s ms true hms hyrge1 hpriv_ne hrwxu hYW1
  simp only [hSvadu, Bool.true_or, Bool.and_self] at hperm
  let ptw1 : ext_ptw := { ptw with cap_load_behaviour := clb, cheri_page_fault := none }
  have hup := (update_pte_svadu_spec ent.pteAddr ent.pte ac ptw1 s ms hms hSvadu).1 htw hyrge1 hYD0
  have hstep := translate_TLB_hit_64_step sv_width hsv asid vpn ac priv mxr do_sum ptw ptw1 idx ent s pbmt true hpbmt_run hperm
  refine ⟨pbmt, ptw1, rfl, ?_, ?_⟩
  · intro b s1 s2 hwr hwtlb
    exact hstep.2.2 rfl _ _ s1 s2 (hup.1 b s1 hwr) hwtlb
  · intro e s1 hwr
    refine ⟨hstep.2.1 rfl _ _ s1 (hup.2 e s1 hwr), ?_⟩
    cases ac with | Write _ | ReadWrite _ => rfl | _ => simp [isTaggedWrite] at htw

/-! ### 5. Exhaustive `translationException` Coverage (`InstructionFetch`, `Cache .Zero`, Invalid/Misaligned) -/

/-- Complete `translationException` coverage for instruction fetch, `CBO.ZERO`,
    invalid/misaligned PTEs, and `PTW_PTE_Update` across read/write/AMO accesses. -/
theorem translationException_exhaustive_spec (s : State) (ptw : ext_ptw) :
    ((translationException (.InstructionFetch ()) (.PTW_Access ()) ptw).run s = .ok (.E_Fetch_Access_Fault ()) s) ∧
    (∀ f, f ≠ .PTW_Access () →
      (translationException (.InstructionFetch ()) f ptw).run s = .ok (.E_Fetch_Page_Fault ()) s) ∧
    ((translationException (.Cache .Zero) (.PTW_Access ()) ptw).run s = .ok (.E_SAMO_Access_Fault ()) s) ∧
    (∀ f, f ≠ .PTW_Access () →
      (translationException (.Cache .Zero) f ptw).run s = .ok (.E_SAMO_Page_Fault ()) s) ∧
    (∀ t1 t2,
      (translationException (.Write t1) (.PTW_Invalid_PTE ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.Write t1) (.PTW_Misaligned ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_Invalid_PTE ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.ReadWrite (t1, t2)) (.PTW_Misaligned ()) ptw).run s = .ok (.E_SAMO_Page_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_Invalid_PTE ()) ptw).run s = .ok (.E_Load_Page_Fault ()) s ∧
      (translationException (.Read t1) (.PTW_Misaligned ()) ptw).run s = .ok (.E_Load_Page_Fault ()) s) ∧
    (∀ e, ptw.cheri_page_fault = some e → ∀ t1 t2,
      (translationException (.ReadWrite (t1, t2)) (.PTW_PTE_Update ()) ptw).run s =
        .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s ∧
      (translationException (.Read t1) (.PTW_PTE_Update ()) ptw).run s =
        .ok (.E_Extension (.EXC_CHERI (.CapCheckType_Pte e))) s) := by
  refine ⟨rfl, ?_, rfl, ?_, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun _ h _ _ => by unfold translationException; simp [h]⟩
  · intro f hf; cases f with
    | PTW_Access => exact absurd rfl hf
    | _ => rfl
  · intro f hf; cases f with
    | PTW_Access => exact absurd rfl hf
    | _ => rfl

end CheriProofs
