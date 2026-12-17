import CheriProofs.StateTransitions
import LeanRV64D.RiscvInstsEnd

/-!
# Memory Access Authorization & Capability Memory Safety (Property 1)

This module formalizes **Property 1** from the CHERI-MIPS (IEEE S&P 2020) and
Arm Morello (ESOP 2022, `CHERI_Mem_Properties`) proofs on top of the
CHERI-Alliance Sail RISC-V (RV64D) model:

1. **Memory Access Authorization (`cap_mem_access_authorised_spec`)**:
   Whenever `cap_mem_access_authorised auth_val (Virtaddr vaddr) acc_type`
   returns `true`, `auth_val` is tagged, well-formed, unsealed, permitted for
   `acc_type`, and covers `[vaddr, vaddr + cap_size)` in bounds.
2. **Closed-Loop Memory Safety**:
   Every capability prepared for storage by `StoreCapImm`, `StoreCondCap`, and
   `AMOSwapCap` is both well-formed and bounded by `Auth`.
3. **All 9 Capability Memory Instructions (`LoadCapImm`, `LoadResCap`, `C_LYSP`,
   `C_LY`, `StoreCapImm`, `StoreCondCap`, `C_SYSP`, `C_SY`, `AMOSwapCap`)**:
   Proved once generically over `UnprivCapInv`, yielding both `PreservesWF` and
   `PreservesInv (UnprivInv Auth s0)` as one-line corollaries.
-/

namespace CheriProofs

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CapAccessType

/-! ### 1. Property 1: Memory Access Authorization Specification -/

/-- Plain-English authorization predicate for a capability memory access. -/
def CapMemAuthorised (auth_val : Capability) (vaddr : BitVec 64) (acc_type : CapAccessType) : Prop :=
  auth_val.tag = true ∧
  capIsMalformed auth_val = false ∧
  capIsSealed auth_val = false ∧
  (match acc_type with
   | .Cap_Read => ∃ s', (canR auth_val).run default = EStateM.Result.ok true s'
   | .Cap_Write => ∃ s', (canW auth_val).run default = EStateM.Result.ok true s'
   | .Cap_ReadWrite =>
       (∃ s', (canR auth_val).run default = EStateM.Result.ok true s') ∧
       (∃ s', (canW auth_val).run default = EStateM.Result.ok true s')) ∧
  (∃ base top,
    capBounds auth_val = some (base, top) ∧
    ((base ≤ vaddr.toNat ∧ vaddr.toNat + Functions.cap_size.toNat ≤ min top (2 ^ 64)) ∨
     (base = 0 ∧ 2 ^ 64 ≤ top)))

private theorem getArchPerms_run_default_some (c : Capability) (p : ArchPerms)
    (hoptP : capPackedPerms c = some (packPerms p c.g c.sd_perms)) :
    ∃ s', (getArchPerms c).run default = EStateM.Result.ok (some p) s' := by
  unfold capPackedPerms at hoptP
  cases hr : (getArchPerms c).run default with
  | error _ _ => rw [hr] at hoptP; cases hoptP
  | ok res s' =>
    rw [hr] at hoptP
    cases res with
    | none => cases hoptP
    | some p0 =>
      have hp0 : p0 = p := packPerms_inj (by simpa using hoptP)
      subst hp0; exact ⟨s', rfl⟩

/-- Any architectural permission bit query (`canR`, `canW`, etc.) is state-independent
    and agrees with running on `default`. -/
private theorem preservesRegs_archPerm_val (f : ArchPerms → Bool) (c : Capability) :
    PreservesRegs (do pure (f (← getArchPermsLegalized c)))
      (fun b => ∃ s', (do pure (f (← getArchPermsLegalized c))).run default = EStateM.Result.ok b s') := by
  unfold getArchPermsLegalized
  simp only [bind_assoc]
  refine PreservesRegs.bind (preservesRegs_getArchPerms c) fun optP hoptP => ?_
  cases optP with
  | none =>
    simp only [pure_bind]
    refine PreservesRegs.pure ⟨default, ?_⟩
    have hget : (getArchPerms c).run default = EStateM.Result.ok none default := by
      unfold getArchPerms getCapPermsAndMode
      simp [hoptP, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok none default from hget]; rfl
  | some p =>
    simp only [pure_bind]
    obtain ⟨s', hget⟩ := getArchPerms_run_default_some c p hoptP.2
    refine PreservesRegs.pure ⟨s', ?_⟩
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok (some p) s' from hget]; rfl

/-- `inCapBounds cap addr size = true` implies `[addr, addr + size)` is within
    the capability's decoded bounds (or the capability has infinite bounds `[0, ≥ 2^64)`). -/
theorem preservesRegs_inCapBounds_spec (cap : Capability) (addr : BitVec 64) (size : Nat) :
    PreservesRegs (inCapBounds cap addr size)
      (fun ok => ok = true →
        ∃ base top, capBounds cap = some (base, top) ∧
        ((base ≤ addr.toNat ∧ addr.toNat + size ≤ min top (2 ^ 64)) ∨
         (base = 0 ∧ 2 ^ 64 ≤ top))) := by
  unfold inCapBounds
  refine PreservesRegs.bind (preservesRegs_getCapBounds cap) fun b hb => ?_
  cases b with
  | none => exact PreservesRegs.pure (fun h => by cases h)
  | some p =>
    rcases p with ⟨base, top⟩
    refine PreservesRegs.pure fun h => ⟨base, top, hb, ?_⟩
    have hpow : (2 ^i Functions.xlen) = (2 ^ 64 : Int) := by decide
    have hmin : ((2 ^ 64 : Int).toNat) = 2 ^ 64 := by decide
    unfold decodedBoundsInfinite at h
    rw [hpow] at h
    simp only [hmin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
               BitVec.toNatInt, ge_iff_le] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [Int.add_comm] at h1 h2; omega
    · right; simp at h1 h2; omega

/-- **Theorem (Property 1 — Memory Access Authorization)**:
    `cap_mem_access_authorised` never modifies registers, and whenever it returns `true`,
    the authorizing capability is tagged, well-formed, unsealed, holds the required
    R/W permission, and contains `[vaddr, vaddr + cap_size)` within its decoded bounds. -/
theorem cap_mem_access_authorised_spec (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_access_authorised auth_val vaddr acc_type)
      (fun ok => ok = true → CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type) := by
  cases vaddr with
  | Virtaddr va =>
    unfold cap_mem_access_authorised; dsimp only [bits_of_virtaddr]
    refine PreservesRegs.bind (PreservesRegs.assert _ _) fun _ _ => ?_
    refine PreservesRegs.bind (PreservesRegs.assert _ _) fun _ _ => ?_
    have hR : PreservesRegs (canR auth_val)
        (fun b => b = true → ∃ s', (canR auth_val).run default = EStateM.Result.ok true s') :=
      (preservesRegs_archPerm_val ArchPerms.R auth_val).weaken fun b hb h => by subst h; exact hb
    have hW : PreservesRegs (canW auth_val)
        (fun b => b = true → ∃ s', (canW auth_val).run default = EStateM.Result.ok true s') :=
      (preservesRegs_archPerm_val ArchPerms.W auth_val).weaken fun b hb h => by subst h; exact hb
    have hperm :
        PreservesRegs
          (match acc_type with
           | .Cap_Read => canR auth_val
           | .Cap_Write => canW auth_val
           | .Cap_ReadWrite => canR auth_val <&&> canW auth_val)
          (fun b => b = true →
            match acc_type with
            | .Cap_Read => ∃ s', (canR auth_val).run default = EStateM.Result.ok true s'
            | .Cap_Write => ∃ s', (canW auth_val).run default = EStateM.Result.ok true s'
            | .Cap_ReadWrite =>
                (∃ s', (canR auth_val).run default = EStateM.Result.ok true s') ∧
                (∃ s', (canW auth_val).run default = EStateM.Result.ok true s')) := by
      cases acc_type with
      | Cap_Read => exact hR
      | Cap_Write => exact hW
      | Cap_ReadWrite => exact PreservesRegs.andM_both hR fun _ => hW
    refine (PreservesRegs.andM_both
      (PreservesRegs.pure (Q := fun b => b = true → auth_val.tag = true ∧ capIsMalformed auth_val = false)
        fun h => by unfold capTaggedAndNotMalformed at h; simpa [Functions.not] using h)
      fun _ => PreservesRegs.andM_both
        (PreservesRegs.pure (Q := fun b => b = true → capIsSealed auth_val = false)
          fun h => by simpa [Functions.not] using h)
        fun _ => PreservesRegs.andM_both hperm
          fun _ => PreservesRegs.andM_both
            ((PreservesRegs.orM (PreservesRegs.pure trivial) (preservesRegs_capBoundsInfinite auth_val)).weaken
              fun _ _ _ => trivial)
            fun _ => preservesRegs_inCapBounds_spec auth_val va Functions.cap_size.toNat).weaken ?_
    intro ok hok htrue
    obtain ⟨⟨htag, hmal⟩, hseal, hp, _, hbounds⟩ := hok htrue
    exact ⟨htag, hmal, hseal, hp, hbounds⟩

/-- `cap_mem_standard_errors` never modifies registers, and returning `none` (no exception)
    guarantees `CapMemAuthorised` AND alignment. -/
theorem cap_mem_standard_errors_spec (auth_val : Capability) (vaddr : virtaddr)
    (acc_type : CapAccessType) :
    PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
      (fun res => res = none →
        CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
        is_aligned_vaddr vaddr Functions.cap_size.toNat = true) := by
  unfold cap_mem_standard_errors
  refine PreservesRegs.bind (cap_mem_access_authorised_spec auth_val vaddr acc_type) fun ok hok => ?_
  cases ok
  · simp only [Functions.not, Bool.not_false, ↓reduceIte]
    exact PreservesRegs.pure fun h => by cases h
  · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hal : is_aligned_vaddr vaddr Functions.cap_size.toNat
    · simp only [Bool.not_false, ↓reduceIte]; exact PreservesRegs.pure fun h => by cases h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact PreservesRegs.pure fun _ => ⟨hok rfl, trivial⟩

/-! ### 2. Explicit Memory Subsystem Assumptions -/

/-- Assumption: the memory subsystem has no hardware faults corrupting tags/metadata,
    and neither page-table walks (`translateAddr`) nor memory reads/writes mutate CPU registers. -/
structure MemorySubsystemNoFault : Prop where
  translateAddr_regs :
    ∀ vaddr typ, PreservesRegs (translateAddr vaddr typ) (fun _ => True)
  mem_write_cap_regs :
    ∀ addr pbmt cap aq rl con, PreservesRegs (mem_write_cap addr pbmt cap aq rl con) (fun _ => True)
  mem_read_cap_wf :
    ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with | .Ok c => capWellFormed c | .Err _ => True)

/-- Assumption for unprivileged monotonicity: every capability stored in memory
    (initially, and inductively preserved by all stores — see Section 3 below)
    is bounded by `Auth`. -/
structure MemoryAuthorityBounded (Auth : AuthoritySet) : Prop extends MemorySubsystemNoFault where
  mem_read_cap_auth :
    ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with | .Ok c => Auth.holds c | .Err _ => True)

/-! ### 3. Closed-Loop Store Theorems (Inductive Justification of Memory Invariants) -/

/-- Any capability prepared for storage by `StoreCapImm`, `StoreCondCap`, or `AMOSwapCap`
    is ALWAYS well-formed if the source register capability was well-formed. -/
theorem stored_cap_well_formed (rs2_cap auth_val : Capability) (hwf : capWellFormed rs2_cap) :
    PreservesRegs
      (do let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
          legalizeStoredPermissions c1 auth_val)
      capWellFormed :=
  PreservesRegs.bind (preservesRegs_canC auth_val) fun _ _ =>
    (preservesRegs_legalizeStoredPermissions _ auth_val).weaken fun _ ⟨hwf2, _⟩ =>
      hwf2 (capWellFormed_clearTagIf hwf _)

/-- Any capability prepared for storage by `StoreCapImm`, `StoreCondCap`, or `AMOSwapCap`
    is ALWAYS bounded by `Auth` if the source register capability was bounded by `Auth`. -/
theorem stored_cap_bounded_by_auth (Auth : AuthoritySet) (rs2_cap auth_val : Capability)
    (hauth : Auth.holds rs2_cap) :
    PreservesRegs
      (do let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
          legalizeStoredPermissions c1 auth_val)
      Auth.holds := by
  refine PreservesRegs.bind (preservesRegs_canC auth_val) fun cPerm _ => ?_
  have hc1 : Auth.holds (clearTagIf rs2_cap (Functions.not cPerm)) := by
    cases cPerm
    · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
    · simpa [clearTagIf, Functions.not] using hauth
  unfold legalizeStoredPermissions legalizeSL; simp only [pure_bind]
  refine PreservesRegs.bind (preservesRegs_canSL auth_val) fun sl _ => PreservesRegs.pure ?_
  cases (Functions.not sl && ((clearTagIf rs2_cap (Functions.not cPerm)).g == zeros (n := 1)))
  · simpa [clearTagIf, Functions.not] using hc1
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])

/-! ### 4. Generic Memory Instruction Proofs (Parameterized by `UnprivCapInv`) -/

theorem preservesInv_internal_error {I : State → Prop} {α : Type} (file : String) (line : Int)
    (msg : String) :
    PreservesInv I (internal_error file line msg : SailM α) (fun _ => False) :=
  fun _ _ _ _ hrun => False.elim (internal_error_not_ok hrun)

private theorem loaded_cap_inv (U : UnprivCapInv) (v auth_val : Capability) (hv : U.cap v) (clear_tag : Bool) :
    PreservesRegs (legalizeLoadedPermissions (clearTagIf v clear_tag) auth_val) U.cap :=
  (preservesRegs_legalizeLoadedPermissions _ auth_val).weaken fun c' ⟨hwf, hle⟩ =>
    U.downwardOf c' _ (U.clearTagIf_cap hv clear_tag) hwf hle

private theorem preservesRegs_canC_tagged (auth_val : Capability) :
    PreservesRegs
      (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data)
      (fun _ => True) :=
  PreservesRegs.bind (preservesRegs_canC auth_val) fun b _ => by cases b <;> exact PreservesRegs.pure trivial

private theorem load_tail_inv (U : UnprivCapInv) (rd : regidx) (v auth_val : Capability)
    (hv : U.cap v) (ptw : ext_ptw) :
    PreservesInv U.inv
      (do
        let c ← legalizeLoadedPermissions
          (clearTagIf v (← ((pure (ptw.cap_load_behaviour == CapLoadBehaviour.CapLoadClear) : SailM Bool) <||>
            (do pure (Functions.not (← canC auth_val)))))) auth_val
        wY_bits rd c
        pure RETIRE_SUCCESS)
      (fun _ => True) := by
  refine PreservesInv.bind
    (U.lift (PreservesRegs.orM (PreservesRegs.pure trivial)
      (PreservesRegs.bind (preservesRegs_canC auth_val) fun _ _ => PreservesRegs.pure trivial))) fun clear_tag _ => ?_
  refine PreservesInv.bind (U.lift (loaded_cap_inv U v auth_val hv clear_tag)) fun finalCap hfinal => ?_
  exact PreservesInv.bind (U.wY_bits rd hfinal) fun _ _ => PreservesInv.pure trivial

private theorem execute_LoadCapImm_inv (U : UnprivCapInv) (hmem : MemorySubsystemNoFault)
    (hread : ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with | .Ok c => U.cap c | .Err _ => True))
    (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv U.inv (execute_LoadCapImm rd rs1 imm) (fun _ => True) := by
  unfold execute_LoadCapImm; dsimp only
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ => ?_
  refine PreservesInv.bind (U.lift (cap_mem_standard_errors_spec auth_val vaddr Cap_Read)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.lift (preservesRegs_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.lift (hmem.translateAddr_regs vaddr _)) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (U.lift (hread _ addr pbmt false false false)) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact load_tail_inv U rd v auth_val hmr ext_ptw

private theorem execute_LoadResCap_inv (U : UnprivCapInv) (hmem : MemorySubsystemNoFault)
    (hread : ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with | .Ok c => U.cap c | .Err _ => True))
    (hplat : PlatformExternsPreserveRegs) (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_LoadResCap rd rs1 aq rl) (fun _ => True) := by
  unfold execute_LoadResCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ => ?_
  refine PreservesInv.bind (U.lift (cap_mem_standard_errors_spec auth_val vaddr Cap_Read)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.lift (preservesRegs_canC_tagged auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.lift (hmem.translateAddr_regs vaddr _)) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind (U.lift (hread _ addr pbmt aq (aq && rl) true)) fun mr hmr => ?_
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢; split
        · exact PreservesInv.pure trivial
        · exact PreservesInv.bind (U.lift (hplat.load_reservation_regs _)) fun _ _ =>
            load_tail_inv U rd v auth_val hmr ext_ptw

/-- `StoreCapImm` preserves any register-only invariant `I` (including `StateWellFormed`
    and `UnprivInv Auth s0`). -/
theorem execute_StoreCapImm_inv {I : State → Prop} (hI : RegOnlyInv I)
    (hmem : MemorySubsystemNoFault) (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesInv I (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) := by
  have hga : PreservesRegs (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)) (fun _ => True) := by
    unfold get_cheri_mode_cap_addr
    refine PreservesRegs.bind preservesRegs_effective_cheri_mode fun mode _ => ?_
    cases mode with
    | CapPtrMode =>
      cases rs1
      exact PreservesRegs.bind (preservesRegs_rX_full _) fun _ _ =>
        PreservesRegs.bind (preservesRegs_rX_full _) fun _ _ => PreservesRegs.pure trivial
    | IntPtrMode =>
      exact PreservesRegs.bind (PreservesRegs.readReg Register.ddc) fun _ _ =>
        PreservesRegs.bind (preservesRegs_rX_bits rs1) fun _ _ => PreservesRegs.pure trivial
  have hr2 : PreservesRegs (rY_bits rs2) (fun _ => True) := by cases rs2; exact preservesRegs_rX_full _
  unfold execute_StoreCapImm; dsimp only
  refine PreservesInv.bind (hga.toPreservesInv hI) fun ⟨auth_val, vaddr⟩ _ => ?_
  refine PreservesInv.bind ((cap_mem_standard_errors_spec auth_val vaddr Cap_Write).toPreservesInv hI) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (hr2.toPreservesInv hI) fun _ _ => ?_
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv hI) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv hI) fun c2 _ => ?_
    refine PreservesInv.bind ((hmem.translateAddr_regs vaddr _).toPreservesInv hI) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩; dsimp only; split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind ((hmem.mem_write_cap_regs addr pbmt c2 false false false).toPreservesInv hI) fun mw _ => ?_
        cases mw with
        | Err _ => exact PreservesInv.pure trivial
        | Ok b =>
          cases b
          · exact (preservesInv_internal_error _ _ _).weaken fun _ h => False.elim h
          · exact PreservesInv.pure trivial

private theorem execute_StoreCondCap_inv (U : UnprivCapInv)
    (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_StoreCondCap rd rs2 rs1 aq rl) (fun _ => True) := by
  have hcancel : ∀ v, PreservesInv U.inv (do wX_bits rd v; cancel_reservation (); pure RETIRE_SUCCESS) (fun _ => True) :=
    fun v => PreservesInv.bind (U.wX_bits rd v) fun _ _ =>
      PreservesInv.bind (U.lift hplat.cancel_reservation_regs) fun _ _ => PreservesInv.pure trivial
  unfold execute_StoreCondCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ => ?_
  refine PreservesInv.bind (U.lift (cap_mem_standard_errors_spec auth_val vaddr Cap_Write)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.rY_bits rs2) fun _ _ => ?_
    refine PreservesInv.bind (U.lift (preservesRegs_canC auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.lift (preservesRegs_legalizeStoredPermissions _ auth_val)) fun c2 _ => ?_
    refine PreservesInv.bind (U.lift (hmem.translateAddr_regs vaddr _)) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩; dsimp only; split
      · exact hcancel _
      · split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind (U.lift (hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl true)) fun mw _ => ?_
          cases mw with
          | Err _ => exact PreservesInv.pure trivial
          | Ok b => cases b <;> exact hcancel _

private theorem execute_AMOSwapCap_inv (U : UnprivCapInv) (hmem : MemorySubsystemNoFault)
    (hread : ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with | .Ok c => U.cap c | .Err _ => True))
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv U.inv (execute_AMOSwapCap rd rs2 rs1 aq rl) (fun _ => True) := by
  unfold execute_AMOSwapCap
  refine PreservesInv.bind (U.get_cheri_mode_cap_addr rs1 _) fun ⟨auth_val, vaddr⟩ _ => ?_
  refine PreservesInv.bind (U.lift (cap_mem_standard_errors_spec auth_val vaddr Cap_ReadWrite)) fun err _ => ?_
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (U.rY_bits rs2) fun _ _ => ?_
    refine PreservesInv.bind (U.lift (preservesRegs_canC auth_val)) fun _ _ => ?_
    simp only [pure_bind]
    refine PreservesInv.bind (U.lift (preservesRegs_legalizeStoredPermissions _ auth_val)) fun c2 _ => ?_
    refine PreservesInv.bind (U.lift (preservesRegs_canC_tagged auth_val)) fun _ _ => ?_
    refine PreservesInv.bind (U.lift (hmem.translateAddr_regs vaddr _)) fun tr _ => ?_
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩; dsimp only; split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind (U.lift (hread _ addr pbmt aq (aq && rl) false)) fun mr hmr => ?_
        cases mr with
        | Err _ => exact PreservesInv.pure trivial
        | Ok v =>
          dsimp only at hmr ⊢; split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind (U.lift (hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl false)) fun mw _ => ?_
            cases mw with
            | Err _ => exact PreservesInv.pure trivial
            | Ok _ => exact load_tail_inv U rd v auth_val hmr ext_ptw

/-! ### 5. All 9 Capability Memory Instructions (`StateWellFormed` & `UnprivInv Auth s0`) -/

theorem execute_LoadCapImm_wf (hmem : MemorySubsystemNoFault) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesWF (execute_LoadCapImm rd rs1 imm) (fun _ => True) :=
  execute_LoadCapImm_inv UnprivCapInv.wf hmem hmem.mem_read_cap_wf rd rs1 imm

theorem execute_LoadCapImm_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_LoadCapImm rd rs1 imm) (fun _ => True) :=
  execute_LoadCapImm_inv (UnprivCapInv.unpriv Auth s0) hmem.toMemorySubsystemNoFault hmem.mem_read_cap_auth rd rs1 imm

theorem execute_LoadResCap_wf (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_LoadResCap rd rs1 aq rl) (fun _ => True) :=
  execute_LoadResCap_inv UnprivCapInv.wf hmem hmem.mem_read_cap_wf hplat rd rs1 aq rl

theorem execute_LoadResCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (hplat : PlatformExternsPreserveRegs)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_LoadResCap rd rs1 aq rl) (fun _ => True) :=
  execute_LoadResCap_inv (UnprivCapInv.unpriv Auth s0) hmem.toMemorySubsystemNoFault hmem.mem_read_cap_auth hplat rd rs1 aq rl

theorem execute_StoreCapImm_wf (hmem : MemorySubsystemNoFault) (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesWF (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) :=
  execute_StoreCapImm_inv regOnly_stateWellFormed hmem rs2 rs1 imm

theorem execute_StoreCapImm_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) :=
  execute_StoreCapImm_inv (regOnly_unprivInv Auth s0) hmem rs2 rs1 imm

theorem execute_StoreCondCap_wf (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_StoreCondCap rd rs2 rs1 aq rl) (fun _ => True) :=
  execute_StoreCondCap_inv UnprivCapInv.wf hmem hplat rd rs2 rs1 aq rl

theorem execute_StoreCondCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_StoreCondCap rd rs2 rs1 aq rl) (fun _ => True) :=
  execute_StoreCondCap_inv (UnprivCapInv.unpriv Auth s0) hmem hplat rd rs2 rs1 aq rl

theorem execute_AMOSwapCap_wf (hmem : MemorySubsystemNoFault) (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_AMOSwapCap rd rs2 rs1 aq rl) (fun _ => True) :=
  execute_AMOSwapCap_inv UnprivCapInv.wf hmem hmem.mem_read_cap_wf rd rs2 rs1 aq rl

theorem execute_AMOSwapCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_AMOSwapCap rd rs2 rs1 aq rl) (fun _ => True) :=
  execute_AMOSwapCap_inv (UnprivCapInv.unpriv Auth s0) hmem.toMemorySubsystemNoFault hmem.mem_read_cap_auth rd rs2 rs1 aq rl

theorem execute_C_LYSP_wf (hmem : MemorySubsystemNoFault) (rd : regidx) (uimm : BitVec 10) :
    PreservesWF (execute_C_LYSP rd uimm) (fun _ => True) := execute_LoadCapImm_wf hmem rd sp _
theorem execute_C_LYSP_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd : regidx) (uimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_LYSP rd uimm) (fun _ => True) :=
  execute_LoadCapImm_unpriv Auth s0 hmem rd sp _

theorem execute_C_LY_wf (hmem : MemorySubsystemNoFault) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesWF (execute_C_LY rdc rsc1 uimm) (fun _ => True) := execute_LoadCapImm_wf hmem _ _ _
theorem execute_C_LY_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_C_LY rdc rsc1 uimm) (fun _ => True) :=
  execute_LoadCapImm_unpriv Auth s0 hmem _ _ _

theorem execute_C_SYSP_wf (hmem : MemorySubsystemNoFault) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesWF (execute_C_SYSP rs2 uimm) (fun _ => True) := execute_StoreCapImm_wf hmem rs2 sp _
theorem execute_C_SYSP_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_SYSP rs2 uimm) (fun _ => True) :=
  execute_StoreCapImm_unpriv Auth s0 hmem rs2 sp _

theorem execute_C_SY_wf (hmem : MemorySubsystemNoFault) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesWF (execute_C_SY rsc2 rsc1 uimm) (fun _ => True) := execute_StoreCapImm_wf hmem _ _ _
theorem execute_C_SY_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_C_SY rsc2 rsc1 uimm) (fun _ => True) :=
  execute_StoreCapImm_unpriv Auth s0 hmem _ _ _

end CheriProofs
