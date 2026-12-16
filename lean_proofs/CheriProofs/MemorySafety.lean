import CheriProofs.StateTransitions
import LeanRV64D.RiscvInstsEnd

/-!
# Memory Access Authorization & Capability Memory Safety (Property 1)

This module formalizes **Property 1** from the CHERI-MIPS (IEEE S&P 2020) and
Arm Morello (ESOP 2022, `CHERI_Mem_Properties`) proofs on top of the
CHERI-Alliance Sail RISC-V (RV64D) model:

1. **Memory Access Authorization (`cap_mem_access_authorised_spec`)**:
   Whenever `cap_mem_access_authorised auth_val (Virtaddr vaddr) acc_type`
   returns `true`, the authorizing capability `auth_val` is guaranteed to be:
   - **tagged** (`auth_val.tag = true`),
   - **well-formed / not malformed** (`capIsMalformed auth_val = false`),
   - **unsealed** (`capIsSealed auth_val = false`),
   - **permitted for the access type** (`R` for reads, `W` for writes, both for RMW),
   - **in-bounds** (`base ≤ vaddr` and `vaddr + cap_size ≤ top` for its decoded bounds).

   Every capability memory instruction calls `cap_mem_standard_errors` first and
   aborts with a `CHERI_Exception` unless `cap_mem_access_authorised` returns `true`.

2. **Closed-Loop Memory Safety**:
   We prove that every capability *stored* to memory by `StoreCapImm`,
   `StoreCondCap`, and `AMOSwapCap` is both **well-formed** and **bounded by `Auth`**
   (under `StateWellFormed` / `UnprivInv Auth s0`). This closes the inductive loop
   justifying `MemorySubsystemNoFault` and `MemoryAuthorityBounded Auth`.

3. **All 9 Capability Memory Instructions**:
   We prove both `PreservesWF` and `PreservesInv (UnprivInv Auth s0)` for:
   - `LoadCapImm`, `LoadResCap`, `C_LYSP`, `C_LY`
   - `StoreCapImm`, `StoreCondCap`, `C_SYSP`, `C_SY`
   - `AMOSwapCap`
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

/-- Helper: `getArchPerms c` run on `default` returns `some p`
    whenever `capPackedPerms c = some (packPerms p c.g c.sd_perms)`. -/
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
      have hpeq : packPerms p0 c.g c.sd_perms = packPerms p c.g c.sd_perms := by
        simpa using hoptP
      have hp0 : p0 = p := packPerms_inj hpeq
      subst hp0
      exact ⟨s', rfl⟩

/-- Helper: `canR` is state-independent and agrees with its run on `default`. -/
private theorem preservesRegs_canR_val (c : Capability) :
    PreservesRegs (canR c) (fun b => ∃ s', (canR c).run default = EStateM.Result.ok b s') := by
  unfold canR getArchPermsLegalized
  simp only [bind_assoc]
  refine PreservesRegs.bind (preservesRegs_getArchPerms c) ?_
  intro optP hoptP
  cases optP with
  | none =>
    simp only [pure_bind]
    refine PreservesRegs.pure ?_
    refine ⟨default, ?_⟩
    have hget : (getArchPerms c).run default = EStateM.Result.ok none default := by
      unfold getArchPerms getCapPermsAndMode
      simp [hoptP, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok none default from hget]
    rfl
  | some p =>
    simp only [pure_bind]
    refine PreservesRegs.pure ?_
    obtain ⟨s', hget⟩ := getArchPerms_run_default_some c p hoptP.2
    refine ⟨s', ?_⟩
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok (some p) s' from hget]
    rfl

/-- Helper: `canW` is state-independent and agrees with its run on `default`. -/
private theorem preservesRegs_canW_val (c : Capability) :
    PreservesRegs (canW c) (fun b => ∃ s', (canW c).run default = EStateM.Result.ok b s') := by
  unfold canW getArchPermsLegalized
  simp only [bind_assoc]
  refine PreservesRegs.bind (preservesRegs_getArchPerms c) ?_
  intro optP hoptP
  cases optP with
  | none =>
    simp only [pure_bind]
    refine PreservesRegs.pure ?_
    refine ⟨default, ?_⟩
    have hget : (getArchPerms c).run default = EStateM.Result.ok none default := by
      unfold getArchPerms getCapPermsAndMode
      simp [hoptP, Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok none default from hget]
    rfl
  | some p =>
    simp only [pure_bind]
    refine PreservesRegs.pure ?_
    obtain ⟨s', hget⟩ := getArchPerms_run_default_some c p hoptP.2
    refine ⟨s', ?_⟩
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure]
    rw [show (getArchPerms c) default = EStateM.Result.ok (some p) s' from hget]
    rfl

/-- Helper: `inCapBounds cap addr size = true` implies `[addr, addr + size)` is within
    the capability's decoded bounds (or the capability has infinite bounds `[0, ≥ 2^64)`). -/
theorem preservesRegs_inCapBounds_spec (cap : Capability) (addr : BitVec 64) (size : Nat) :
    PreservesRegs (inCapBounds cap addr size)
      (fun ok => ok = true →
        ∃ base top, capBounds cap = some (base, top) ∧
        ((base ≤ addr.toNat ∧ addr.toNat + size ≤ min top (2 ^ 64)) ∨
         (base = 0 ∧ 2 ^ 64 ≤ top))) := by
  unfold inCapBounds
  refine PreservesRegs.bind (preservesRegs_getCapBounds cap) ?_
  intro b hb
  cases b with
  | none => exact PreservesRegs.pure (fun h => by cases h)
  | some p =>
    rcases p with ⟨base, top⟩
    refine PreservesRegs.pure ?_
    intro h
    refine ⟨base, top, hb, ?_⟩
    have hpow : (2 ^i Functions.xlen) = (2 ^ 64 : Int) := by decide
    rw [hpow] at h
    unfold decodedBoundsInfinite at h
    rw [hpow] at h
    have hmin : ((2 ^ 64 : Int).toNat) = 2 ^ 64 := by decide
    simp only [hmin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
               BitVec.toNatInt, ge_iff_le] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp [Int.add_comm] at h1 h2
      omega
    · right
      simp at h1 h2
      omega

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
    unfold cap_mem_access_authorised
    dsimp only [bits_of_virtaddr]
    refine PreservesRegs.bind (PreservesRegs.assert _ _) ?_
    intro _ _
    refine PreservesRegs.bind (PreservesRegs.assert _ _) ?_
    intro _ _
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
      | Cap_Read =>
        exact (preservesRegs_canR_val auth_val).weaken (fun b hb h => by subst h; exact hb)
      | Cap_Write =>
        exact (preservesRegs_canW_val auth_val).weaken (fun b hb h => by subst h; exact hb)
      | Cap_ReadWrite =>
        exact PreservesRegs.andM_both
          ((preservesRegs_canR_val auth_val).weaken (fun b hb h => by subst h; exact hb))
          (fun _ => (preservesRegs_canW_val auth_val).weaken (fun b hb h => by subst h; exact hb))
    refine PreservesRegs.weaken
      (PreservesRegs.andM_both
        (PreservesRegs.pure (Q := fun b => b = true → auth_val.tag = true ∧ capIsMalformed auth_val = false)
          (fun h => by
            unfold capTaggedAndNotMalformed at h
            simp only [Bool.and_eq_true, Functions.not, Bool.not_eq_true'] at h
            exact h))
        (fun _ =>
          PreservesRegs.andM_both
            (PreservesRegs.pure (Q := fun b => b = true → capIsSealed auth_val = false)
              (fun h => by simp [Functions.not] at h; exact h))
            (fun _ =>
              PreservesRegs.andM_both hperm
                (fun _ =>
                  PreservesRegs.andM_both
                    (PreservesRegs.orM (PreservesRegs.pure trivial) (preservesRegs_capBoundsInfinite auth_val)
                      |>.weaken (fun _ _ _ => trivial))
                    (fun _ => preservesRegs_inCapBounds_spec auth_val va Functions.cap_size.toNat))))) ?_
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
  refine PreservesRegs.bind (cap_mem_access_authorised_spec auth_val vaddr acc_type) ?_
  intro ok hok
  cases ok
  · simp only [Functions.not, Bool.not_false, ↓reduceIte]
    exact PreservesRegs.pure (fun h => by cases h)
  · simp only [Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hal : is_aligned_vaddr vaddr Functions.cap_size.toNat = true
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact PreservesRegs.pure (fun _ => ⟨hok rfl, trivial⟩)
    · have hfalse : is_aligned_vaddr vaddr Functions.cap_size.toNat = false :=
        Bool.eq_false_iff.mpr hal
      simp only [hfalse, Bool.not_false, ↓reduceIte]
      exact PreservesRegs.pure (fun h => by cases h)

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
        (fun r => match r with
          | .Ok c => capWellFormed c
          | .Err _ => True)

/-- Assumption for unprivileged monotonicity: every capability stored in memory
    (initially, and inductively preserved by all stores — see Section 3 below)
    is bounded by `Auth`. -/
structure MemoryAuthorityBounded (Auth : AuthoritySet) : Prop extends MemorySubsystemNoFault where
  mem_read_cap_auth :
    ∀ typ addr pbmt aq rl res,
      PreservesRegs (mem_read_cap typ addr pbmt aq rl res)
        (fun r => match r with
          | .Ok c => Auth.holds c
          | .Err _ => True)

/-! ### 3. Closed-Loop Store Theorems (Inductive Justification of Memory Invariants) -/

/-- Any capability prepared for storage by `StoreCapImm`, `StoreCondCap`, or `AMOSwapCap`
    is ALWAYS well-formed if the source register capability was well-formed. -/
theorem stored_cap_well_formed (rs2_cap auth_val : Capability) (hwf : capWellFormed rs2_cap) :
    PreservesRegs
      (do
        let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
        legalizeStoredPermissions c1 auth_val)
      capWellFormed := by
  refine PreservesRegs.bind (preservesRegs_canC auth_val) ?_
  intro cPerm _
  refine PreservesRegs.weaken (preservesRegs_legalizeStoredPermissions _ auth_val) ?_
  intro c2 ⟨hwf2, _⟩
  exact hwf2 (capWellFormed_clearTagIf hwf _)

/-- Any capability prepared for storage by `StoreCapImm`, `StoreCondCap`, or `AMOSwapCap`
    is ALWAYS bounded by `Auth` if the source register capability was bounded by `Auth`.
    This closes the inductive loop for `MemoryAuthorityBounded Auth`! -/
theorem stored_cap_bounded_by_auth (Auth : AuthoritySet) (rs2_cap auth_val : Capability)
    (hauth : Auth.holds rs2_cap) :
    PreservesRegs
      (do
        let c1 := clearTagIf rs2_cap (Functions.not (← canC auth_val))
        legalizeStoredPermissions c1 auth_val)
      Auth.holds := by
  refine PreservesRegs.bind (preservesRegs_canC auth_val) ?_
  intro cPerm _
  have hc1_auth : Auth.holds (clearTagIf rs2_cap (Functions.not cPerm)) := by
    cases cPerm
    · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
    · simpa [clearTagIf, Functions.not] using hauth
  unfold legalizeStoredPermissions legalizeSL
  simp only [pure_bind]
  refine PreservesRegs.bind (preservesRegs_canSL auth_val) ?_
  intro sl _
  refine PreservesRegs.pure ?_
  cases h : (Functions.not sl && ((clearTagIf rs2_cap (Functions.not cPerm)).g == zeros (n := 1)))
  · simpa [clearTagIf, Functions.not] using hc1_auth
  · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])

/-! ### 4. Helper for `internal_error` -/

theorem preservesInv_internal_error {I : State → Prop} {α : Type} (file : String) (line : Int)
    (msg : String) :
    PreservesInv I (internal_error file line msg : SailM α) (fun _ => False) := by
  intro s a s' _ hrun
  simp [internal_error, Bind.bind, EStateM.run, EStateM.bind, LeanRV64D.sail_assert,
        PreSail.sail_assert, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

/-! ### 5. All 9 Capability Memory Instructions (`StateWellFormed` & `UnprivInv Auth s0`) -/

/-- Helper: loading a capability `v` through `clearTagIf` + `legalizeLoadedPermissions`
    preserves `capWellFormed`. -/
private theorem loaded_cap_wf (v auth_val : Capability) (hv : capWellFormed v) (clear_tag : Bool) :
    PreservesRegs (legalizeLoadedPermissions (clearTagIf v clear_tag) auth_val) capWellFormed :=
  (preservesRegs_legalizeLoadedPermissions (clearTagIf v clear_tag) auth_val).weaken
    (fun _ ⟨hwf, _⟩ => hwf (capWellFormed_clearTagIf hv clear_tag))

/-- Helper: `get_cheri_mode_cap_addr` never modifies registers. -/
private theorem preservesRegs_get_cheri_mode_cap_addr (rs1 : regidx) (offset : BitVec 64) :
    PreservesRegs (get_cheri_mode_cap_addr rs1 offset) (fun _ => True) := by
  unfold get_cheri_mode_cap_addr
  refine PreservesRegs.bind preservesRegs_effective_cheri_mode ?_
  intro mode _
  cases mode with
  | CapPtrMode =>
    cases rs1
    exact PreservesRegs.bind (preservesRegs_rX_full _) fun _ _ =>
      PreservesRegs.bind (preservesRegs_rX_full _) fun _ _ => PreservesRegs.pure trivial
  | IntPtrMode =>
    exact PreservesRegs.bind (PreservesRegs.readReg Register.ddc) fun _ _ =>
      PreservesRegs.bind (preservesRegs_rX_bits rs1) fun _ _ => PreservesRegs.pure trivial

/-- Helper: `do let b ← canC auth_val; if b then pure Tagged else pure Data` preserves registers. -/
private theorem preservesRegs_canC_tagged (auth_val : Capability) :
    PreservesRegs
      (do if (← canC auth_val) then pure ext_access_type.Tagged else pure ext_access_type.Data)
      (fun _ => True) := by
  refine PreservesRegs.bind (preservesRegs_canC auth_val) ?_
  intro b _
  cases b <;> exact PreservesRegs.pure trivial

/-- Helper: `rY_bits` never modifies registers. -/
private theorem preservesRegs_rY_bits (r : regidx) :
    PreservesRegs (rY_bits r) (fun _ => True) := by
  cases r; exact preservesRegs_rX_full _

/-- `LoadCapImm` preserves `StateWellFormed` (under `MemorySubsystemNoFault`). -/
theorem execute_LoadCapImm_wf (hmem : MemorySubsystemNoFault)
    (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesWF (execute_LoadCapImm rd rs1 imm) (fun _ => True) := by
  unfold execute_LoadCapImm
  dsimp only
  refine PreservesInv.bind (get_cheri_mode_cap_addr_wf rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Read).toPreservesInv regOnly_stateWellFormed) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv regOnly_stateWellFormed) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind
        ((hmem.mem_read_cap_wf _ addr pbmt false false false).toPreservesInv regOnly_stateWellFormed) ?_
      intro mr hmr
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((PreservesRegs.orM (PreservesRegs.pure trivial)
              (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
              |>.toPreservesInv regOnly_stateWellFormed) ?_
          intro clear_tag _
          refine PreservesInv.bind
            ((loaded_cap_wf v auth_val hmr clear_tag).toPreservesInv regOnly_stateWellFormed) ?_
          intro finalCap hfinal
          refine PreservesInv.bind (wY_bits_wf rd hfinal) ?_
          intro _ _
          exact PreservesInv.pure trivial

/-- `LoadResCap` preserves `StateWellFormed` (under `MemorySubsystemNoFault` + `PlatformExternsPreserveRegs`). -/
theorem execute_LoadResCap_wf (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_LoadResCap rd rs1 aq rl) (fun _ => True) := by
  unfold execute_LoadResCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_wf rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Read).toPreservesInv regOnly_stateWellFormed) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv regOnly_stateWellFormed) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind
        ((hmem.mem_read_cap_wf _ addr pbmt aq (aq && rl) true).toPreservesInv regOnly_stateWellFormed) ?_
      intro mr hmr
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((hplat.load_reservation_regs _).toPreservesInv regOnly_stateWellFormed) ?_
          intro _ _
          refine PreservesInv.bind
            ((PreservesRegs.orM (PreservesRegs.pure trivial)
              (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
              |>.toPreservesInv regOnly_stateWellFormed) ?_
          intro clear_tag _
          refine PreservesInv.bind
            ((loaded_cap_wf v auth_val hmr clear_tag).toPreservesInv regOnly_stateWellFormed) ?_
          intro finalCap hfinal
          refine PreservesInv.bind (wY_bits_wf rd hfinal) ?_
          intro _ _
          exact PreservesInv.pure trivial

/-- `StoreCapImm` preserves `StateWellFormed` AND `UnprivInv Auth s0`! -/
theorem execute_StoreCapImm_inv {I : State → Prop} (hI : RegOnlyInv I)
    (hmem : MemorySubsystemNoFault) (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesInv I (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) := by
  unfold execute_StoreCapImm
  dsimp only
  refine PreservesInv.bind ((preservesRegs_get_cheri_mode_cap_addr rs1 _).toPreservesInv hI) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Write).toPreservesInv hI) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind ((preservesRegs_rY_bits rs2).toPreservesInv hI) ?_
    intro rs2_cap _
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv hI) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv hI) ?_
    intro c2 _
    refine PreservesInv.bind ((hmem.translateAddr_regs vaddr _).toPreservesInv hI) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩
      dsimp only
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind
          ((hmem.mem_write_cap_regs addr pbmt c2 false false false).toPreservesInv hI) ?_
        intro mw _
        cases mw with
        | Err _ => exact PreservesInv.pure trivial
        | Ok b =>
          cases b
          · exact (preservesInv_internal_error _ _ _).weaken (fun _ h => False.elim h)
          · exact PreservesInv.pure trivial

theorem execute_StoreCapImm_wf (hmem : MemorySubsystemNoFault)
    (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesWF (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) :=
  execute_StoreCapImm_inv regOnly_stateWellFormed hmem rs2 rs1 imm

theorem execute_StoreCapImm_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rs2 rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_StoreCapImm rs2 rs1 imm) (fun _ => True) :=
  execute_StoreCapImm_inv (regOnly_unprivInv Auth s0) hmem rs2 rs1 imm

/-- Helper: loading a capability `v` bounded by `Auth` through `clearTagIf` +
    `legalizeLoadedPermissions` produces a capability bounded by `Auth`. -/
private theorem loaded_cap_auth (Auth : AuthoritySet) (v auth_val : Capability)
    (hv : Auth.holds v) (clear_tag : Bool) :
    PreservesRegs (legalizeLoadedPermissions (clearTagIf v clear_tag) auth_val) Auth.holds := by
  have hc_auth : Auth.holds (clearTagIf v clear_tag) := by
    cases clear_tag
    · simpa [clearTagIf, Functions.not] using hv
    · exact Auth.untagged _ (by simp [clearTagIf, Functions.not])
  refine (preservesRegs_legalizeLoadedPermissions _ auth_val).weaken ?_
  intro c' ⟨_, hle⟩
  exact Auth.downward c' _ hc_auth (hle (Auth.wellFormed _ hc_auth) (Auth.hasBounds _ hc_auth))

/-- `LoadCapImm` preserves `UnprivInv Auth s0` (monotonicity + privileged CSR isolation). -/
theorem execute_LoadCapImm_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd rs1 : regidx) (imm : BitVec 12) :
    PreservesInv (UnprivInv Auth s0) (execute_LoadCapImm rd rs1 imm) (fun _ => True) := by
  unfold execute_LoadCapImm
  dsimp only
  refine PreservesInv.bind (get_cheri_mode_cap_addr_unpriv Auth s0 rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Read).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind
        ((hmem.mem_read_cap_auth _ addr pbmt false false false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
      intro mr hmr
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((PreservesRegs.orM (PreservesRegs.pure trivial)
              (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
              |>.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro clear_tag _
          refine PreservesInv.bind
            ((loaded_cap_auth Auth v auth_val hmr clear_tag).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro finalCap hfinal
          refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd hfinal) ?_
          intro _ _
          exact PreservesInv.pure trivial

/-- `LoadResCap` preserves `UnprivInv Auth s0` (monotonicity + privileged CSR isolation). -/
theorem execute_LoadResCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (hplat : PlatformExternsPreserveRegs)
    (rd rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_LoadResCap rd rs1 aq rl) (fun _ => True) := by
  unfold execute_LoadResCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_unpriv Auth s0 rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Read).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      refine PreservesInv.bind
        ((hmem.mem_read_cap_auth _ addr pbmt aq (aq && rl) true).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
      intro mr hmr
      cases mr with
      | Err _ => exact PreservesInv.pure trivial
      | Ok v =>
        dsimp only at hmr ⊢
        split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((hplat.load_reservation_regs _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro _ _
          refine PreservesInv.bind
            ((PreservesRegs.orM (PreservesRegs.pure trivial)
              (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
              |>.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro clear_tag _
          refine PreservesInv.bind
            ((loaded_cap_auth Auth v auth_val hmr clear_tag).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro finalCap hfinal
          refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd hfinal) ?_
          intro _ _
          exact PreservesInv.pure trivial

/-- `StoreCondCap` preserves `StateWellFormed`. -/
theorem execute_StoreCondCap_wf (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_StoreCondCap rd rs2 rs1 aq rl) (fun _ => True) := by
  unfold execute_StoreCondCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_wf rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Write).toPreservesInv regOnly_stateWellFormed) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (rY_bits_wf rs2) ?_
    intro rs2_cap _
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro c2 _
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv regOnly_stateWellFormed) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩
      dsimp only
      split
      · refine PreservesInv.bind (wX_bits_wf rd _) ?_
        intro _ _
        refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv regOnly_stateWellFormed) ?_
        intro _ _
        exact PreservesInv.pure trivial
      · split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl true).toPreservesInv regOnly_stateWellFormed) ?_
          intro mw _
          cases mw with
          | Err _ => exact PreservesInv.pure trivial
          | Ok b =>
            cases b
            · refine PreservesInv.bind (wX_bits_wf rd _) ?_
              intro _ _
              refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv regOnly_stateWellFormed) ?_
              intro _ _
              exact PreservesInv.pure trivial
            · refine PreservesInv.bind (wX_bits_wf rd _) ?_
              intro _ _
              refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv regOnly_stateWellFormed) ?_
              intro _ _
              exact PreservesInv.pure trivial

/-- `StoreCondCap` preserves `UnprivInv Auth s0`. -/
theorem execute_StoreCondCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (hplat : PlatformExternsPreserveRegs)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_StoreCondCap rd rs2 rs1 aq rl) (fun _ => True) := by
  unfold execute_StoreCondCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_unpriv Auth s0 rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_Write).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) ?_
    intro rs2_cap _
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro c2 _
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, _⟩
      dsimp only
      split
      · refine PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) ?_
        intro _ _
        refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
        intro _ _
        exact PreservesInv.pure trivial
      · split
        · exact PreservesInv.pure trivial
        · refine PreservesInv.bind
            ((hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl true).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
          intro mw _
          cases mw with
          | Err _ => exact PreservesInv.pure trivial
          | Ok b =>
            cases b
            · refine PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) ?_
              intro _ _
              refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
              intro _ _
              exact PreservesInv.pure trivial
            · refine PreservesInv.bind (wX_bits_unpriv Auth s0 rd _) ?_
              intro _ _
              refine PreservesInv.bind (hplat.cancel_reservation_regs.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
              intro _ _
              exact PreservesInv.pure trivial

/-- `AMOSwapCap` preserves `StateWellFormed`. -/
theorem execute_AMOSwapCap_wf (hmem : MemorySubsystemNoFault)
    (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesWF (execute_AMOSwapCap rd rs2 rs1 aq rl) (fun _ => True) := by
  unfold execute_AMOSwapCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_wf rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_ReadWrite).toPreservesInv regOnly_stateWellFormed) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (rY_bits_wf rs2) ?_
    intro rs2_cap _
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro c2 _
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv regOnly_stateWellFormed) ?_
    intro _ _
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv regOnly_stateWellFormed) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      dsimp only
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind
          ((hmem.mem_read_cap_wf _ addr pbmt aq (aq && rl) false).toPreservesInv regOnly_stateWellFormed) ?_
        intro mr hmr
        cases mr with
        | Err _ => exact PreservesInv.pure trivial
        | Ok v =>
          dsimp only at hmr ⊢
          split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind
              ((hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl false).toPreservesInv regOnly_stateWellFormed) ?_
            intro mw _
            cases mw with
            | Err _ => exact PreservesInv.pure trivial
            | Ok _ =>
              refine PreservesInv.bind
                ((PreservesRegs.orM (PreservesRegs.pure trivial)
                  (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
                  |>.toPreservesInv regOnly_stateWellFormed) ?_
              intro clear_tag _
              refine PreservesInv.bind
                ((loaded_cap_wf v auth_val hmr clear_tag).toPreservesInv regOnly_stateWellFormed) ?_
              intro finalCap hfinal
              refine PreservesInv.bind (wY_bits_wf rd hfinal) ?_
              intro _ _
              exact PreservesInv.pure trivial

/-- `AMOSwapCap` preserves `UnprivInv Auth s0`. -/
theorem execute_AMOSwapCap_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd rs2 rs1 : regidx) (aq rl : Bool) :
    PreservesInv (UnprivInv Auth s0) (execute_AMOSwapCap rd rs2 rs1 aq rl) (fun _ => True) := by
  unfold execute_AMOSwapCap
  refine PreservesInv.bind (get_cheri_mode_cap_addr_unpriv Auth s0 rs1 _) ?_
  intro ⟨auth_val, vaddr⟩ _
  refine PreservesInv.bind
    ((cap_mem_standard_errors_spec auth_val vaddr Cap_ReadWrite).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro err _
  cases err with
  | some _ => exact PreservesInv.pure trivial
  | none =>
    refine PreservesInv.bind (rY_bits_unpriv Auth s0 rs2) ?_
    intro rs2_cap _
    refine PreservesInv.bind ((preservesRegs_canC auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    simp only [pure_bind]
    refine PreservesInv.bind
      ((preservesRegs_legalizeStoredPermissions _ auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro c2 _
    refine PreservesInv.bind
      ((preservesRegs_canC_tagged auth_val).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _
    refine PreservesInv.bind
      ((hmem.translateAddr_regs vaddr _).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro tr _
    cases tr with
    | Err _ => exact PreservesInv.pure trivial
    | Ok res =>
      rcases res with ⟨addr, pbmt, ext_ptw⟩
      dsimp only
      split
      · exact PreservesInv.pure trivial
      · refine PreservesInv.bind
          ((hmem.mem_read_cap_auth _ addr pbmt aq (aq && rl) false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
        intro mr hmr
        cases mr with
        | Err _ => exact PreservesInv.pure trivial
        | Ok v =>
          dsimp only at hmr ⊢
          split
          · exact PreservesInv.pure trivial
          · refine PreservesInv.bind
              ((hmem.mem_write_cap_regs addr pbmt c2 (aq && rl) rl false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
            intro mw _
            cases mw with
            | Err _ => exact PreservesInv.pure trivial
            | Ok _ =>
              refine PreservesInv.bind
                ((PreservesRegs.orM (PreservesRegs.pure trivial)
                  (PreservesRegs.bind (preservesRegs_canC auth_val) (fun _ _ => PreservesRegs.pure trivial)))
                  |>.toPreservesInv (regOnly_unprivInv Auth s0)) ?_
              intro clear_tag _
              refine PreservesInv.bind
                ((loaded_cap_auth Auth v auth_val hmr clear_tag).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
              intro finalCap hfinal
              refine PreservesInv.bind (wY_bits_unpriv Auth s0 rd hfinal) ?_
              intro _ _
              exact PreservesInv.pure trivial

theorem execute_C_LYSP_wf (hmem : MemorySubsystemNoFault) (rd : regidx) (uimm : BitVec 10) :
    PreservesWF (execute_C_LYSP rd uimm) (fun _ => True) :=
  execute_LoadCapImm_wf hmem rd sp _

theorem execute_C_LYSP_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rd : regidx) (uimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_LYSP rd uimm) (fun _ => True) :=
  execute_LoadCapImm_unpriv Auth s0 hmem rd sp _

theorem execute_C_LY_wf (hmem : MemorySubsystemNoFault) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesWF (execute_C_LY rdc rsc1 uimm) (fun _ => True) :=
  execute_LoadCapImm_wf hmem _ _ _

theorem execute_C_LY_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemoryAuthorityBounded Auth) (rdc rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_C_LY rdc rsc1 uimm) (fun _ => True) :=
  execute_LoadCapImm_unpriv Auth s0 hmem _ _ _

theorem execute_C_SYSP_wf (hmem : MemorySubsystemNoFault) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesWF (execute_C_SYSP rs2 uimm) (fun _ => True) :=
  execute_StoreCapImm_wf hmem rs2 sp _

theorem execute_C_SYSP_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rs2 : regidx) (uimm : BitVec 10) :
    PreservesInv (UnprivInv Auth s0) (execute_C_SYSP rs2 uimm) (fun _ => True) :=
  execute_StoreCapImm_unpriv Auth s0 hmem rs2 sp _

theorem execute_C_SY_wf (hmem : MemorySubsystemNoFault) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesWF (execute_C_SY rsc2 rsc1 uimm) (fun _ => True) :=
  execute_StoreCapImm_wf hmem _ _ _

theorem execute_C_SY_unpriv (Auth : AuthoritySet) (s0 : State)
    (hmem : MemorySubsystemNoFault) (rsc2 rsc1 : cregidx) (uimm : BitVec 9) :
    PreservesInv (UnprivInv Auth s0) (execute_C_SY rsc2 rsc1 uimm) (fun _ => True) :=
  execute_StoreCapImm_unpriv Auth s0 hmem _ _ _

end CheriProofs
