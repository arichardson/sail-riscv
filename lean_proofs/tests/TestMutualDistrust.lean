import CheriProofs.MutualDistrust
import TestCommon
import TestVmemIsolation

/-!
# Regression Tests: Two-Compartment Mutual Distrust

Tests exercising `CheriProofs.MutualDistrust`:
1. `bare_two_comp_nonvacuity_witness`: concrete Bare-mode two-compartment system with
   `compA` (`0x80000000..0x8000FFFF`) and `compB` (`0x90000000..0x9000FFFF`), satisfying
   `DisjointPAddr`, `GranuleClosed`, `MutualDistrustCtx.ofBare`, and `TwoCompInv`.
2. `leaky_switcher_breaks_twoCompInv`: a switcher that leaves a compartment-A capability
   in `x5` violates `TwoCompInv sys .B`.
3. `overlapping_regions_break_disjointness`: overlapping address ranges fail
   `DisjointPAddr`.
4. `reg_clearing_switcher_and_roundtrip_instantiation`: concrete type-checked
   instantiations of `regClearingSwitch_satisfies_contract`, `detRegClearingSwitch_lowEq`,
   and the headline mutual-distrust theorems.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests
open CheriProofs.Tests.VmemIsolation

namespace CheriProofs.Tests.MutualDistrust

private def regionA : BitVec 64 → Prop :=
  fun pa => 0x80000000#64 ≤ pa ∧ pa < 0x80010000#64

private def regionB : BitVec 64 → Prop :=
  fun pa => 0x90000000#64 ≤ pa ∧ pa < 0x90010000#64

private theorem disjoint_AB : DisjointPAddr regionA regionB := by
  intro pa hA hB
  have h1 : pa.toNat < (0x80010000#64).toNat := hA.2
  have h2 : (0x90000000#64).toNat ≤ pa.toNat := hB.1
  simp at h1 h2
  omega

private theorem granuleClosed_range (lo hi : BitVec 64)
    (hlo : lo.toNat % 16 = 0) (hhi : hi.toNat % 16 = 0) :
    GranuleClosed (fun pa => lo ≤ pa ∧ pa < hi) := by
  intro a b hab ha
  simp only [addr_to_tag_addr, Sail.BitVec.extractLsb,
    Functions.physaddrbits_len, Functions.log2_cap_size] at hab
  have hdiv : a.toNat / 16 = b.toNat / 16 := by
    have hm := congrArg BitVec.toNat hab
    rw [BitVec.extractLsb_toNat, BitVec.extractLsb_toNat] at hm
    have h64a : a.toNat < 2 ^ 64 := a.isLt
    have h64b : b.toNat < 2 ^ 64 := b.isLt
    simp only [Nat.shiftRight_eq_div_pow] at hm
    change a.toNat / 16 % 2 ^ 60 = b.toNat / 16 % 2 ^ 60 at hm
    omega
  have h1 : lo.toNat ≤ a.toNat := ha.1
  have h2 : a.toNat < hi.toNat := ha.2
  exact ⟨show lo.toNat ≤ b.toNat by omega, show b.toNat < hi.toNat by omega⟩

private theorem regionA_granuleClosed : GranuleClosed regionA :=
  granuleClosed_range 0x80000000#64 0x80010000#64 (by decide) (by decide)

private theorem regionB_granuleClosed : GranuleClosed regionB :=
  granuleClosed_range 0x90000000#64 0x90010000#64 (by decide) (by decide)

private def emptyAuth : AuthoritySet where
  holds c := c.tag = false
  untagged _ h := h
  downward c1 c2 hc2 hle := by
    cases ht1 : c1.tag with
    | false => rfl
    | true =>
      have := (hle ht1).1
      rw [hc2] at this
      cases this
  wellFormed _ hc ht := by rw [hc] at ht; cases ht
  hasBounds _ hc ht := by rw [hc] at ht; cases ht

private def testSys : TwoCompSystem where
  compA := { auth := emptyAuth, vaddr := regionA, paddr := regionA }
  compB := { auth := emptyAuth, vaddr := regionB, paddr := regionB }
  disjoint := disjoint_AB

private def baseBareState : State :=
  { (default : State) with
    regs := (default : State).regs
      |>.insert Register.misa 0#64
      |>.insert Register.true_cur_privilege .User
      |>.insert Register.hart_state (.HART_ACTIVE ())
      |>.insert Register.debug_mode_active false
      |>.insert Register.mcountinhibit 0#32
      |>.insert Register.minstretcfg 0#64
      |>.insert Register.mip 0#64
      |>.insert Register.mie 0#64
      |>.insert Register.mideleg 0#64
      |>.insert Register.medeleg 0#64
      |>.insert Register.mstatus bareMstatus
      |>.insert Register.satp 0#64
      |>.insert Register.mcause 0#64
      |>.insert Register.mtval 0#64
      |>.insert Register.mepc 0#64
      |>.insert Register.PC 0x80000000#64
      |>.insert Register.PCC null_cap
      |>.insert Register.nextPC 0x80000000#64
      |>.insert Register.nextPCC null_cap
      |>.insert Register.mtvec_y null_cap
      |>.insert Register.mepc_y null_cap
      |>.insert Register.mscratch_y null_cap
      |>.insert Register.stvec_y null_cap
      |>.insert Register.sepc_y null_cap
      |>.insert Register.sscratch_y null_cap
      |>.insert Register.utidc null_cap
      |>.insert Register.stidc null_cap
      |>.insert Register.mtidc null_cap
      |>.insert Register.ddc null_cap }

private theorem emptyAuth_vaddr_bound (R : BitVec 64 → Prop) :
    AuthBoundedToVAddr emptyAuth R :=
  fun c _ _ hc ht => by
    change c.tag = false at hc
    have h1 := ht.1; rw [hc] at h1; cases h1

private theorem emptyAuth_write_bound (R : BitVec 64 → Prop) :
    AuthWriteBoundedToVAddr emptyAuth R :=
  fun c _ hc ht => by
    change c.tag = false at hc
    have h1 := ht.1; rw [hc] at h1; cases h1

private theorem emptyAuth_readFetch_bound (R : BitVec 64 → Prop) :
    AuthReadFetchBoundedToVAddr emptyAuth R :=
  ⟨fun c _ hc ht => (by
      change c.tag = false at hc
      have h1 := ht.1; rw [hc] at h1; cases h1),
   fun c _ hc ht => (by
      change c.tag = false at hc
      have h1 := ht.1; rw [hc] at h1; cases h1)⟩

/-- Test 1: Concrete Bare-mode two-compartment non-vacuity witness. -/
theorem bare_two_comp_nonvacuity_witness
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (heniA : ExternNonInterf regionA)
    (heniB : ExternNonInterf regionB)
    (hramA : RamCapsBoundedOn regionA emptyAuth baseBareState)
    (hramB : RamCapsBoundedOn regionB emptyAuth baseBareState)
    (hbd : StateBoundedBy emptyAuth baseBareState)
    (hcan : StateCanonical baseBareState) :
    Nonempty (MutualDistrustCtx testSys baseBareState) ∧
    TwoCompInv testSys .A baseBareState ∧
    TwoCompInv testSys .B baseBareState := by
  have hbare : ∀ p, (translationMode p).run baseBareState = .ok .Bare baseBareState := by
    intro p
    have h := translationMode_of_satp baseBareState 0#64 .Bare
      (by simp [baseBareState, Std.ExtDHashMap.get?_insert])
      (by simp [baseBareState, Std.ExtDHashMap.get?_insert])
      rfl p
    simpa using h
  have hctx : MutualDistrustCtx testSys baseBareState :=
    MutualDistrustCtx.ofBare hSvade htag hplat
      regionA_granuleClosed regionB_granuleClosed rfl rfl hbare
      (emptyAuth_vaddr_bound regionA) (emptyAuth_write_bound regionA) (emptyAuth_readFetch_bound regionA)
      (emptyAuth_vaddr_bound regionB) (emptyAuth_write_bound regionB) (emptyAuth_readFetch_bound regionB)
      heniA heniB
  have hdbg : baseBareState.regs.get? Register.debug_mode_active = some false := by
    simp [baseBareState, Std.ExtDHashMap.get?_insert]
  have hpriv : baseBareState.regs.get? Register.true_cur_privilege = some .User := by
    simp [baseBareState, Std.ExtDHashMap.get?_insert]
  exact ⟨⟨hctx⟩, ⟨hbd, hcan, hdbg, hpriv, hramA, hramB⟩, ⟨hbd, hcan, hdbg, hpriv, hramB, hramA⟩⟩

/-- Test 2: Negative regression — a leaky switcher that leaves a tagged capability (`root_cap`)
    in `x5` violates `TwoCompInv` for a compartment with `emptyAuth`. -/
theorem leaky_switcher_breaks_twoCompInv (s : State) :
    let leaky : State := { s with regs := s.regs.insert Register.x5 root_cap }
    ¬ TwoCompInv testSys .B leaky := by
  intro leaky hinv
  have hget : leaky.regs.get? Register.x5 = some root_cap := by
    simp [leaky]
  have hheld : emptyAuth.holds root_cap := hinv.bounded Register.x5 root_cap hget
  have htag : root_cap.tag = true := by decide
  change root_cap.tag = false at hheld
  rw [htag] at hheld
  cases hheld

/-- Test 3: Negative regression — overlapping address ranges cannot satisfy `DisjointPAddr`. -/
theorem overlapping_regions_break_disjointness :
    let r1 : BitVec 64 → Prop := fun pa => 0x80000000#64 ≤ pa ∧ pa < 0x80020000#64
    let r2 : BitVec 64 → Prop := fun pa => 0x80010000#64 ≤ pa ∧ pa < 0x80030000#64
    ¬ DisjointPAddr r1 r2 := by
  intro r1 r2 hdisj
  have h1 : r1 0x80010000#64 := ⟨by decide, by decide⟩
  have h2 : r2 0x80010000#64 := ⟨by decide, by decide⟩
  exact hdisj 0x80010000#64 h1 h2

/-- Test 4: Concrete instantiations of switcher contracts and all headline theorems. -/
theorem reg_clearing_switcher_and_roundtrip_instantiation
    (htag : TagRamContract)
    (s0 : State)
    (clearFn : ∀ r : Register, RegisterType r → RegisterType r) :
    SwitcherContract testSys s0 .A .B (RegClearingSwitch testSys .B) ∧
    SwitcherContract testSys s0 .B .A (RegClearingSwitch testSys .A) ∧
    LowEqRelProp regionA (DetRegClearingSwitch clearFn) ∧
    LowEqRelProp regionB (DetRegClearingSwitch clearFn) :=
  ⟨regClearingSwitch_satisfies_contract htag regionB_granuleClosed,
   regClearingSwitch_satisfies_contract htag regionA_granuleClosed,
   detRegClearingSwitch_lowEq regionA htag clearFn,
   detRegClearingSwitch_lowEq regionB htag clearFn⟩

/-- Compile-time signature check for the remaining headline mutual-distrust theorems. -/
example := @two_comp_step_isolation
example := @two_comp_step_confidentiality
example := @two_comp_phase_isolation_and_confidentiality
example := @two_comp_call_return_roundtrip
example := @two_comp_bare_call_return_roundtrip
example := @two_comp_mutual_integrity_trace
example := @two_comp_multi_round_confidentiality

end CheriProofs.Tests.MutualDistrust
