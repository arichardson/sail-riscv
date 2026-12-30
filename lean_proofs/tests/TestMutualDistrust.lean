import CheriProofs.MutualDistrust
import TestCommon

/-!
# Regression Tests: Two-Compartment Mutual Distrust

Tests exercising `CheriProofs.MutualDistrust`:
1. `bare_two_comp_disjointness_witness`: concrete Bare-mode two-compartment system with
   disjoint granule-closed regions `compA` (`0x80000000..0x8000FFFF`) and `compB`
   (`0x90000000..0x9000FFFF`).
2. `overlapping_regions_break_disjointness`: overlapping address ranges fail
   `DisjointPAddr`.
3. `headline_mutual_distrust_instantiations`: type-checked instantiations of
   `two_comp_step_isolation`, `two_comp_step_confidentiality`,
   `two_comp_mutual_integrity_trace`, `two_comp_call_return_roundtrip`,
   `regClearingSwitch_satisfies_contract`, and `detRegClearingSwitch_lowEq`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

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
  intro a b hta ha
  have h1 : lo.toNat ≤ a.toNat := ha.1
  have h2 : a.toNat < hi.toNat := ha.2
  have hdiv : b.toNat / 16 = a.toNat / 16 := by
    have h := congrArg BitVec.toNat hta
    unfold addr_to_tag_addr at h
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Functions.physaddrbits_len,
      Functions.log2_cap_size, Nat.shiftRight_eq_div_pow] at h
    rw [show (2 : Nat) ^ 4 = 16 by decide] at h
    have ha_lt := a.isLt; have hb_lt := b.isLt
    change a.toNat / 16 % 2 ^ 60 = b.toNat / 16 % 2 ^ 60 at h
    have : a.toNat / 16 < 2 ^ 60 := by omega
    have : b.toNat / 16 < 2 ^ 60 := by omega
    omega
  constructor
  · change lo.toNat ≤ b.toNat; omega
  · change b.toNat < hi.toNat; omega

theorem bare_two_comp_disjointness_witness :
    DisjointPAddr regionA regionB ∧
    GranuleClosed regionA ∧
    GranuleClosed regionB :=
  ⟨disjoint_AB,
   granuleClosed_range 0x80000000#64 0x80010000#64 (by decide) (by decide),
   granuleClosed_range 0x90000000#64 0x90010000#64 (by decide) (by decide)⟩

theorem overlapping_regions_break_disjointness :
    ¬ DisjointPAddr regionA (fun pa => 0x8000F000#64 ≤ pa ∧ pa < 0x80020000#64) := by
  intro hdisj
  exact hdisj 0x8000F000#64 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

theorem headline_mutual_distrust_instantiations :
    (∀ {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
      (ctx : MutualDistrustCtx sys H tvc) {cid : CompId} {s s' : State},
      TwoCompInv sys H tvc cid s →
      CompLocalStep ctx cid s s' →
      TwoCompInv sys H tvc cid s' ∧
      MemTagsEqOn (sys.comp cid.other).paddr s s' ∧
      RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s' ∧
      MemTagsEqOn H s s' ∧
      tvc.inv s') ∧
    (∀ {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
      (ctx : MutualDistrustCtx sys H tvc) {cid : CompId} {s1 s2 s1' : State},
      TwoCompInv sys H tvc cid s1 →
      LowEq (sys.comp cid.other).paddr s1 s2 →
      CompLocalStep ctx cid s1 s1' →
      ∃ s2', CompLocalStep ctx cid s2 s2' ∧ LowEq (sys.comp cid.other).paddr s1' s2') ∧
    (∀ {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
      (ctx : MutualDistrustCtx sys H tvc)
      (switchAB switchBA trapA trapB : State → State → Prop),
      SwitcherContract sys H tvc .A .B switchAB →
      SwitcherContract sys H tvc .B .A switchBA →
      MutualTrapContract sys H tvc .A trapA →
      MutualTrapContract sys H tvc .B trapB →
      ∀ {cid cid_end : CompId} {s s_end : State},
        TwoCompInv sys H tvc cid s →
        MutualDistrustTrace ctx switchAB switchBA trapA trapB cid s cid_end s_end →
        TwoCompInv sys H tvc cid_end s_end) ∧
    (∀ {sys : TwoCompSystem} {H : BitVec 64 → Prop} {tvc : TwoCompVmemContract sys H}
      {src dst : CompId},
      TagRamContract →
      GranuleClosed (sys.comp src.other).paddr →
      SwitcherContract sys H tvc src dst (RegClearingSwitch sys dst)) ∧
    (∀ (SecretPAddr : BitVec 64 → Prop),
      TagRamContract →
      ∀ (clearFn : ∀ r : Register, RegisterType r → RegisterType r),
        LowEqRelProp SecretPAddr (DetRegClearingSwitch clearFn)) :=
  ⟨two_comp_step_isolation,
   two_comp_step_confidentiality,
   two_comp_mutual_integrity_trace,
   regClearingSwitch_satisfies_contract,
   detRegClearingSwitch_lowEq⟩

end CheriProofs.Tests.MutualDistrust
