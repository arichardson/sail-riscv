import CheriProofs.Core.Compression

/-!
# Regression Tests: Capability Bounds Compression & `YAMASK`

Concrete bug injections verifying that `setCapBounds_contains_requested_range`,
`setCapBounds_exact_iff_bounds_eq`, and `execute_YAMASK_spec` catch real bugs in
bounds rounding, exactness reporting, and alignment mask calculation.
-/

open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests.Compression

/-- Concrete counterexample input: `base = 0`, `len = 2^12 + 1 = 4097` (`s = 3`, alignment = 8).
    With `setCapBounds`, `top = 4097` rounds up to `4104` and `exact = false`. -/
private def unalignedBase : BitVec 64 := 0#64
private def unalignedLen  : BitVec 64 := 4097#64
private def unalignedTop  : BitVec 65 := 4097#65

/-- Bug injection 1: a buggy `setCapBounds` that floors `top` (losing the last partial granule)
    violates `setCapBounds_contains_requested_range`. -/
private def buggy_setCapBounds_floor_top (cap : Capability) (base : BitVec 64) (top : BitVec 65) :
    Bool × Capability :=
  let flooredTop : BitVec 65 := top &&& ~~~7#65
  setCapBounds cap base flooredTop

theorem buggy_setCapBounds_floor_top_caught :
    ∃ cap base top b' t',
      base.toNat ≤ top.toNat ∧
      capIsMalformed (buggy_setCapBounds_floor_top cap base top).2 = false ∧
      capBounds (buggy_setCapBounds_floor_top cap base top).2 = some (b', t') ∧
      ¬ (b' ≤ base.toNat ∧ top.toNat ≤ t') := by
  refine ⟨root_cap, unalignedBase, unalignedTop, 0, 4096, by decide, ?_, ?_, by decide⟩
  · decide
  · decide

/-- Bug injection 2: a buggy `setCapBounds` that always reports `exact = true` violates
    `setCapBounds_exact_iff_bounds_eq` on unaligned lengths. -/
private def buggy_setCapBounds_always_exact (cap : Capability) (base : BitVec 64) (top : BitVec 65) :
    Bool × Capability :=
  (true, (setCapBounds cap base top).2)

theorem buggy_setCapBounds_always_exact_caught :
    ∃ cap base top b' t',
      base.toNat ≤ top.toNat ∧
      capIsMalformed (buggy_setCapBounds_always_exact cap base top).2 = false ∧
      capBounds (buggy_setCapBounds_always_exact cap base top).2 = some (b', t') ∧
      ¬ ((buggy_setCapBounds_always_exact cap base top).1 = true ↔
          (b' = base.toNat ∧ t' = top.toNat)) := by
  refine ⟨root_cap, unalignedBase, unalignedTop, 0, 4104, by decide, ?_, ?_, by decide⟩
  · decide
  · decide

/-- Bug injection 3: a buggy `YAMASK` alignment mask returning `allOnes 64` (claiming 1-byte
    alignment for all lengths) violates `getRepresentableAlignmentMask_spec` / `execute_YAMASK_spec`. -/
private def buggy_alignment_mask (_len : BitVec 64) : BitVec 64 :=
  BitVec.allOnes 64

theorem buggy_alignment_mask_all_ones_caught :
    ∃ cap base len,
      let m := buggy_alignment_mask len
      base &&& m = base ∧
      len &&& m = len ∧
      base.toNat + len.toNat ≤ 2 ^ 64 ∧
      (setCapBounds cap base ((0#1 +++ base) + (0#1 +++ len))).1 ≠ true := by
  refine ⟨root_cap, unalignedBase, unalignedLen, ?_, ?_, by decide, ?_⟩
  · decide
  · decide
  · decide

end CheriProofs.Tests.Compression
