/-
  Tests.TestSvaduIntegrity
  ========================
  Positive witnesses and negative counterexamples for `PteAdYdOnlyUpdate32` and
  `PteAdYdOnlyUpdate64` from `CheriProofs.SvaduIntegrity`.
-/

import CheriProofs.SvaduIntegrity

open CheriProofs

namespace CheriProofs.Tests.SvaduIntegrity

/-! ### 1. Positive Witnesses: Valid Svadu A/D/YD Transitions -/

/-- Valid 32-bit leaf PTE transitioning `A` (bit 6) and `D` (bit 7) from `0 → 1`. -/
example : PteAdYdOnlyUpdate32 0x0000_0407#32 (0x0000_0407#32 ||| (1#32 <<< 6) ||| (1#32 <<< 7)) := by
  unfold PteAdYdOnlyUpdate32
  exact ⟨by bv_decide, by bv_decide⟩

/-- Valid 64-bit leaf PTE transitioning `A` (bit 6), `D` (bit 7), and `YD` (bit 58) from `0 → 1`. -/
example :
    PteAdYdOnlyUpdate64 0x0000_0000_0000_0407#64
      (0x0000_0000_0000_0407#64 ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)) := by
  unfold PteAdYdOnlyUpdate64
  exact ⟨by bv_decide, by bv_decide⟩

/-! ### 2. Negative Counterexamples: Forbidden PTE Mutations Rejected -/

/-- Modifying PPN bit 10 is rejected by `PteAdYdOnlyUpdate64`. -/
example : ¬ PteAdYdOnlyUpdate64 0x0000_0000_0000_0007#64 (0x0000_0000_0000_0007#64 ||| (1#64 <<< 10)) := by
  unfold PteAdYdOnlyUpdate64
  intro ⟨h, _⟩
  exact absurd h (by bv_decide)

/-- Setting `R` permission bit 1 is rejected by `PteAdYdOnlyUpdate64`. -/
example : ¬ PteAdYdOnlyUpdate64 0x0000_0000_0000_0001#64 (0x0000_0000_0000_0001#64 ||| (1#64 <<< 1)) := by
  unfold PteAdYdOnlyUpdate64
  intro ⟨h, _⟩
  exact absurd h (by bv_decide)

/-- Modifying `PBMT` bit 61 is rejected by `PteAdYdOnlyUpdate64`. -/
example : ¬ PteAdYdOnlyUpdate64 0x0000_0000_0000_0407#64 (0x0000_0000_0000_0407#64 ||| (1#64 <<< 61)) := by
  unfold PteAdYdOnlyUpdate64
  intro ⟨h, _⟩
  exact absurd h (by bv_decide)

/-- Clearing `A` bit 6 (`1 → 0`) is rejected by `PteAdYdOnlyUpdate64`. -/
example : ¬ PteAdYdOnlyUpdate64 (0x0000_0000_0000_0407#64 ||| (1#64 <<< 6)) 0x0000_0000_0000_0407#64 := by
  unfold PteAdYdOnlyUpdate64
  intro ⟨_, h⟩
  exact absurd h (by bv_decide)

end CheriProofs.Tests.SvaduIntegrity
