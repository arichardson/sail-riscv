/-
  Negative Test: `TestTvecBugRejected`
  ====================================
  Verifies Lean rejects the `set_mtvec_y_preserves_validTvec` proof when
  `set_mtvec_y` omits `tvec_y_vector_range_check`.

  This file MUST FAIL to typecheck (`lake env lean tests/negative/TestTvecBugRejected.lean`
  must exit non-zero). Executed by `tests/test_bug_detection.sh`.
-/

import CheriProofs.TrapAndXret

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

/-- **Injected Bug (`set_mtvec_y`)**: omits `tvec_y_vector_range_check` before
    writing `Register.mtvec_y`, allowing a vectored `mtvec_y` whose bounds shift
    across `base + (13 <<< 2)`. -/
def set_mtvec_y_buggy_no_range_check (value : Capability) : SailM Unit := do
  let old ← readReg Register.mtvec_y
  let v' ← convertInvalidAddrCap value
  let cm ← setCapAddrChecked v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false
  writeReg Register.mtvec_y cm

-- Mirrors `set_mtvec_y_preserves_validTvec`: Lean rejects the proof because
-- `set_mtvec_y_buggy_no_range_check` writes `cm` directly instead of passing it
-- through `tvec_y_vector_range_check`.
theorem should_fail_buggy_set_mtvec_y_no_range_check (value : Capability) (s s' : State)
    (hcan : CapCanonical value) (hvt : ValidTvec s)
    (hrun : (set_mtvec_y_buggy_no_range_check value).run s = .ok () s') :
    ValidTvec s' := by
  unfold set_mtvec_y_buggy_no_range_check at hrun
  sail_step hrun => old, s1, h1; obtain ⟨_, hs1⟩ := readReg_ok_elim h1; rw [hs1] at hrun
  sail_step hrun => v', s2, h2
  obtain ⟨hs2, ⟨_, _, _, _, _, hcan_v', _⟩, _⟩ := pureSail_convertInvalidAddrCap value s v' s2 h2
  rw [hs2] at hrun
  sail_step hrun => cm, s3, h3
  have hbm_cm := (pureSail_setCapAddrChecked_bounds_ok v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3).2.1
  obtain ⟨hs3, ⟨_, _, _, hseal_cm, hcan_cm⟩, _⟩ :=
    pureSail_setCapAddrChecked v' (legalize_tvec (Mk_Mtvec old.address) v'.address) false s cm s3 h3
  rw [hs3] at hrun
  have hE : cm.tag = true → cm.E ≥ 0 := fun ht => by
    have hbm := hbm_cm ht
    cases hie : cm.internal_exponent with
    | false =>
      have hc := hcan_cm (hcan_v' hcan)
      unfold CapCanonical at hc; rw [hie] at hc; rw [hc.1]; decide
    | true =>
      unfold boundsMalformed at hbm; rw [hie] at hbm
      simp only [Bool.true_and, Bool.or_eq_false_iff] at hbm
      exact Int.not_lt.mp (of_decide_eq_false (show decide (cm.E < 0) = false from hbm.2.1))
  have hvt' : ValidTvecCap cm :=
    tvec_y_vector_range_check_validTvecCap cm cm s s' (hseal_cm rfl) hE hrun
  rw [writeReg_ok_elim hrun]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · simp only [Std.ExtDHashMap.get?_insert_self, Option.some.injEq] at hv
    exact hv ▸ hvt'
  · have hne : (Register.mtvec_y == Register.stvec_y) = false := rfl
    rw [Std.ExtDHashMap.get?_insert] at hv
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hv
    exact hvt.stvec v hv
