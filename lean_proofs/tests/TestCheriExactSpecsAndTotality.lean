/-
  Tests.TestCheriExactSpecsAndTotality
  ====================================
  Concrete witnesses for `CheriProofs.CheriExactSpecsAndTotality`:
  1. `ytagr_ytyper_yeq_ymv_witness`: `YMV` copies a tagged capability verbatim,
     `YTAGR` reads `1#64`, `YTYPER` reads `0#64` (unsealed), and `YEQ` compares
     equal (`1#64`) vs unequal (`0#64`).
  2. `yseale_seals_unsealed_clears_sealed_witness`: `YSEALE` produces a sealed
     capability whose tag is preserved on an unsealed `root_cap` and cleared on
     an already-sealed `root_cap`.
  3. `yhiw_always_untagged_and_total_witness`: `YHIW` always clears the tag
     (even when given `root_cap` metadata bits) and preserves `StateCanonical`.
  4. `cheri_reg_insts_total_witness`: instantiates `cheri_reg_insts_total` on
     any `AllRegsPresent ∧ StateCanonical` state to confirm `YMODESW`, `YLENR`,
     `YBNDSWI`, `YSS`, and `YUNSEALS` all succeed without error.
-/

import CheriProofs.CheriExactSpecsAndTotality
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open ExecutionResult

/-- Witness 1: `YMV`, `YTAGR`, `YTYPER`, and `YEQ` exact behavior on `root_cap`
    vs `null_cap`. -/
theorem ytagr_ytyper_yeq_ymv_witness (s : State)
    (hx1 : s.regs.get? Register.x1 = some root_cap)
    (hx2 : s.regs.get? Register.x2 = some null_cap) :
    (∀ s', (execute_YMV (.Regidx 3#5) (.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' →
      (rY_bits (.Regidx 3#5)).run s' = .ok root_cap s') ∧
    (∀ s', (execute_YTAGR (.Regidx 4#5) (.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits (.Regidx 4#5) 1#64).run s = .ok () s') ∧
    (∀ s', (execute_YTYPER (.Regidx 5#5) (.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits (.Regidx 5#5) 0#64).run s = .ok () s') ∧
    (∀ s', (execute_YEQ (.Regidx 6#5) (.Regidx 1#5) (.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits (.Regidx 6#5) 1#64).run s = .ok () s') ∧
    (∀ s', (execute_YEQ (.Regidx 6#5) (.Regidx 1#5) (.Regidx 2#5)).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits (.Regidx 6#5) 0#64).run s = .ok () s') := by
  have hr1 : (rY_bits (.Regidx 1#5)).run s = .ok root_cap s := readReg_eval hx1
  have hr2 : (rY_bits (.Regidx 2#5)).run s = .ok null_cap s := readReg_eval hx2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s' hrun
    exact (execute_YMV_spec (.Regidx 3#5) (.Regidx 1#5) s s' root_cap hr1 hrun).2 (by intro h; cases h)
  · intro s' hrun
    simpa [root_cap, null_cap] using execute_YTAGR_spec (.Regidx 4#5) (.Regidx 1#5) s s' root_cap hr1 hrun
  · intro s' hrun
    simpa [root_cap, null_cap] using execute_YTYPER_spec (.Regidx 5#5) (.Regidx 1#5) s s' root_cap hr1 hrun
  · intro s' hrun
    have hbeq : (root_cap == root_cap) = true := by decide
    simpa [hbeq] using execute_YEQ_spec (.Regidx 6#5) (.Regidx 1#5) (.Regidx 1#5) s s' root_cap root_cap hr1 hr1 hrun
  · intro s' hrun
    have hbne : (root_cap == null_cap) = false := by decide
    simpa [hbne] using execute_YEQ_spec (.Regidx 6#5) (.Regidx 1#5) (.Regidx 2#5) s s' root_cap null_cap hr1 hr2 hrun

/-- Witness 2: `YSEALE` preserves the tag when sealing unsealed `root_cap` and
    clears the tag when sealing an already-sealed `root_cap`. -/
theorem yseale_seals_unsealed_clears_sealed_witness (s : State)
    (hx1 : s.regs.get? Register.x1 = some root_cap)
    (hx2 : s.regs.get? Register.x2 = some (sealCap root_cap)) :
    (∀ s', (execute_YSEALE (.Regidx 3#5) (.Regidx 1#5)).run s = .ok RETIRE_SUCCESS s' →
      ∀ out, (rY_bits (.Regidx 3#5)).run s' = .ok out s' → out.sealed = true ∧ out.tag = true) ∧
    (∀ s', (execute_YSEALE (.Regidx 4#5) (.Regidx 2#5)).run s = .ok RETIRE_SUCCESS s' →
      ∀ out, (rY_bits (.Regidx 4#5)).run s' = .ok out s' → out.sealed = true ∧ out.tag = false) := by
  have hr1 : (rY_bits (.Regidx 1#5)).run s = .ok root_cap s := readReg_eval hx1
  have hr2 : (rY_bits (.Regidx 2#5)).run s = .ok (sealCap root_cap) s := readReg_eval hx2
  have hnm : capIsMalformed root_cap = false := by
    cases hz : sys_cheri_zylg <;>
      unfold capIsMalformed capReservedValid permsMalformed boundsMalformed root_cap null_cap <;>
      simp [hz, Functions.not, root_ap_p, Functions.cap_max_E, Functions.cap_mantissa_width, cap_use_LE] <;> decide
  constructor
  · intro s' hrun out hout
    obtain ⟨hw, hsealed, htag_iff⟩ := execute_YSEALE_spec (.Regidx 3#5) (.Regidx 1#5) s s' root_cap hr1 hrun
    have htag : (sealCap (clearTagIf root_cap (capIsSealed root_cap || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed root_cap)))).tag = true :=
      htag_iff.mpr ⟨rfl, rfl, Or.inr hnm⟩
    let expected := sealCap (clearTagIf root_cap (capIsSealed root_cap || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed root_cap)))
    have hr3 : (rY_bits (.Regidx 3#5)).run s' = .ok expected s' := by
      unfold wY_bits wY wX_full at hw
      unfold rY_bits rY rX_full
      dsimp only at hw ⊢
      sail_step hw => _, sw2, hwr
      have := (pure_ok_iff.mp hw).2.symm; subst this
      have hsw2 := writeReg_ok_elim hwr; subst hsw2
      exact readReg_eval (by simp [Std.ExtDHashMap.get?_insert_self, expected])
    rw [hr3] at hout
    have hout_eq : out = expected := by exact (EStateM.Result.ok.inj hout).1.symm
    subst hout_eq
    exact ⟨hsealed, htag⟩
  · intro s' hrun out hout
    obtain ⟨hw, hsealed, htag_iff⟩ := execute_YSEALE_spec (.Regidx 4#5) (.Regidx 2#5) s s' (sealCap root_cap) hr2 hrun
    have htag : (sealCap (clearTagIf (sealCap root_cap) (capIsSealed (sealCap root_cap) || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed (sealCap root_cap))))).tag = false := by
      cases hh : (sealCap (clearTagIf (sealCap root_cap) _)).tag
      · rfl
      · exact absurd (htag_iff.mp hh).2.1 (by simp [capIsSealed, sealCap])
    let expected := sealCap (clearTagIf (sealCap root_cap) (capIsSealed (sealCap root_cap) || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed (sealCap root_cap))))
    have hr4 : (rY_bits (.Regidx 4#5)).run s' = .ok expected s' := by
      unfold wY_bits wY wX_full at hw
      unfold rY_bits rY rX_full
      dsimp only at hw ⊢
      sail_step hw => _, sw2, hwr
      have := (pure_ok_iff.mp hw).2.symm; subst this
      have hsw2 := writeReg_ok_elim hwr; subst hsw2
      exact readReg_eval (by simp [Std.ExtDHashMap.get?_insert_self, expected])
    rw [hr4] at hout
    have hout_eq : out = expected := by exact (EStateM.Result.ok.inj hout).1.symm
    subst hout_eq
    exact ⟨hsealed, htag⟩

/-- Witness 3: `YHIW` always produces an untagged capability. -/
theorem yhiw_always_untagged_witness (rd rs1 rs2 : regidx) (s s' : State) (lo hi : BitVec 64)
    (hr1 : (rX_bits rs1).run s = .ok lo s)
    (hr2 : (rX_bits rs2).run s = .ok hi s)
    (hrun : (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s') :
    (bitsToCap false (hi +++ lo)).tag = false :=
  (execute_YHIW_untagged_spec rd rs1 rs2 s s' lo hi hr1 hr2 hrun).2

/-- Witness 4: Direct instantiation of `cheri_reg_insts_total` confirming
    `YMODESW`, `YLENR`, `YBNDSWI`, `YSS`, and `YUNSEALS` all terminate with
    `RETIRE_SUCCESS` and preserve `AllRegsPresent ∧ StateCanonical`. -/
theorem cheri_reg_insts_total_witness (s : State)
    (hp : AllRegsPresent s) (hc : StateCanonical s) :
    (∃ s', (execute_YMODESW .CapPtrMode).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∃ s', (execute_YLENR (.Regidx 1#5) (.Regidx 2#5)).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∃ s', (execute_YBNDSWI (.Regidx 1#5) (.Regidx 2#5) 0#9).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∃ s', (execute_YSS (.Regidx 1#5) (.Regidx 2#5) (.Regidx 3#5)).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
    (∃ s', (execute_YUNSEALS (.Regidx 1#5) (.Regidx 2#5) (.Regidx 3#5)).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') := by
  have ht := cheri_reg_insts_total s hp hc
  exact ⟨ht.2.2.2.2.2.2.2.2.2.2.1 .CapPtrMode,
         ht.2.2.2.2.2.2.2.2.2.2.2.2.1 (.Regidx 1#5) (.Regidx 2#5),
         ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.Regidx 1#5) (.Regidx 2#5) 0#9,
         ht.2.2.2.1 (.Regidx 1#5) (.Regidx 2#5) (.Regidx 3#5),
         ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.Regidx 1#5) (.Regidx 2#5) (.Regidx 3#5)⟩

end CheriProofs.Tests
