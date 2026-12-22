import CheriProofs.StepAndDecode
import CheriProofs.RvyGatingAndExactSpecs
import TestCommon

/-!
# Regression Tests: `try_step` / `run_hart_active` & `ext_decode` Gating

Concrete bug injections verifying that our decode-gating and whole-step theorems catch:
1. A buggy `ext_decode` that ignores `effective_cheri_mode ()` and dispatches
   `encdec_capmode_backwards` in `IntPtrMode` (violating `ext_decode_int_ptr_mode`).
2. A buggy `ext_decode` that forgets the `NOT_CAPMODE` fallback, returning the unreachable
   `NOT_CAPMODE` sentinel which crashes `execute` with `internal_error`.
-/

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace TestStepAndDecode

/-- Concrete 32-bit encoding of `AUIPC x1, 0` (`0x00000097`):
    - In `IntPtrMode`, `encdec_backwards` decodes `UTYPE (0, x1, AUIPC)`.
    - In `CapPtrMode`, `encdec_capmode_backwards` decodes `AUIPC_capmode (0, x1)`. -/
private def auipcEncoding : BitVec 32 := 0x00000097#32

/-- Concrete state in `IntPtrMode` (`misa = 0#64`, `debug_mode_active = false`). -/
private def intModeState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((∅ : Std.ExtDHashMap Register RegisterType).insert Register.misa 0#64).insert
      Register.debug_mode_active false
  { (default : State) with regs := regs }

private theorem intMode_effective_cheri_mode :
    (effective_cheri_mode ()).run intModeState = .ok .IntPtrMode intModeState := by
  have hmisa : intModeState.regs.get? Register.misa = some 0#64 := by
    unfold intModeState
    rw [Std.ExtDHashMap.get?_insert]; simp
  have hdbg : intModeState.regs.get? Register.debug_mode_active = some false :=
    regs_get_insert_self _ _ _
  have hy : (currentlyEnabled extension.Ext_Y).run intModeState = .ok false intModeState := by
    have hspec := currentlyEnabled_Y_spec intModeState 0#64 hmisa
    rw [hspec]
    cases hartSupports extension.Ext_Y <;> rfl
  have hcre : (cheri_registers_enabled ()).run intModeState = .ok false intModeState := by
    unfold cheri_registers_enabled
    rw [esm_bind_ok (readReg_eval hdbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact andM_run_false hy
  unfold effective_cheri_mode
  rw [esm_bind_ok hcre]
  rfl

/-- Bug injection 1: a buggy `ext_decode` that always dispatches `encdec_capmode_backwards`
    even in `IntPtrMode` violates `ext_decode_int_ptr_mode` on `AUIPC x1, 0` (`0x00000097`). -/
private noncomputable def buggy_ext_decode_ignores_mode (bv : BitVec 32) : SailM instruction := do
  match ← encdec_capmode_backwards bv with
  | .Make_instruction_N (.NOT_CAPMODE _) => encdec_backwards bv
  | cap_ast => pure cap_ast

theorem buggy_ext_decode_ignores_mode_caught :
    ∃ bv s,
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s ∧
      (buggy_ext_decode_ignores_mode bv).run s ≠ (encdec_backwards bv).run s := by
  refine ⟨auipcEncoding, intModeState, intMode_effective_cheri_mode, ?_⟩
  have hcap : (encdec_capmode_backwards auipcEncoding).run intModeState =
      .ok (.Make_instruction_A (.AUIPC_capmode (0#20, regidx.Regidx 1#5))) intModeState := rfl
  have hbug : (buggy_ext_decode_ignores_mode auipcEncoding).run intModeState =
      .ok (.Make_instruction_A (.AUIPC_capmode (0#20, regidx.Regidx 1#5))) intModeState := by
    unfold buggy_ext_decode_ignores_mode
    rw [esm_bind_ok hcap]; rfl
  have hstd : (encdec_backwards auipcEncoding).run intModeState =
      .ok (.Make_instruction_U (.UTYPE (0#20, regidx.Regidx 1#5, uop.AUIPC))) intModeState := rfl
  rw [hbug, hstd]
  intro h; cases h

/-- Bug injection 2: a buggy `ext_decode` that forgets the `NOT_CAPMODE` fallback returns
    the unreachable `NOT_CAPMODE` sentinel on `ADDI x0, x0, 0` (`0x00000013`), which
    subsequently crashes `execute` with `internal_error`. -/
private def nopEncoding : BitVec 32 := 0x00000013#32

private def buggy_ext_decode_no_fallback (bv : BitVec 32) : SailM instruction :=
  encdec_capmode_backwards bv

theorem buggy_ext_decode_no_fallback_caught :
    (buggy_ext_decode_no_fallback nopEncoding).run intModeState =
      .ok (.Make_instruction_N (.NOT_CAPMODE nopEncoding)) intModeState ∧
    (∀ r s', (execute_NOT_CAPMODE nopEncoding).run intModeState ≠ .ok r s') :=
  ⟨rfl, fun r s' h => execute_NOT_CAPMODE_unreachable nopEncoding intModeState s' r h⟩

end TestStepAndDecode
