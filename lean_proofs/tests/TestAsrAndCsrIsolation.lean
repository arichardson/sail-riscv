/-
  Tests.TestAsrAndCsrIsolation
  ============================
  Regression tests for Access System Registers (`PCC.ASR`) enforcement,
  privileged CSR isolation, and `mtvec`/`stvec` trap-vector bounds safety.

  Main theorems under test:
    - `CheriProofs.check_CSR_ASR_iff` (`CheriProofs/AsrEnforcement.lean`)
    - `CheriProofs.execute_MRET_without_asr_illegal`,
      `CheriProofs.execute_SRET_without_asr_illegal`,
      `CheriProofs.execute_CSRReg_without_asr_illegal`,
      `CheriProofs.execute_CBO_INVAL_without_asr_illegal`
      (`CheriProofs/AsrEnforcement.lean`)
    - `CheriProofs.prepare_trap_vector_bounded` (`CheriProofs/CsrAndTraps.lean`)

  See also `tests/negative/TestAsrBugRejected.lean` for a negative compile-failure
  test where Lean rejects `execute_MRET_buggy_no_asr_check`.
-/

import TestCommon
import CheriProofs.CsrAndTraps
import CheriProofs.AsrEnforcement

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.AsrAndCsrIsolation

/-! ### 1. Injected Bug — `check_CSR_ASR` Missing `ASR` Check on `utidc` Writes -/

/-- **Injected Bug (`check_CSR_ASR`)**: treats Zstid CSRs (`utidc`/`stidc`/`mtidc`)
    as never requiring `ASR` even on writes (`isWrite = true`), omitting `pure isWrite`. -/
def check_CSR_ASR_buggy_utidc_write (csr : BitVec 12) (_isWrite : Bool) : SailM Bool := do
  let requires_asr ←
    if ← is_zstid_csr csr then pure false
    else pure (Functions.not (check_CSR_priv csr .User))
  pure ((← pcc_access_system_regs ()) || Functions.not requires_asr)

theorem buggy_check_CSR_ASR_utidc_write_caught :
    ¬ (∀ (csr : BitVec 12) (isWrite : Bool) (s : State) (hasAsr : Bool) (res : Bool) (s' : State),
        (pcc_access_system_regs ()).run s = .ok hasAsr s →
        (check_CSR_ASR_buggy_utidc_write csr isWrite).run s = .ok res s' →
        res = (hasAsr || !(csrRequiresAsr csr isWrite))) := by
  intro hspec
  let s0 := singleRegState Register.PCC nonAsrCap
  have hpcc : s0.regs.get? Register.PCC = some nonAsrCap := singleRegState_get Register.PCC nonAsrCap
  have hno_asr : (pcc_access_system_regs ()).run s0 = .ok false s0 := by
    unfold pcc_access_system_regs
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [readReg_app hpcc]; dsimp only
    exact (pureSail_canASR nonAsrCap).transfer (s := default) rfl s0
  have hrun : (check_CSR_ASR_buggy_utidc_write 0x07F#12 true).run s0 = .ok true s0 := by
    unfold check_CSR_ASR_buggy_utidc_write
    rw [esm_bind_ok (is_zstid_csr_iff 0x07F#12 s0)]
    have hz : ((0x07F#12 == 0x37F#12) || (0x07F#12 == 0x17F#12) || (0x07F#12 == 0x07F#12)) = true := rfl
    rw [hz]
    simp only [↓reduceIte, pure_bind]
    rw [esm_bind_ok hno_asr]
    rfl
  have hres := hspec 0x07F#12 true s0 false true s0 hno_asr hrun
  exact absurd hres (by decide)

/-! ### 2. Injected Bug — `execute_MRET` Missing `ext_check_system_priv ()` (`ASR`) -/

/-- **Injected Bug (`execute_MRET`)**: checks only `cur_privilege () != Machine`
    and drops the `ext_check_system_priv ()` (`PCC.ASR`) check.
    Tested for compile-time proof rejection in `tests/negative/TestAsrBugRejected.lean`. -/
def execute_MRET_buggy_no_asr_check (_ : Unit) : SailM ExecutionResult := do
  if bne (← cur_privilege ()) .Machine then
    pure (.Illegal_Instruction ())
  else
    set_next_pc (← exception_handler (← cur_privilege ()) (.CTL_MRET ()) (← readReg Register.PC))
    pure RETIRE_SUCCESS

/-! ### 3. Real Sail Witness — `prepare_trap_vector` Requires `mtvec` Range Check -/

private def smallEdgeMtvec : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0#14, T := 0x100#14, address := 0x2FFD#64 }

/-- **Real Sail Witness (`prepare_trap_vector`)**:
    Demonstrates why `prepare_trap_vector_bounded` requires the vectored-offset
    representability precondition: on an unvalidated edge `mtvec_y` with bounds
    `[0, 0x100)` at address `0x2FFD`, vectored interrupt `mcause = 0x8000...0001`
    adds `+4` without `setCapAddrChecked`, wrapping bounds to `[0x4000, 0x4100)`
    while keeping `tag = true`. -/
theorem real_prepare_trap_vector_requires_mtvec_range_check :
    ¬ (∀ (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64),
        PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True)) := by
  intro hspec
  let Auth : AuthoritySet := derivableFrom (fun cap => cap = smallEdgeMtvec)
  let s0 : State :=
    { (singleRegState Register.mtvec_y smallEdgeMtvec) with
      regs := (singleRegState Register.mtvec_y smallEdgeMtvec).regs.insert Register.debug_mode_active false }
  have hcb_m : capBounds smallEdgeMtvec = some (0, 0x100) := by decide
  have hwf_m : capWellFormed smallEdgeMtvec := fun _ => by decide
  have hall0 : AllCapsBoundedBy Auth s0 := fun r v hget => by
    unfold s0 singleRegState at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.mtvec_y = r := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨smallEdgeMtvec, rfl, capLeq_refl_of_bounds hwf_m (fun _ => ⟨0, 0x100, hcb_m⟩)⟩
      · simp at hget
  let mcause1 : BitVec 64 := 0x8000000000000001#64
  let corrupted : Capability := { smallEdgeMtvec with address := 0x3000#64 }
  let s1 : State := { s0 with regs := s0.regs.insert Register.nextPCC corrupted }
  have hcb_c : capBounds corrupted = some (0x4000, 0x4100) := by decide
  have hmtvec : s0.regs.get? Register.mtvec_y = some smallEdgeMtvec := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hrun : (prepare_trap_vector .Machine mcause1).run s0 = .ok 0x3000#64 s1 := by
    unfold prepare_trap_vector; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [readReg_app hmtvec]; dsimp only
    rw [show tvec_addr (Mk_Mtvec smallEdgeMtvec.address) mcause1 = some 0x3000#64 by decide]; dsimp only
    simp only [EStateM.bind]; rw [readReg_app (regs_get_insert_self _ _ _)]; dsimp only
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [set_next_pcc_eval s0 hcb_c]; rfl
  rcases (hspec Auth .Machine mcause1 s0 0x3000#64 s1 hall0 hrun).1 Register.nextPCC corrupted (regs_get_insert_self _ _ _) with
      h0 | ⟨_, rfl, hle⟩
  · cases h0
  · obtain ⟨_, _, _, _, hb1, hb2, _, _⟩ := (hle rfl).2.2.2.1
    rw [hcb_c] at hb1; rw [hcb_m] at hb2; cases hb1; cases hb2; omega

end CheriProofs.Tests.AsrAndCsrIsolation
