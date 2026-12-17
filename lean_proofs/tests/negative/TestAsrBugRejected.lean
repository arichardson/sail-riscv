/-
  Negative Test: `TestAsrBugRejected`
  ===================================
  Verifies Lean rejects the `execute_MRET_without_asr_illegal` proof when
  `execute_MRET` drops the `ext_check_system_priv ()` (`PCC.ASR`) check.

  This file MUST FAIL to typecheck (`lake env lean tests/negative/TestAsrBugRejected.lean`
  must exit non-zero). Executed by `tests/test_bug_detection.sh`.
-/

import TestAsrAndCsrIsolation

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests.AsrAndCsrIsolation

-- Mirrors `execute_MRET_without_asr_illegal`: Lean rejects the proof because
-- `execute_MRET_buggy_no_asr_check` lacks the `orM` / `ext_check_system_priv` check!
theorem should_fail_buggy_mret_no_asr (s : State) (res : ExecutionResult) (s' : State)
    (hno_asr : (pcc_access_system_regs ()).run s = .ok false s)
    (hrun : (execute_MRET_buggy_no_asr_check ()).run s = .ok res s') :
    res = .Illegal_Instruction () ∧ s' = s := by
  unfold execute_MRET_buggy_no_asr_check at hrun
  sail_step hrun => p, s0, hp
  have hs0 := stateEq_cur_privilege s p s0 hp; rw [hs0] at hrun
  sail_step hrun => cond, s1, hcond
  rcases orM_ok_elim hcond with ⟨hpriv, hc⟩ | ⟨s2, hpriv, hasr⟩
  · exact ⟨hc ▸ rfl, (pure_ok_iff.mp hpriv).2.symm⟩
  · have hs2 := (pure_ok_iff.mp hpriv).2.symm; rw [hs2] at hasr
    sail_step hasr => a, sa, ha
    rw [ext_check_system_priv_eq, hno_asr] at ha; cases ha
    obtain ⟨hc, hsa⟩ := pure_ok_iff.mp hasr
    exact ⟨hc.symm ▸ rfl, hsa.symm⟩
