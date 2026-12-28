/-
  Negative Test: `TestSealedCapBugRejected`
  =========================================
  Verifies Lean rejects a sealed-capability modification bug under `capLeqStrict`
  and `capLeq`: mutating `address` on a tagged sealed capability (missing the
  `capIsSealed` guard) violates the sealed-capability immutability requirement.

  This file MUST FAIL to typecheck (`lake env lean tests/negative/TestSealedCapBugRejected.lean`
  must exit non-zero). Executed by `tests/test_bug_detection.sh`.
-/

import CheriProofs.SealedCaps

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

/-- Mutated `setCapAddrChecked` that drops the `capIsSealed` guard (allows
    modifying the address of a tagged sealed capability). -/
def setCapAddrChecked_buggy_drop_sealed_check (c : Capability) (addr : BitVec 64) :
    SailM Capability := do
  let (rep, newCap) ← setCapAddr c addr
  pure (clearTagIf newCap (Functions.not (rep && (Functions.not (capIsMalformed newCap)))))

-- Lean must reject proving `capLeqStrict` for the buggy version right at the missing `capIsSealed` check.
theorem should_fail_buggy_sealed_addr_modify (c : Capability) (addr : BitVec 64) :
    PureSail (setCapAddrChecked_buggy_drop_sealed_check c addr)
      (fun c' => capWellFormed c' ∧ capLeqStrict c' c ∧ c'.address = addr ∧
        (CapCanonical c → CapCanonical c')) := by
  unfold setCapAddrChecked_buggy_drop_sealed_check
  refine PureSail.bind (pureSail_setCapAddr c addr) fun ⟨rep, newCap⟩ ⟨hnew, hrep⟩ => ?_
  dsimp only at hnew hrep
  refine PureSail.pure ⟨?_, ?_, by unfold clearTagIf; rw [hnew], fun hcan => by unfold clearTagIf; rw [hnew]; exact hcan⟩
  · intro ht'
    have h := (clearTagIf_tag_eq_true ht').2
    simp only [Functions.not, Bool.not_eq_false', Bool.and_eq_true] at h
    have hcm : capIsMalformed (clearTagIf newCap (Functions.not (rep && Functions.not (capIsMalformed newCap)))) =
        capIsMalformed newCap := by unfold clearTagIf capIsMalformed; cases newCap; rfl
    rw [hcm]; simpa using h.2
  · refine ⟨fun ht' => ?_, fun ht' hs => ?_⟩
    · obtain ⟨ht, hcond⟩ := clearTagIf_tag_eq_true ht'
      simp only [Functions.not, Bool.not_eq_false', Bool.and_eq_true] at hcond
      obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hcond.1
      have ht_c : c.tag = true := by rw [hnew] at ht; exact ht
      have hwf : capWellFormed c := fun _ => hm1
      obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht_c
      refine ⟨ht_c, fun _ => hm2, hwf,
              ⟨base, top, base, top, hb2, hb1, Nat.le_refl _, Nat.le_refl _⟩,
              ⟨_, _, by rw [← hp, hnew]; rfl, hp, permsLeq_refl _⟩,
              by unfold clearTagIf; rw [hnew]; exact Nat.le_refl _, fun hs => ?_⟩
      -- EXACT BUG SITE: `capIsSealed` was dropped, so `addr = c.address` is unprovable!
      exact Or.inl (by unfold clearTagIf; rw [hnew]; cases c; simp)
    · -- Unreachable branch if `capIsSealed` were checked
      unfold clearTagIf; rw [hnew]; cases c; simp
