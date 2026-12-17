/-
  Negative Test: Verify Lean immediately rejects the `JALR_capmode` sentry-discipline
  proof at the exact injected bug site when `JALR_capmode` has a bug:
    - `execute_JALR_capmode_buggy_no_tag_clear` (replaces `setCapAddrChecked` with `setCapAddr`).

  This file MUST FAIL to typecheck (`lake env lean tests/jalr_bug_rejected.lean`
  must exit non-zero). It is executed by `tests/test_bug_detection.sh`.
  Note that `CheriProofs.RegressionTests` goes even further by proving the formal
  negation (`¬ ...`) for all 5 injected bugs, guaranteeing NO proof script of any
  kind can ever verify those buggy instructions.
-/

import CheriProofs.RegressionTests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.RegressionTests

private theorem bind_unpriv_helper {α β : Type} {P : State → Prop} {Q : α → Prop} {R : State → Prop}
    {m : SailM α} {f : α → SailM β}
    (hm : PreservesInv P m Q)
    (hf : ∀ a, Q a → ∀ s b s', P s → (f a).run s = EStateM.Result.ok b s' → R s') :
    ∀ s b s', P s → (m >>= f).run s = EStateM.Result.ok b s' → R s' := by
  intro s b s' hp hrun
  simp only [Bind.bind, EStateM.run, EStateM.bind] at hrun
  cases h : m s with
  | error _ _ => rw [h] at hrun; cases hrun
  | ok a s1 =>
    rw [h] at hrun
    obtain ⟨hp1, hqa⟩ := hm s a s1 hp h
    exact hf a hqa s1 b s' hp1 hrun

private theorem currentlyEnabled_Zca_preservesRegs :
    PreservesRegs (currentlyEnabled extension.Ext_Zca) (fun _ => True) := by
  have hc : PreservesRegs (currentlyEnabled extension.Ext_C) (fun _ => True) := by
    rw [currentlyEnabled.eq_def]
    refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
    exact PreservesRegs.bind (PreservesRegs.readReg _) (fun _ _ => PreservesRegs.pure trivial)
  rw [currentlyEnabled.eq_def]
  refine PreservesRegs.andM (PreservesRegs.pure trivial) ?_
  exact PreservesRegs.bind hc (fun _ _ => PreservesRegs.pure trivial)

-- Every step up to `set_next_pc` succeeds identically to `execute_JALR_capmode_sentry_discipline`;
-- Lean rejects the proof right at the injected bug (`setCapAddr` instead of `setCapAddrChecked`).
theorem should_fail_buggy_jalr_no_tag_clear (Auth : AuthoritySet) (s0 : State)
    (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s res s',
      UnprivInv Auth s0 s →
      (execute_JALR_capmode_buggy_no_tag_clear imm rs1 rd).run s = EStateM.Result.ok res s' →
      UnprivInvOrSentry Auth s0 imm s' := by
  unfold execute_JALR_capmode_buggy_no_tag_clear
  refine bind_unpriv_helper (rY_bits_unpriv Auth s0 rs1) fun c1 hc1 => ?_
  refine bind_unpriv_helper
    ((PreservesRegs.andM (PreservesRegs.pure trivial)
      (PreservesRegs.bind currentlyEnabled_Zca_preservesRegs fun _ _ =>
        PreservesRegs.pure trivial)).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
  intro misalign _
  cases misalign
  · refine bind_unpriv_helper (PreservesInv.readReg_unpriv Auth s0 Register.PCC) fun pcc hpcc => ?_
    refine bind_unpriv_helper
      ((PreservesRegs.readReg Register.nextPC).toPreservesInv (regOnly_unprivInv Auth s0)) fun npc _ => ?_
    refine bind_unpriv_helper
      ((preservesRegs_setCapAddr pcc npc).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro ⟨success, linkCap⟩ ⟨hnew, hrep⟩
    dsimp only at hnew hrep
    refine bind_unpriv_helper (PreservesInv.assert (regOnly_unprivInv Auth s0) success _) fun _ hsucc => ?_
    refine bind_unpriv_helper (PreservesInv.assert (regOnly_unprivInv Auth s0) _ _) fun _ huns => ?_
    have hauth_link : Auth.holds (sealCap linkCap) := by
      refine Auth.downward _ pcc hpcc.1.1 ?_
      intro ht'
      obtain ⟨base, top, hb1, hb2, hm1, hm2⟩ := hrep hsucc
      have ht_pcc : pcc.tag = true := by rw [hnew] at ht'; exact ht'
      have hwf_pcc : capWellFormed pcc := fun _ => hm1
      obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf_pcc ht_pcc
      have hp_link : capPackedPerms (sealCap linkCap) = some (packPerms p pcc.g pcc.sd_perms) := by
        rw [← hp, hnew]; rfl
      refine ⟨ht_pcc, fun _ => hm2, hwf_pcc,
              ⟨base, top, base, top, hb2, hb1, Nat.le_refl base, Nat.le_refl top⟩,
              ⟨_, _, hp_link, hp, permsLeq_refl _⟩,
              by unfold sealCap; rw [hnew]; exact Nat.le_refl _, ?_⟩
      intro hs_pcc
      unfold capIsSealed at huns
      rw [hnew, hs_pcc] at huns
      simp [Functions.not] at huns
    refine bind_unpriv_helper (wY_bits_unpriv Auth s0 rd ⟨hauth_link, by unfold sealCap; rw [hnew]; exact hpcc.2⟩) fun _ _ => ?_
    refine bind_unpriv_helper (set_next_pc_unpriv Auth s0 _) fun _ _ => ?_
    -- EXACT BUG SITE: buggy JALR calls `setCapAddr` without `setCapAddrChecked`!
    refine bind_unpriv_helper
      ((preservesRegs_setCapAddrChecked_full _ _ false).toPreservesInv (regOnly_unprivInv Auth s0)) ?_
    intro _ _ _ _ _ _ _; exact UnprivInv.toOrSentry (by assumption)
  · intro s _ s' hinv hrun
    simp only [Pure.pure, EStateM.run] at hrun; cases hrun
    exact hinv.toOrSentry
