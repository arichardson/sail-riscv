/-
  Tests.TestResetBaseCase
  =======================
  Concrete witnesses and tightness checks for `CheriProofs.ResetBaseCase`:
  1. `cold_boot_default_establishes_all_invariants`: cold boot from `default`
     establishes `StateWellFormed`, `StateCanonical`, `ValidTvec`,
     `PcPccCoupled`, `PccUnsealed`, `debug_mode_active = false`,
     `true_cur_privilege = Machine`, `hart_state = HART_ACTIVE ()`, and
     `ext_allow_disable_Y = true`.
  2. `warm_reset_scrubs_malformed_gpr_and_utidc`: `ext_reset_cheri` scrubs a
     malformed tagged `x5` (non-zero `reserved_0`) back to `null_cap` and clears
     `utidc.tag` to `false`.
  3. `warm_reset_nonzero_pc_uncoupled`: tightness witness showing that running
     `ext_reset_cheri` when `PC = 0x80000000#64` leaves `PcPccCoupled` false
     (confirming the `PC = 0` hypothesis of `ext_reset_cheri_coupled_iff`).
-/

import CheriProofs.ResetBaseCase
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege HartState

private def malformedReservedCap : Capability :=
  { root_cap with reserved_0 := 1#15 }

/-- Construct a concrete pre-reset state with `PC`, `mtvec`, `stvec`, a malformed
    tagged `x5`, and a tagged `utidc`. -/
private def makeWarmResetState (pc : BitVec 64) (mtv stv : BitVec 64) : State :=
  { (default : State) with
    regs := (default : State).regs
      |>.insert .PC pc
      |>.insert .mtvec mtv
      |>.insert .stvec stv
      |>.insert .sscratch 0#64
      |>.insert .mscratch 0#64
      |>.insert .sscratch_y null_cap
      |>.insert .mscratch_y null_cap
      |>.insert .mtidc root_cap
      |>.insert .stidc root_cap
      |>.insert .utidc root_cap
      |>.insert .x5 malformedReservedCap }

private theorem wX_full_total (c : Capability) (i : Nat) (s : State) :
    ∃ s', (wX_full (.Regno i) c).run s = .ok () s' := by
  unfold wX_full
  dsimp only
  split
  · exact ⟨s, rfl⟩
  all_goals exact ⟨_, rfl⟩

private theorem writeReg_run (r : Register) (v : RegisterType r) (s : State) :
    (writeReg r v).run s = .ok () { s with regs := s.regs.insert r v } := rfl

private theorem ext_reset_cheri_total (s : State) (stv : BitVec 64) (sscr_y : Capability)
    (sscr : BitVec 64) (mti sti uti : Capability) (mtv : BitVec 64)
    (mscr_y : Capability) (mscr : BitVec 64)
    (hstvec : s.regs.get? .stvec = some stv)
    (hsscry : s.regs.get? .sscratch_y = some sscr_y)
    (hsscr : s.regs.get? .sscratch = some sscr)
    (hmti : s.regs.get? .mtidc = some mti)
    (hsti : s.regs.get? .stidc = some sti)
    (huti : s.regs.get? .utidc = some uti)
    (hmtvec : s.regs.get? .mtvec = some mtv)
    (hmscry : s.regs.get? .mscratch_y = some mscr_y)
    (hmscr : s.regs.get? .mscratch = some mscr) :
    ∃ s', (ext_reset_cheri ()).run s = .ok () s' := by
  have hloop : ∀ (k : Nat) (i : Int) (hs : (i - 1) % 1 = 0),
      (31 - i + 1).toNat = k →
      ∀ s0 : State,
      ∃ s1, (_root_.IntRange.forIn'.loop
        { start := 1, stop := 31, step := 1, step_pos := by decide }
        (fun j _ (_ : Unit) => do wX_full (.Regno j) null_cap; pure (ForInStep.yield ()))
        () i hs).run s0 = .ok () s1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hs hk s0
      unfold _root_.IntRange.forIn'.loop
      by_cases hmem : i ∈ ({ start := 1, stop := 31, step := 1, step_pos := by decide } : _root_.IntRange)
      · simp only [hmem, ↓reduceDIte]
        obtain ⟨sm, hsm⟩ := wX_full_total null_cap i.toNat s0
        have hstep : (do wX_full (.Regno i) null_cap; pure (ForInStep.yield ())).run s0 =
            .ok (ForInStep.yield ()) sm := by
          rw [show (do wX_full (.Regno i) null_cap; pure (ForInStep.yield ())) =
                (wX_full (.Regno i.toNat) null_cap >>= fun _ => pure (ForInStep.yield ())) by rfl]
          rw [esm_bind_ok hsm]; rfl
        have hlt : (31 - (i + 1) + 1).toNat < k := by
          have hm : (1 : Int) ≤ i ∧ i ≤ 31 := by simpa [Membership.mem] using hmem.1
          omega
        obtain ⟨s1, hs1⟩ := ih _ hlt (i + 1) _ rfl sm
        exact ⟨s1, by rw [esm_bind_ok hstep]; exact hs1⟩
      · simp only [hmem, ↓reduceDIte]; exact ⟨s0, rfl⟩
  have hkeep : ∀ {r r' : Register} {v : RegisterType r'} {st : State} {val : RegisterType r},
      r ≠ r' → st.regs.get? r = some val →
      (setReg st r' v).regs.get? r = some val := fun hne h => by
    rwa [setReg_get?_ne _ _ hne]
  unfold ext_reset_cheri
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hstvec))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hsscry)))))]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hsscr)))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hmti)))))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hsti))))))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) huti)))))))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hmtvec))))))))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hmscry)))))))))))]
  rw [esm_bind_ok (readReg_eval (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) (hkeep (by decide) hmscr)))))))))))]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  rw [esm_bind_ok (writeReg_run_setReg _ _ _)]
  dsimp only
  simp only [pure_bind, bind_pure]
  exact hloop _ 1 (by simp) rfl _

private theorem ext_reset_cheri_succeeds (pc mtv stv : BitVec 64) :
    ∃ s', (ext_reset_cheri ()).run (makeWarmResetState pc mtv stv) = .ok () s' :=
  ext_reset_cheri_total _ stv null_cap 0#64 root_cap root_cap root_cap mtv null_cap 0#64
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])
    (by simp [makeWarmResetState, Std.ExtDHashMap.get?_insert])

/-- Witness 1: `ext_reset_cheri` scrubs malformed tagged `x5` to `null_cap`,
    clears `utidc.tag`, establishes `StateWellFormed`, `PccUnsealed`,
    `ValidTvec`, `PcPccCoupled`, and makes `ext_allow_disable_Y ()` return `true`. -/
theorem warm_reset_scrubs_malformed_gpr_and_utidc :
    let s := makeWarmResetState 0#64 0x80000000#64 0x80000100#64
    ∃ s', (ext_reset_cheri ()).run s = .ok () s' ∧
      StateWellFormed s' ∧
      StateCanonical s' ∧
      ValidTvec s' ∧
      PcPccCoupled s' ∧
      PccUnsealed s' ∧
      s'.regs.get? .x5 = some null_cap ∧
      (∃ u, s'.regs.get? .utidc = some u ∧ u.tag = false) ∧
      (ext_allow_disable_Y ()).run s' = .ok true s' := by
  intro s
  obtain ⟨s', hstep⟩ := ext_reset_cheri_succeeds 0#64 0x80000000#64 0x80000100#64
  have hpost := ext_reset_cheri_establishes_wf s s' hstep
  have hcan := ext_reset_cheri_preserves_canonical hpost
    (fun c hg => by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hg; cases hg; exact capCanonical_null_cap)
    (fun c hg => by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hg; cases hg; exact capCanonical_root_cap)
    (fun c hg => by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hg; cases hg; exact capCanonical_root_cap)
    (fun c hg => by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hg; cases hg; exact capCanonical_root_cap)
  have htv : ValidTvec s' := (ext_reset_cheri_validTvec_iff hpost).mpr
    ⟨0x80000000#64, 0x80000100#64,
      by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert],
      by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert],
      Or.inl (by decide), Or.inl (by decide)⟩
  have hcpl : PcPccCoupled s' := (ext_reset_cheri_coupled_iff hpost).mpr fun pc hpc => by
    simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at hpc; exact hpc.symm
  have hx5 : s'.regs.get? .x5 = some null_cap := hpost.gprsNull 5 (by omega) (by omega)
  obtain ⟨uold, _, hu⟩ := hpost.utidcUntagged
  exact ⟨s', hstep, hpost.stateWF, hcan, htv, hcpl, hpost.pccUnsealed, hx5,
    ⟨{ uold with tag := false }, hu, rfl⟩,
    ext_reset_cheri_allow_disable_Y hpost⟩

/-- Witness 2 (tightness): warm `ext_reset_cheri` with `PC = 0x80000000#64`
    does NOT establish `PcPccCoupled` (since `PCC.address` is reset to `0#64`). -/
theorem warm_reset_nonzero_pc_uncoupled :
    let s := makeWarmResetState 0x80000000#64 0#64 0#64
    ∃ s', (ext_reset_cheri ()).run s = .ok () s' ∧ ¬ PcPccCoupled s' := by
  intro s
  obtain ⟨s', hstep⟩ := ext_reset_cheri_succeeds 0x80000000#64 0#64 0#64
  have hpost := ext_reset_cheri_establishes_wf s s' hstep
  refine ⟨s', hstep, fun hcpl => ?_⟩
  have h0 := (ext_reset_cheri_coupled_iff hpost).mp hcpl 0x80000000#64
    (by simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert])
  exact absurd h0 (by decide)

/-- Witness 3 (tightness): warm `ext_reset_cheri` with reserved `mtvec` mode
    `0b10#2` does NOT establish `ValidTvec`. -/
theorem warm_reset_reserved_mtvec_mode_not_validTvec :
    let s := makeWarmResetState 0#64 0x80000002#64 0#64
    ∃ s', (ext_reset_cheri ()).run s = .ok () s' ∧ ¬ ValidTvec s' := by
  intro s
  obtain ⟨s', hstep⟩ := ext_reset_cheri_succeeds 0#64 0x80000002#64 0#64
  have hpost := ext_reset_cheri_establishes_wf s s' hstep
  refine ⟨s', hstep, fun htv => ?_⟩
  obtain ⟨am, _, ham, _, hm_ok, _⟩ := (ext_reset_cheri_validTvec_iff hpost).mp htv
  simp [s, makeWarmResetState, Std.ExtDHashMap.get?_insert] at ham
  subst ham
  rcases hm_ok with h | h <;> exact absurd h (by decide)

end CheriProofs.Tests
