/-
  Tests.TestYbldSpec
  ==================
  Regression tests for the complete field-level specification of `YBLD`
  (`CheriProofs.execute_YBLD_tag_iff` in `CheriProofs/YbldSpec.lean`).

  Injects 3 realistic bugs into `YBLD`:
    1. Ignoring `sd_perms` in the subset check (`execute_YBLD_buggy_no_sd_perms`).
    2. Ignoring `capReservedValid` (`execute_YBLD_buggy_no_reserved`).
    3. Allowing a sealed `rs1_cap` to authorize `YBLD` (`execute_YBLD_buggy_sealed_rs1`).
-/

import TestCommon
import CheriProofs.YbldSpec

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.YbldSpec

private theorem capIsSubset_eval_true (c0 c1 : Capability) (s : State)
    (hb : (match (capIsSubset c0 c1).run default with | .ok b _ => b | .error _ _ => false) = true) :
    (capIsSubset c0 c1).run s = .ok true s := by
  cases h : (capIsSubset c0 c1).run default with
  | error _ _ => rw [h] at hb; cases hb
  | ok b sd =>
    rw [h] at hb; dsimp only at hb; subst hb
    exact (pureSail_capIsSubset c0 c1).transfer h s

/-- **Injected Bug #1 (`YBLD`)**: forgets to check `sd_perms` subset, allowing
    `YBLD` to forge software-defined permission bits not held by `rs1`. -/
def execute_YBLD_buggy_no_sd_perms (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let rs2_cap ← rY_bits rs2
  let rs2_nosd := { rs2_cap with sd_perms := 0#4 }
  let tag ← (pure rs1_cap.tag : SailM Bool) <&&>
    ((pure (Functions.not (capIsSealed rs1_cap)) : SailM Bool) <&&> capIsSubset rs2_nosd rs1_cap)
  wY_bits rd { rs2_cap with tag := tag }
  pure RETIRE_SUCCESS

theorem buggy_ybld_no_sd_perms_caught :
    ¬ (∀ (rd rs1 rs2 : regidx) (s s' : State) (rs1_cap rs2_cap : Capability),
        (rY_bits rs1).run s = .ok rs1_cap s →
        (rY_bits rs2).run s = .ok rs2_cap s →
        (rs2_cap.sd_perms &&& rs1_cap.sd_perms) ≠ rs2_cap.sd_perms →
        (execute_YBLD_buggy_no_sd_perms rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
        (wY_bits rd { rs2_cap with tag := false }).run s = .ok () s') := by
  intro hspec
  let auth : Capability := { root_cap with sd_perms := 0#4 }
  let target : Capability := { root_cap with tag := false, sd_perms := 0b0001#4 }
  let s0 : State :=
    { (singleRegState Register.x1 auth) with
      regs := (singleRegState Register.x1 auth).regs.insert Register.x2 target }
  let s1 : State := { s0 with regs := s0.regs.insert Register.x3 { target with tag := true } }
  have hx1 : s0.regs.get? Register.x1 = some auth := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hx2 : s0.regs.get? Register.x2 = some target := regs_get_insert_self _ _ _
  have hr1 : (rY_bits (regidx.Regidx 1#5)).run s0 = .ok auth s0 := rY_bits_x1_eval hx1
  have hr2 : (rY_bits (regidx.Regidx 2#5)).run s0 = .ok target s0 := rY_bits_x2_eval hx2
  have hsub : (capIsSubset { target with sd_perms := 0#4 } auth).run s0 = .ok true s0 :=
    capIsSubset_eval_true _ _ s0 (by decide)
  have hrun : (execute_YBLD_buggy_no_sd_perms (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YBLD_buggy_no_sd_perms
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    have hcond : ((pure auth.tag : SailM Bool) <&&>
        ((pure (Functions.not (capIsSealed auth)) : SailM Bool) <&&>
          capIsSubset { target with sd_perms := 0#4 } auth)).run s0 = .ok true s0 := by
      rw [show auth.tag = true from rfl, andM_pure_true,
          show Functions.not (capIsSealed auth) = true by decide, andM_pure_true, hsub]
    rw [esm_bind_ok hcond]; rfl
  have hw := hspec (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5) s0 s1 auth target
    hr1 hr2 (by decide) hrun
  have hget := congrArg (fun st => st.regs.get? Register.x3) (EStateM.Result.ok.inj hw).2
  dsimp only [s1] at hget
  rw [regs_get_insert_self, regs_get_insert_self] at hget
  cases hget

/-- **Injected Bug #2 (`YBLD`)**: forgets `capReservedValid`, allowing `YBLD`
    to tag a capability with non-zero `reserved_0` bits. -/
def execute_YBLD_buggy_no_reserved (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let rs2_cap ← rY_bits rs2
  let rs2_res0 := { rs2_cap with reserved_0 := 0#15, reserved_1 := 0#7 }
  let tag ← (pure rs1_cap.tag : SailM Bool) <&&>
    ((pure (Functions.not (capIsSealed rs1_cap)) : SailM Bool) <&&> capIsSubset rs2_res0 rs1_cap)
  wY_bits rd { rs2_cap with tag := tag }
  pure RETIRE_SUCCESS

theorem buggy_ybld_no_reserved_caught :
    ¬ (∀ (rd rs1 rs2 : regidx) (s s' : State) (rs1_cap rs2_cap : Capability),
        (rY_bits rs1).run s = .ok rs1_cap s →
        (rY_bits rs2).run s = .ok rs2_cap s →
        (capIsMalformed rs1_cap = true ∨ capIsMalformed rs2_cap = true) →
        (execute_YBLD_buggy_no_reserved rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
        (wY_bits rd { rs2_cap with tag := false }).run s = .ok () s') := by
  intro hspec
  let badTarget : Capability := { malformedTaggedCap with tag := false }
  let s0 : State :=
    { (singleRegState Register.x1 root_cap) with
      regs := (singleRegState Register.x1 root_cap).regs.insert Register.x2 badTarget }
  let s1 : State := { s0 with regs := s0.regs.insert Register.x3 { badTarget with tag := true } }
  have hx1 : s0.regs.get? Register.x1 = some root_cap := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hx2 : s0.regs.get? Register.x2 = some badTarget := regs_get_insert_self _ _ _
  have hr1 : (rY_bits (regidx.Regidx 1#5)).run s0 = .ok root_cap s0 := rY_bits_x1_eval hx1
  have hr2 : (rY_bits (regidx.Regidx 2#5)).run s0 = .ok badTarget s0 := rY_bits_x2_eval hx2
  have hsub : (capIsSubset { badTarget with reserved_0 := 0#15, reserved_1 := 0#7 } root_cap).run s0 = .ok true s0 :=
    capIsSubset_eval_true _ _ s0 (by decide)
  have hrun : (execute_YBLD_buggy_no_reserved (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YBLD_buggy_no_reserved
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    have hcond : ((pure root_cap.tag : SailM Bool) <&&>
        ((pure (Functions.not (capIsSealed root_cap)) : SailM Bool) <&&>
          capIsSubset { badTarget with reserved_0 := 0#15, reserved_1 := 0#7 } root_cap)).run s0 = .ok true s0 := by
      rw [show root_cap.tag = true from rfl, andM_pure_true,
          show Functions.not (capIsSealed root_cap) = true by decide, andM_pure_true, hsub]
    rw [esm_bind_ok hcond]; rfl
  have hw := hspec (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5) s0 s1 root_cap badTarget
    hr1 hr2 (Or.inr (by decide)) hrun
  have hget := congrArg (fun st => st.regs.get? Register.x3) (EStateM.Result.ok.inj hw).2
  dsimp only [s1] at hget
  rw [regs_get_insert_self, regs_get_insert_self] at hget
  cases hget

/-- **Injected Bug #3 (`YBLD`)**: forgets `not (capIsSealed rs1_cap)`, allowing
    a sealed sentry in `rs1` to mint an unsealed capability via `YBLD`. -/
def execute_YBLD_buggy_sealed_rs1 (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let rs2_cap ← rY_bits rs2
  let tag ← (pure rs1_cap.tag : SailM Bool) <&&> capIsSubset rs2_cap rs1_cap
  wY_bits rd { rs2_cap with tag := tag }
  pure RETIRE_SUCCESS

theorem buggy_ybld_sealed_rs1_caught :
    ¬ (∀ (rd rs1 rs2 : regidx) (s s' : State) (rs1_cap rs2_cap : Capability),
        (rY_bits rs1).run s = .ok rs1_cap s →
        (rY_bits rs2).run s = .ok rs2_cap s →
        (execute_YBLD_buggy_sealed_rs1 rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
        ∃ t : Bool, (wY_bits rd { rs2_cap with tag := t }).run s = .ok () s' ∧
          (t = true → rs1_cap.sealed = false)) := by
  intro hspec
  let auth : Capability := sentryAt 0x1000#64
  let target : Capability := { root_cap with tag := false }
  let s0 : State :=
    { (singleRegState Register.x1 auth) with
      regs := (singleRegState Register.x1 auth).regs.insert Register.x2 target }
  let s1 : State := { s0 with regs := s0.regs.insert Register.x3 { target with tag := true } }
  have hx1 : s0.regs.get? Register.x1 = some auth := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hx2 : s0.regs.get? Register.x2 = some target := regs_get_insert_self _ _ _
  have hr1 : (rY_bits (regidx.Regidx 1#5)).run s0 = .ok auth s0 := rY_bits_x1_eval hx1
  have hr2 : (rY_bits (regidx.Regidx 2#5)).run s0 = .ok target s0 := rY_bits_x2_eval hx2
  have hsub : (capIsSubset target auth).run s0 = .ok true s0 :=
    capIsSubset_eval_true _ _ s0 (by decide)
  have hrun : (execute_YBLD_buggy_sealed_rs1 (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YBLD_buggy_sealed_rs1
    rw [esm_bind_ok hr1, esm_bind_ok hr2]
    have hcond : ((pure auth.tag : SailM Bool) <&&> capIsSubset target auth).run s0 = .ok true s0 := by
      rw [show auth.tag = true from rfl, andM_pure_true, hsub]
    rw [esm_bind_ok hcond]; rfl
  obtain ⟨t, hw, huns⟩ := hspec (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5) s0 s1 auth target
    hr1 hr2 hrun
  have hget := congrArg (fun st => st.regs.get? Register.x3) (EStateM.Result.ok.inj hw).2
  dsimp only [s1] at hget
  rw [regs_get_insert_self, regs_get_insert_self] at hget
  cases t
  · cases hget
  · cases huns rfl

end CheriProofs.Tests.YbldSpec
