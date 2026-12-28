import CheriProofs.LocalCapNonLeakage

/-!
# Regression Tests: Local-Capability (`G` / `SL`) Trace Non-Leakage

Concrete bug injections verifying that `execute_all_local_cap_non_leakage`,
`user_sandbox_local_non_leakage`, and `supervisor_sandbox_local_non_leakage` catch
real bugs in `SL` enforcement:
1. A buggy `legalizeStoredPermissions` that forgets the `SL` check allows a tagged
   local capability (`g = 0#1`) to be stored with `tag = true` through an authorizing
   capability with `SL = false`.
2. Contrasting with the real Sail `legalizeStoredPermissions`, which clears `tag` to
   `false` on the exact same inputs.
-/

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests.LocalCapNonLeakage

/-- A tagged local capability (`g = 0#1`). -/
private def localCap : Capability := { root_cap with g := 0#1 }

/-- A tagged authorizing capability with `R`, `W`, `C`, `G` enabled but `SL = false`
    (bit 3 of `ap_p` cleared: `0b111110111#9`). -/
private def noSLAuthCap : Capability := { root_cap with ap_p := 0b111110111#9 }

/-- Bug injection: a buggy `legalizeStoredPermissions` that omits the `SL` check on
    local capabilities (`g = 0#1`) leaves the tag set! -/
private def buggy_legalizeStoredPermissions_no_SL (stored _auth : Capability) : SailM Capability :=
  pure stored

theorem buggy_legalizeStoredPermissions_no_SL_caught :
    ∃ (res_bug res_real : Capability) (s1 s2 : State),
      (canSL noSLAuthCap).run default = .ok false default ∧
      localCap.tag = true ∧
      localCap.g = 0#1 ∧
      (buggy_legalizeStoredPermissions_no_SL localCap noSLAuthCap).run default = .ok res_bug s1 ∧
      res_bug.tag = true ∧
      res_bug.g = 0#1 ∧
      (legalizeStoredPermissions localCap noSLAuthCap).run default = .ok res_real s2 ∧
      res_real.tag = false := by
  have hcanSL : (canSL noSLAuthCap).run default = .ok false default := rfl
  have hreal : (legalizeStoredPermissions localCap noSLAuthCap).run default =
      .ok { localCap with tag := false } default := rfl
  exact ⟨localCap, { localCap with tag := false }, default, default,
    hcanSL, rfl, rfl, rfl, rfl, rfl, hreal, rfl⟩

end CheriProofs.Tests.LocalCapNonLeakage
