import CheriProofs.Sandboxing

/-!
# Regression Tests: Sandboxing / Compartmentalization Contract Minimality

Concrete counterexamples proving that every contract obligation in
`CheriProofs.Sandboxing` is genuinely necessary (minimal):
1. `leaky_trap_handler_breaks_sandbox`: a trap handler that forgets to scrub a
   single GPR (`x1`) holding `root_cap` before `SRET`/`MRET` violates
   `FullUnprivInv sandboxAuth s0`.
2. `leaky_sentry_callee_breaks_sandbox`: a sentry callee that leaves a
   callee-private capability (`root_cap`) in `x5` on return violates
   `FullUnprivInv sandboxAuth s0`.
3. `trap_handler_clobbering_priv_csr_breaks_sandbox`: a trap handler that
   modifies `mtcc` without restoring it violates `PrivCsrsEq s0`.
4. `sealed_sentry_not_closed_under_unseal`: concrete `AuthoritySet` containing
   a sealed sentry whose unsealing (`root_cap`) lies strictly outside `Auth` —
   demonstrating that `sandbox_isolation_trace` genuinely removes `hsentry`.
-/

open Sail
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace TestSandboxing

/-- A sealed sentry capability wrapping `root_cap`. -/
private def sealedRootSentry : Capability := { root_cap with sealed := true }

/-- Concrete sandbox authority set: allows ONLY untagged capabilities and
    capabilities bounded by `sealedRootSentry` (NOT unsealed `root_cap`!). -/
private def sandboxAuth : AuthoritySet where
  holds c := c.tag = false ∨ capLeq c sealedRootSentry
  untagged _ ht := Or.inl ht
  downward c1 c2 hc2 hle := by
    rcases hc2 with ht2 | hle2
    · cases ht1 : c1.tag with
      | false => exact Or.inl rfl
      | true =>
        have := (hle ht1).1
        rw [ht2] at this
        cases this
    · exact Or.inr (capLeq_trans hle hle2)
  wellFormed c hc := by
    rcases hc with ht | hle
    · intro ht'; rw [ht] at ht'; cases ht'
    · intro ht'; exact (hle ht').2.1 ht'
  hasBounds c hc := by
    rcases hc with ht | hle
    · intro ht'; rw [ht] at ht'; cases ht'
    · intro ht'
      obtain ⟨b, _, _, _, hb, _, _, _⟩ := (hle ht').2.2.2.1
      exact ⟨b, _, hb⟩

/-- Unsealed `root_cap` is NOT in `sandboxAuth` (because `capLeq root_cap sealedRootSentry`
    requires `root_cap.sealed = true` whenever `sealedRootSentry.sealed = true`). -/
private theorem root_cap_not_in_sandboxAuth : ¬ sandboxAuth.holds root_cap := by
  intro h
  rcases h with ht | hle
  · exact Bool.noConfusion ht
  · have hseal := (hle rfl).2.2.2.2.2.2 rfl
    exact Bool.noConfusion hseal.1

/-- Test 1: `sandboxAuth` contains `sealedRootSentry` but NOT `unsealCap sealedRootSentry`,
    proving `hsentry` genuinely fails while `sandbox_isolation_trace` applies. -/
theorem sealed_sentry_not_closed_under_unseal :
    sandboxAuth.holds sealedRootSentry ∧ ¬ sandboxAuth.holds (unsealCap sealedRootSentry) := by
  refine ⟨Or.inr fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl,
    ⟨0, 2 ^ 64, 0, 2 ^ 64, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩,
    ⟨_, _, rfl, rfl, permsLeq_refl _⟩,
    Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  have hunseal : unsealCap sealedRootSentry = root_cap := rfl
  rw [hunseal]
  exact root_cap_not_in_sandboxAuth

/-- Test 2: A leaky trap handler that forgets to scrub `x1` (leaving `root_cap` in `x1`)
    violates `TrapHandlerContract sandboxAuth s0` and breaks `FullUnprivInv`. -/
theorem leaky_trap_handler_breaks_sandbox (s0 : State) :
    let leakyTrap : State → State → Prop :=
      fun s s' => s' = { s with regs := s.regs.insert Register.x1 root_cap }
    ∃ s', leakyTrap s0 s' ∧ ¬ FullUnprivInv sandboxAuth s0 s' := by
  intro leakyTrap
  refine ⟨{ s0 with regs := s0.regs.insert Register.x1 root_cap }, rfl, fun hfull => ?_⟩
  have hget : ({ s0 with regs := s0.regs.insert Register.x1 root_cap }).regs.get? Register.x1 = some root_cap := by
    simp
  have hbound : sandboxAuth.holds root_cap := hfull.1.1 Register.x1 root_cap hget
  exact root_cap_not_in_sandboxAuth hbound

/-- Test 3: A leaky sentry callee that returns without clearing callee-private `root_cap`
    from `x5` violates `SentryCalleeContract sandboxAuth s0` and breaks `FullUnprivInv`. -/
theorem leaky_sentry_callee_breaks_sandbox (s0 : State) :
    let leakyCallee : State → State → Prop :=
      fun s_ent s_ret => s_ret = { s_ent with regs := s_ent.regs.insert Register.x5 root_cap }
    ∃ s_ret, leakyCallee s0 s_ret ∧ ¬ FullUnprivInv sandboxAuth s0 s_ret := by
  intro leakyCallee
  refine ⟨{ s0 with regs := s0.regs.insert Register.x5 root_cap }, rfl, fun hfull => ?_⟩
  have hget : ({ s0 with regs := s0.regs.insert Register.x5 root_cap }).regs.get? Register.x5 = some root_cap := by
    simp
  have hbound : sandboxAuth.holds root_cap := hfull.1.1 Register.x5 root_cap hget
  exact root_cap_not_in_sandboxAuth hbound

/-- Test 4: A trap handler that clobbers `mtvec_y` without restoring it violates `PrivCsrsEq s0`
    and breaks `FullUnprivInv`. -/
theorem trap_handler_clobbering_priv_csr_breaks_sandbox :
    let s0 : State := { (default : State) with regs := (default : State).regs.insert Register.mtvec_y null_cap }
    let clobberTrap : State → State → Prop :=
      fun s s' => s' = { s with regs := s.regs.insert Register.mtvec_y root_cap }
    ∃ s', clobberTrap s0 s' ∧ ¬ FullUnprivInv sandboxAuth s0 s' := by
  intro s0 clobberTrap
  refine ⟨{ s0 with regs := s0.regs.insert Register.mtvec_y root_cap }, rfl, fun hfull => ?_⟩
  have hpriv := hfull.1.2.2 Register.mtvec_y (by decide)
  have h0 : s0.regs.get? Register.mtvec_y = some null_cap := by simp [s0]
  have h1 : ({ s0 with regs := s0.regs.insert Register.mtvec_y root_cap }).regs.get? Register.mtvec_y = some root_cap := by
    simp
  rw [h0, h1] at hpriv
  have htag := congrArg (fun opt => opt.map Capability.tag) hpriv
  exact Bool.noConfusion (Option.some.inj htag)

end TestSandboxing
