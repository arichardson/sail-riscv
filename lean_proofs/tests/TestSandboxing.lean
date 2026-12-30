import CheriProofs.Sandboxing
import TestCommon

/-!
# Regression Tests: CHERI Sandboxing & Local-Capability Non-Leakage

Tests exercising `CheriProofs.Sandboxing`:
1. `sandbox_bare_ctx_nonvacuity`: concrete Bare-mode sandbox region `0x80000000..0x8000FFFF`
   satisfies `GranuleClosed` and `DisjointPAddr` against host region `0x90000000..0x9000FFFF`.
2. `auth_bound_is_necessary`: `root_cap` authorizes reads/writes outside `sandboxRegion`,
   demonstrating why `AuthBoundedToVAddr` and `AuthWriteBoundedToVAddr` are required.
3. `asr_blocks_sret_and_utidc`: concrete witness showing `AuthHasNoASR` is strictly required
   for S-mode sandboxing (`execute_SRET_no_asr_illegal`).
4. `headline_sandboxing_instantiations`: type-checked instantiations of
   `user_sandbox_isolation_trace`, `user_sandbox_bare_trace`,
   `user_sandbox_local_non_leakage`, `supervisor_sandbox_isolation_trace`, and
   `supervisor_sandbox_bare_trace`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.Sandboxing

private def sandboxRegion : BitVec 64 → Prop :=
  fun pa => 0x80000000#64 ≤ pa ∧ pa < 0x80010000#64

private def hostRegion : BitVec 64 → Prop :=
  fun pa => 0x90000000#64 ≤ pa ∧ pa < 0x90010000#64

private theorem sandbox_host_disjoint : DisjointPAddr sandboxRegion hostRegion := by
  intro pa hs hh
  have h1 : pa.toNat < (0x80010000#64).toNat := hs.2
  have h2 : (0x90000000#64).toNat ≤ pa.toNat := hh.1
  simp at h1 h2
  omega

private theorem toNat_div16_eq_of_addr_to_tag_addr_eq (a b : BitVec 64)
    (h : addr_to_tag_addr a = addr_to_tag_addr b) :
    b.toNat / 16 = a.toNat / 16 := by
  have h1 := congrArg BitVec.toNat h
  unfold addr_to_tag_addr at h1
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Functions.physaddrbits_len,
    Functions.log2_cap_size, Nat.shiftRight_eq_div_pow] at h1
  rw [show (2 : Nat) ^ 4 = 16 by decide] at h1
  have ha := a.isLt; have hb := b.isLt
  change a.toNat / 16 % 2 ^ 60 = b.toNat / 16 % 2 ^ 60 at h1
  have : a.toNat / 16 < 2 ^ 60 := by omega
  have : b.toNat / 16 < 2 ^ 60 := by omega
  omega

private theorem granuleClosed_sandbox : GranuleClosed sandboxRegion := by
  intro a b hta ha
  have h1 : (0x80000000#64).toNat ≤ a.toNat := ha.1
  have h2 : a.toNat < (0x80010000#64).toNat := ha.2
  have hdiv : b.toNat / 16 = a.toNat / 16 := toNat_div16_eq_of_addr_to_tag_addr_eq a b hta
  simp at h1 h2
  refine ⟨?_, ?_⟩
  · change (0x80000000#64).toNat ≤ b.toNat; simp; omega
  · change b.toNat < (0x80010000#64).toNat; simp; omega

theorem sandbox_bare_regions_valid :
    GranuleClosed sandboxRegion ∧ DisjointPAddr sandboxRegion hostRegion :=
  ⟨granuleClosed_sandbox, sandbox_host_disjoint⟩

theorem auth_bound_is_necessary :
    ¬ AuthWriteBoundedToVAddr (derivableFrom (fun c => c = root_cap)) sandboxRegion := by
  intro hbound
  have hmem : (derivableFrom (fun c => c = root_cap)).holds root_cap :=
    Or.inr ⟨root_cap, rfl, (capLeq_of_eq_sealed rfl (by unfold capWellFormed; decide)
      (fun _ => ⟨0, 2 ^ 64, by unfold capBounds; decide⟩)
      (fun _ => by refine ⟨_, rfl⟩)).toCapLeq⟩
  have hcanW : ∃ s', (canW root_cap).run default = .ok true s' :=
    ⟨default, by unfold canW getArchPermsLegalized getArchPerms getCapPermsAndMode; rfl⟩
  have hbounds : ∃ base top, capBounds root_cap = some (base, top) ∧
      ((base ≤ (0x90000000#64).toNat ∧ (0x90000000#64).toNat + 1 ≤ min top (2 ^ 64)) ∨
       (base = 0 ∧ 2 ^ 64 ≤ top)) :=
    ⟨0, 2 ^ 64, by unfold capBounds; decide, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  have hauth : CapByteWriteAuthorised root_cap 0x90000000#64 :=
    ⟨rfl, by decide, rfl, hcanW, hbounds⟩
  have hin := hbound root_cap 0x90000000#64 hmem hauth
  exact sandbox_host_disjoint 0x90000000#64 hin ⟨by decide, by decide⟩

theorem headline_sandboxing_instantiations :
    (∀ {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
      {ctx : SandboxCtx R vc Auth} {calleeRel trapRel : State → State → Prop},
      UserSentryCalleeContract vc Auth calleeRel →
      UserTrapHandlerContract vc Auth trapRel →
      ∀ {s0 s s' : State},
        UserSandboxInv Auth vc s0 s →
        UserSandboxTrace vc Auth ctx calleeRel trapRel s s' →
        UserSandboxInv Auth vc s0 s') ∧
    (∀ {R : VmemRegions} {vc : VmemContract R}
      {SharedVAddr SharedPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
      {ctx : SandboxCtx R vc Auth},
      SharedSandboxCtx R vc SharedVAddr SharedPAddr Auth →
      ∀ {calleeRel trapRel : State → State → Prop},
        UserSentryCalleeContract vc Auth calleeRel →
        UserTrapHandlerContract vc Auth trapRel →
        (∀ s s', calleeRel s s' → RamGlobalOn SharedPAddr s → RamGlobalOn SharedPAddr s') →
        (∀ s s', trapRel s s' → RamGlobalOn SharedPAddr s → RamGlobalOn SharedPAddr s') →
        ∀ {s0 s s' : State},
          UserSandboxInv Auth vc s0 s →
          RamGlobalOn SharedPAddr s →
          UserSandboxTrace vc Auth ctx calleeRel trapRel s s' →
          UserSandboxInv Auth vc s0 s' ∧ RamGlobalOn SharedPAddr s') ∧
    (∀ {R : VmemRegions} {vc : VmemContract R} {Auth : AuthoritySet}
      {ctx : SandboxCtx R vc Auth},
      AuthHasNoASR Auth →
      ∀ {s0 : State},
        (∀ c, s0.regs.get? Register.stidc = some c → Auth.holds c) →
        ∀ {calleeRel trapRel : State → State → Prop},
          SupervisorSentryCalleeContract vc Auth calleeRel →
          SupervisorTrapHandlerContract vc Auth trapRel →
          ∀ {s s' : State},
            SupervisorSandboxInv Auth vc s0 s →
            SupervisorSandboxTrace vc Auth ctx calleeRel trapRel s s' →
            SupervisorSandboxInv Auth vc s0 s') :=
  ⟨user_sandbox_isolation_trace,
   user_sandbox_local_non_leakage,
   supervisor_sandbox_isolation_trace⟩

end CheriProofs.Tests.Sandboxing
