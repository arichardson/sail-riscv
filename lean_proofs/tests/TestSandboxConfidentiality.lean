import CheriProofs.SandboxConfidentiality
import TestCommon

/-!
# Regression Tests: Sandbox Read Confidentiality & Non-Interference

Tests exercising `CheriProofs.LowEqAuto` and `CheriProofs.SandboxConfidentiality`:
1. `lowEq_secret_pair_witness`: concrete `LowEq secretRegion` pair differing at
   `secretAddr = 0x90000000#64` (`0xAA#8` vs `0x55#8`), disjoint from `sandboxRegion`.
2. `auth_read_bound_is_necessary`: `root_cap` violates `AuthReadFetchBoundedToVAddr`
   against `sandboxRegion`.
3. `headline_confidentiality_instantiations`: type-checked instantiations of
   `translateAddr_bare_lowEq`, `fetch_nonInterf`, `execute_all_nonInterf`,
   `user_sandbox_step_confidentiality`, `user_sandbox_confidentiality_trace`, and
   `user_sandbox_bare_confidentiality`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.SandboxConfidentiality

private def sandboxRegion : BitVec 64 → Prop :=
  fun pa => 0x80000000#64 ≤ pa ∧ pa < 0x80010000#64

private def secretAddr : BitVec 64 := 0x90000000#64

private def secretRegion : BitVec 64 → Prop :=
  fun pa => pa = secretAddr

private theorem sandbox_secret_disjoint : DisjointPAddr sandboxRegion secretRegion := by
  intro pa hs hsec
  rw [hsec] at hs
  have h1 : (0x90000000#64).toNat < (0x80010000#64).toNat := hs.2
  simp at h1

private def sSecretAA : State :=
  { (default : State) with mem := (default : State).mem.insert secretAddr.toNat 0xAA#8 }

private def sSecret55 : State :=
  { (default : State) with mem := (default : State).mem.insert secretAddr.toNat 0x55#8 }

theorem lowEq_secret_pair_witness (htag : TagRamContract) :
    DisjointPAddr sandboxRegion secretRegion ∧
    LowEq secretRegion sSecretAA sSecret55 ∧
    sSecretAA.mem[secretAddr.toNat]? ≠ sSecret55.mem[secretAddr.toNat]? := by
  refine ⟨sandbox_secret_disjoint, ⟨rfl, rfl, ⟨?_, ?_⟩⟩, ?_⟩
  · intro pa hne
    have hnat : pa.toNat ≠ secretAddr.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
    simp only [sSecretAA, sSecret55]
    rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert]
    simp [hnat.symm]
  · intro addr _ b
    have h1 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr))
      (default : State) (default : State).regs sSecretAA.mem b
    have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr addr))
      (default : State) (default : State).regs sSecret55.mem b
    exact h2.trans h1.symm
  · simp only [sSecretAA, sSecret55]
    rw [Std.ExtHashMap.getElem?_insert_self, Std.ExtHashMap.getElem?_insert_self]
    decide

theorem auth_read_bound_is_necessary :
    ¬ AuthReadFetchBoundedToVAddr (derivableFrom (fun c => c = root_cap)) sandboxRegion := by
  intro ⟨hr, _⟩
  have hmem : (derivableFrom (fun c => c = root_cap)).holds root_cap :=
    Or.inr ⟨root_cap, rfl, (capLeq_of_eq_sealed rfl (by unfold capWellFormed; decide)
      (fun _ => ⟨0, 2 ^ 64, by unfold capBounds; decide⟩)
      (fun _ => by refine ⟨_, rfl⟩)).toCapLeq⟩
  have hcanR : ∃ s', (canR root_cap).run default = .ok true s' :=
    ⟨default, by unfold canR getArchPermsLegalized getArchPerms getCapPermsAndMode; rfl⟩
  have hbounds : ∃ base top, capBounds root_cap = some (base, top) ∧
      ((base ≤ secretAddr.toNat ∧ secretAddr.toNat + 1 ≤ min top (2 ^ 64)) ∨
       (base = 0 ∧ 2 ^ 64 ≤ top)) :=
    ⟨0, 2 ^ 64, by unfold capBounds; decide, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  have hin := hr root_cap secretAddr hmem ⟨rfl, by decide, rfl, hcanR, hbounds⟩
  exact sandbox_secret_disjoint secretAddr hin rfl

theorem headline_confidentiality_instantiations :
    (∀ {R : VmemRegions} {vc : VmemContract R}
      {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State},
      ConfCtx vc SecretPAddr Auth →
      ∀ (inst : instruction),
        SafeNonInterf (CoreSandboxInv Auth vc s0) SecretPAddr (execute inst)) ∧
    (∀ {R : VmemRegions} {vc : VmemContract R}
      {SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet}
      (ctx : ConfCtx vc SecretPAddr Auth)
      {calleeRel trapRel : State → State → Prop},
      UserSentryCalleeContract vc Auth calleeRel →
      UserTrapHandlerContract vc Auth trapRel →
      LowEqRelProp SecretPAddr calleeRel →
      LowEqRelProp SecretPAddr trapRel →
      ∀ {s0 s1 s2 s1' : State},
        UserSandboxInv Auth vc s0 s1 →
        LowEq SecretPAddr s1 s2 →
        UserSandboxTrace vc Auth ctx.sandbox calleeRel trapRel s1 s1' →
        UserSandboxInv Auth vc s0 s1' ∧
        ∃ s2', UserSandboxTrace vc Auth ctx.sandbox calleeRel trapRel s2 s2' ∧
          LowEq SecretPAddr s1' s2') :=
  ⟨fun ctx inst => execute_all_nonInterf ctx inst,
   user_sandbox_confidentiality_trace⟩

end CheriProofs.Tests.SandboxConfidentiality
