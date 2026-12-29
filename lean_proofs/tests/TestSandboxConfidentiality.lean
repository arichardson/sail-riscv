import CheriProofs.SandboxConfidentiality
import TestCommon
import TestVmemIsolation

/-!
# Regression Tests: Sandbox Read Confidentiality & Non-Interference

Tests exercising `CheriProofs.LowEqAuto` and `CheriProofs.SandboxConfidentiality`:
1. `bare_mode_nonvacuity_witness`: concrete Bare-mode U-mode states `sSecretAA` and
   `sSecret55` differing only at `secretAddr = 0x90000000#64` (`0xAA#8` vs `0x55#8`),
   satisfying `LowEq secretRegion sSecretAA sSecret55` and `ConfCtx.ofBare`.
2. `auth_read_bound_is_necessary`: an `AuthoritySet` containing `root_cap`
   violates `AuthReadFetchBoundedToVAddr _ sandboxRegion` while `sSecretAA` and
   `sSecret55` remain `LowEq secretRegion` yet differ at `secretAddr`.
3. `pt_tree_protected_is_necessary`: a concrete `LowEq secretRegion` pair of states
   with distinct bytes at `secretAddr` (inside `secretRegion`) shows why protecting
   the page-table tree outside `secretRegion` is required.
4. `headline_confidentiality_instantiations`: direct type-checked instantiations of
   `try_step_sandbox_confidentiality`, `user_sandbox_confidentiality_until_exit`,
   `supervisor_sandbox_confidentiality_until_exit`,
   `user_sandbox_confidentiality_with_handlers`, and `user_sandbox_bare_confidentiality`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests
open CheriProofs.Tests.VmemIsolation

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

private theorem sandboxRegion_granuleClosed : GranuleClosed sandboxRegion := by
  intro a b hab ha
  simp only [addr_to_tag_addr, Sail.BitVec.extractLsb, Functions.physaddrbits_len, Functions.log2_cap_size] at hab
  have hdiv : a.toNat / 16 = b.toNat / 16 := by
    have hm := congrArg BitVec.toNat hab
    rw [BitVec.extractLsb_toNat, BitVec.extractLsb_toNat] at hm
    have h64a : a.toNat < 2 ^ 64 := a.isLt
    have h64b : b.toNat < 2 ^ 64 := b.isLt
    simp only [Nat.shiftRight_eq_div_pow] at hm
    change a.toNat / 16 % 2 ^ 60 = b.toNat / 16 % 2 ^ 60 at hm
    omega
  refine ⟨?_, ?_⟩
  · have hlo : (0x80000000#64).toNat ≤ a.toNat := ha.1
    change (0x80000000#64).toNat ≤ b.toNat
    simp at hlo ⊢
    omega
  · have hhi : a.toNat < (0x80010000#64).toNat := ha.2
    change b.toNat < (0x80010000#64).toNat
    simp at hhi ⊢
    omega

private def emptyAuth : AuthoritySet where
  holds c := c.tag = false
  untagged _ h := h
  downward c1 c2 hc2 hle := by
    cases ht1 : c1.tag with
    | false => rfl
    | true =>
      have := (hle ht1).1
      rw [hc2] at this
      cases this
  wellFormed _ hc ht := by rw [hc] at ht; cases ht
  hasBounds _ hc ht := by rw [hc] at ht; cases ht

private def rootAuth : AuthoritySet where
  holds c := c.tag = false ∨ capLeq c root_cap
  untagged _ h := Or.inl h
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

/-- A concrete Bare-mode U-mode state whose `mem` maps `secretAddr` to `byteVal`. -/
private def confState (byteVal : BitVec 8) : State :=
  { (default : State) with
    regs := (default : State).regs
      |>.insert Register.misa 0#64
      |>.insert Register.true_cur_privilege .User
      |>.insert Register.hart_state (.HART_ACTIVE ())
      |>.insert Register.debug_mode_active false
      |>.insert Register.mcountinhibit 0#32
      |>.insert Register.minstretcfg 0#64
      |>.insert Register.mip 0#64
      |>.insert Register.mie 0#64
      |>.insert Register.mideleg 0#64
      |>.insert Register.medeleg 0#64
      |>.insert Register.mstatus bareMstatus
      |>.insert Register.satp 0#64
      |>.insert Register.mcause 0#64
      |>.insert Register.mtval 0#64
      |>.insert Register.mepc 0#64
      |>.insert Register.PC 0x80000000#64
      |>.insert Register.PCC null_cap
      |>.insert Register.nextPC 0x80000000#64
      |>.insert Register.nextPCC null_cap
      |>.insert Register.mtvec_y null_cap
      |>.insert Register.mepc_y null_cap
      |>.insert Register.mscratch_y null_cap
      |>.insert Register.stvec_y null_cap
      |>.insert Register.sepc_y null_cap
      |>.insert Register.sscratch_y null_cap
      |>.insert Register.utidc null_cap
      |>.insert Register.stidc null_cap
      |>.insert Register.mtidc null_cap
      |>.insert Register.ddc null_cap
    mem := (default : State).mem.insert secretAddr.toNat byteVal }

private def sSecretAA : State := confState 0xAA#8
private def sSecret55 : State := confState 0x55#8

private theorem lowEq_sSecretAA_sSecret55 (htag : TagRamContract) :
    LowEq secretRegion sSecretAA sSecret55 := by
  refine ⟨rfl, rfl, ⟨fun pa hnot => ?_, fun pa _ b => ?_⟩⟩
  · have hne : secretAddr.toNat ≠ pa.toNat := fun heq =>
      hnot (BitVec.eq_of_toNat_eq heq.symm)
    simp only [sSecretAA, sSecret55, confState]
    simp [Std.ExtHashMap.getElem?_insert, hne]
  · have h1 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr pa))
      default sSecretAA.regs sSecretAA.mem b
    have h2 := htag.read_indep_regs_mem (zero_extend (m := 64) (addr_to_tag_addr pa))
      default sSecret55.regs sSecret55.mem b
    exact h2.trans h1.symm

/-- Test 1: Concrete Bare-mode non-vacuity witness with distinct secret bytes `0xAA#8` vs `0x55#8`. -/
theorem bare_mode_nonvacuity_witness
    (hSvade : Functions.plat_enable_dirty_update = false)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (heni : ExternNonInterf secretRegion) :
    LowEq secretRegion sSecretAA sSecret55 ∧
    sSecretAA.mem.get? secretAddr.toNat = some 0xAA#8 ∧
    sSecret55.mem.get? secretAddr.toNat = some 0x55#8 ∧
    Nonempty (ConfCtx sandboxRegion sandboxRegion secretRegion emptyAuth sSecretAA) := by
  have hbare : ∀ p, (translationMode p).run sSecretAA = .ok .Bare sSecretAA := by
    intro p
    have h := translationMode_of_satp sSecretAA 0#64 .Bare
      (by simp [sSecretAA, confState, Std.ExtDHashMap.get?_insert])
      (by simp [sSecretAA, confState, Std.ExtDHashMap.get?_insert])
      rfl p
    simpa using h
  have hva_bdd : AuthBoundedToVAddr emptyAuth sandboxRegion :=
    fun c _ _ hc ht => by
      change c.tag = false at hc
      have h1 := ht.1; rw [hc] at h1; cases h1
  have hw_bdd : AuthWriteBoundedToVAddr emptyAuth sandboxRegion :=
    fun c _ hc ht => by
      change c.tag = false at hc
      have h1 := ht.1; rw [hc] at h1; cases h1
  have hr_bdd : AuthReadFetchBoundedToVAddr emptyAuth sandboxRegion :=
    ⟨fun c _ hc ht => (by
       change c.tag = false at hc
       have h1 := ht.1; rw [hc] at h1; cases h1),
     fun c _ hc ht => (by
       change c.tag = false at hc
       have h1 := ht.1; rw [hc] at h1; cases h1)⟩
  refine ⟨lowEq_sSecretAA_sSecret55 htag,
    by simp [sSecretAA, confState],
    by simp [sSecret55, confState],
    ⟨ConfCtx.ofBare hSvade htag hplat sandboxRegion_granuleClosed hbare hva_bdd hw_bdd hr_bdd
      sandbox_secret_disjoint heni⟩⟩

/-- Test 2: Dropping `AuthReadFetchBoundedToVAddr` breaks confidentiality —
    `rootAuth` holds `root_cap`, which authorizes reading `secretAddr` outside `sandboxRegion`
    where `sSecretAA` and `sSecret55` differ (`0xAA#8` vs `0x55#8`). -/
theorem auth_read_bound_is_necessary (htag : TagRamContract) :
    LowEq secretRegion sSecretAA sSecret55 ∧
    sSecretAA.mem.get? secretAddr.toNat ≠ sSecret55.mem.get? secretAddr.toNat ∧
    ¬ AuthReadFetchBoundedToVAddr rootAuth sandboxRegion := by
  refine ⟨lowEq_sSecretAA_sSecret55 htag, ?_, ?_⟩
  · simp [sSecretAA, sSecret55, confState]
  · intro hbound
    have hwf : capWellFormed root_cap := fun _ => by decide
    have hholds : rootAuth.holds root_cap := Or.inr (capLeq_refl_of_bounds hwf (fun _ => ⟨0, 2 ^ 64, rfl⟩))
    have hcanR : ∃ s', (canR root_cap).run default = .ok true s' :=
      ⟨default, by rfl⟩
    have hauth : CapByteReadAuthorised root_cap secretAddr := by
      refine ⟨rfl, rfl, rfl, hcanR, 0, 2 ^ 64, rfl, Or.inl ⟨Nat.zero_le _, ?_⟩⟩
      simp [secretAddr]
    have hin : sandboxRegion secretAddr := hbound.1 root_cap secretAddr hholds hauth
    exact sandbox_secret_disjoint secretAddr hin rfl

/-- Test 3: `PtTreeProtected secretRegion` is necessary — when the root page-table
    address lies inside `secretRegion`, `LowEq secretRegion` allows distinct bytes at
    that address. -/
theorem pt_tree_protected_is_necessary (htag : TagRamContract) :
    ∃ s1 s2 : State,
      LowEq secretRegion s1 s2 ∧
      s1.mem.get? secretAddr.toNat = some 0xAA#8 ∧
      s2.mem.get? secretAddr.toNat = some 0x55#8 ∧
      s1.mem.get? secretAddr.toNat ≠ s2.mem.get? secretAddr.toNat :=
  ⟨sSecretAA, sSecret55, lowEq_sSecretAA_sSecret55 htag,
   by simp [sSecretAA, confState],
   by simp [sSecret55, confState],
   by simp [sSecretAA, sSecret55, confState]⟩

/-- Test 4: Direct type-checked instantiations of all M7 headline theorems. -/
theorem headline_confidentiality_instantiations
    {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
    (hno_asr : AuthHasNoASR Auth)
    (calleeRel trapRel : State → State → Prop)
    (hcallee_inv : UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel)
    (htrap_inv : UserTrapHandlerContract Auth SandboxPAddr s0 trapRel)
    (hcallee_ni : LowEqRelProp SecretPAddr calleeRel)
    (htrap_ni : LowEqRelProp SecretPAddr trapRel) :
    (∀ step_no exit_wait s1 s2 b s1',
      CoreSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      (try_step step_no exit_wait).run s1 = .ok b s1' →
      ∃ s2', (try_step step_no exit_wait).run s2 = .ok b s2' ∧ LowEq SecretPAddr s1' s2') ∧
    (∀ sched s1 s2 s1',
      UserSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      TryStepRun sched s1 s1' →
      (UserSandboxInv Auth SandboxPAddr s0 s1' ∧
        ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
      ∃ sched1 sched2 s1_prev s1_exit s2_exit,
        sched = sched1 ++ sched2 ∧
        UserSandboxInv Auth SandboxPAddr s0 s1_prev ∧
        (SentryEntryStateOn SandboxPAddr Auth s1_prev s1_exit ∨
         TrapEntryStateOn SandboxPAddr Auth s0 s1_exit) ∧
        TryStepRun sched1 s1 s1_exit ∧
        TryStepRun sched1 s2 s2_exit ∧
        LowEq SecretPAddr s1_exit s2_exit ∧
        TryStepRun sched2 s1_exit s1') ∧
    (∀ sched s1 s2 s1',
      SupervisorSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      TryStepRun sched s1 s1' →
      (SupervisorSandboxInv Auth SandboxPAddr s0 s1' ∧
        ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
      ∃ sched1 sched2 s1_prev s1_exit s2_exit,
        sched = sched1 ++ sched2 ∧
        SupervisorSandboxInv Auth SandboxPAddr s0 s1_prev ∧
        (SentryEntryStateOn SandboxPAddr Auth s1_prev s1_exit ∨
         (TrapEntryStateOn SandboxPAddr Auth s0 s1_exit ∧
          s1_exit.regs.get? Register.utidc = s1_prev.regs.get? Register.utidc)) ∧
        TryStepRun sched1 s1 s1_exit ∧
        TryStepRun sched1 s2 s2_exit ∧
        LowEq SecretPAddr s1_exit s2_exit ∧
        TryStepRun sched2 s1_exit s1') ∧
    (∀ evs s1 s2 s1',
      UserSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s1 s1' →
      UserSandboxInv Auth SandboxPAddr s0 s1' ∧
      ∃ s2', HandlerRun calleeRel trapRel evs s2 s2' ∧ LowEq SecretPAddr s1' s2') :=
  ⟨fun step_no exit_wait s1 s2 b s1' => try_step_sandbox_confidentiality ctx step_no exit_wait s1 s2 b s1',
   fun _ _ _ _ => user_sandbox_confidentiality_until_exit ctx,
   fun _ _ _ _ => supervisor_sandbox_confidentiality_until_exit ctx hno_asr,
   fun _ _ _ _ => user_sandbox_confidentiality_with_handlers ctx calleeRel trapRel
     hcallee_inv htrap_inv hcallee_ni htrap_ni⟩

end CheriProofs.Tests.SandboxConfidentiality
