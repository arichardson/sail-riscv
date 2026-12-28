/-
  Tests.TestSentryDiscipline
  ==========================
  Regression tests for `JALR_capmode` sentry invocation discipline.

  Main theorem under test:
    - `CheriProofs.cheri_jalr_sentry_discipline` (`CheriProofs/SentryDiscipline.lean`)

  Injects realistic bugs into `JALR_capmode` covering:
    1. Replacing `setCapAddrChecked` with `setCapAddr` (tag escape on sealed sentry).
    2. Dropping the `rs1_cap.address[0] == 0` check (unsealing odd-addressed sentry).
    3. Dropping the `off == 0` check (unsealing sentry with non-zero immediate offset).
    4. Checking the wrong `address` bit or bypassing sentry unsealing guards.

  See also `tests/negative/TestJalrBugRejected.lean` for the negative compile-failure
  test where Lean rejects the `JALR_capmode` proof at the exact `setCapAddr` bug site.
-/

import TestCommon
import CheriProofs.SentryDiscipline

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.SentryDiscipline

/-- Shared `JALR_capmode` prefix parameterized by the target-PCC tail. -/
private abbrev jalrWithTail (tail : Capability → BitVec 64 → BitVec 64 → SailM ExecutionResult)
    (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult := do
  let rs1_cap ← do (rY_bits rs1)
  let off : xlenbits := (sign_extend (m := 64) imm)
  let newPC := (BitVec.update (rs1_cap.address + off) 0 0#1)
  if ((← ((pure ((BitVec.access newPC 1) == 1#1)) <&&> (do
       (pure (Functions.not (← (currentlyEnabled extension.Ext_Zca))))))) : Bool)
  then (pure (ExecutionResult.Memory_Exception ((virtaddr.Virtaddr newPC), (ExceptionType.E_Fetch_Addr_Align ()))))
  else do
    let (success, linkCap) ← do (setCapAddr (← readReg Register.PCC) (← readReg Register.nextPC))
    sail_assert success "Link cap should always be representable."
    sail_assert (Functions.not (capIsSealed linkCap)) "Link cap should always be unsealed"
    (wY_bits rd (sealCap linkCap))
    (set_next_pc newPC)
    tail rs1_cap off newPC

private theorem jalr_prefix_eval {addr newPC : BitVec 64} {imm : BitVec 12}
    (tail : Capability → BitVec 64 → BitVec 64 → SailM ExecutionResult)
    (hpc : BitVec.update ((sentryAt addr).address + sign_extend (m := 64) imm) 0 0#1 = newPC)
    (hbit1 : (BitVec.access newPC 1 == 1#1) = false)
    (hv : validAddr newPC = true := by rw [validAddr_eq_bv_test]; decide) :
    (jalrWithTail tail imm (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run (testState addr) =
    (tail (sentryAt addr) (sign_extend (m := 64) imm) newPC).run
      { testState addr with regs := (testState addr).regs.insert Register.nextPC newPC } := by
  unfold jalrWithTail; simp only [Bind.bind, EStateM.run, EStateM.bind]
  rw [rY_bits_x1_eval (testState_get_x1 addr)]; dsimp only; rw [hpc]
  simp only [hbit1, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  rw [readReg_app (testState_get_PCC addr)]; dsimp only
  rw [readReg_app (testState_get_nextPC addr)]; dsimp only
  have hset1 : (setCapAddr pccCap 4#64) (testState addr) = .ok (true, { pccCap with address := 4#64 }) (testState addr) := rfl
  rw [hset1]; dsimp only
  simp only [sail_assert, PreSail.sail_assert, capIsSealed, Functions.not, pccCap, root_cap, null_cap,
             Bool.not_false, ↓reduceIte, Pure.pure, EStateM.pure]
  have hw0 : ∀ c, (wY_bits (regidx.Regidx 0#5) c) (testState addr) = .ok () (testState addr) := fun _ => rfl
  have hnpc : (set_next_pc newPC) (testState addr) =
      .ok () { testState addr with regs := (testState addr).regs.insert Register.nextPC newPC } := by
    unfold set_next_pc; rw [validAddr_convertInvalidAddrBits_eq newPC hv]; rfl
  rw [hw0]; dsimp only; rw [hnpc]

/-- **Injected Bug #1 (`JALR_capmode`)**: uses `setCapAddr` directly instead of
    `setCapAddrChecked`, failing to clear the tag when jumping with non-zero offset
    on a sealed sentry. -/
def execute_JALR_capmode_buggy_no_tag_clear : BitVec 12 → regidx → regidx → SailM ExecutionResult :=
  jalrWithTail fun rs1_cap off newPC => do
    let newPCC := if ((off == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1))
                  then unsealCap rs1_cap else rs1_cap
    let (_, escapedPCC) ← setCapAddr newPCC newPC
    set_next_pcc escapedPCC
    pure RETIRE_SUCCESS

theorem buggy_jalr_no_tag_clear_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_no_tag_clear imm rs1 rd).run s = .ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1000#64
  let escaped := { sentryAt 0x1000#64 with address := 0x1004#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1004#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_no_tag_clear 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_no_tag_clear
    refine (jalr_prefix_eval (addr := 0x1000#64) (newPC := 0x1004#64) (imm := 4#12) _ rfl rfl).trans ?_
    have hoff : (sign_extend (m := 64) 4#12 == zeros (n := 64)) = false := rfl
    simp only [hoff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    have hset : (setCapAddr (sentryAt 0x1000#64) 0x1004#64) s1 = .ok (true, escaped) s1 := rfl
    rw [hset]; dsimp only; rw [set_next_pcc_eval s1 (b := 0) (t := 2 ^ 64) (by decide)]; rfl
  rcases (hspec (testAuth 0x1000#64) s0 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2
    (testState_unprivInv 0x1000#64 rfl) hrun).1 Register.nextPCC escaped (regs_get_insert_self _ _ _) with hhold | ⟨h0, _⟩
  · exact absurd (testAuth_global_must_keep_sentry hhold rfl rfl).2 (by decide)
  · cases h0

/-- **Injected Bug #2 (`JALR_capmode`)**: drops `rs1_cap.address[0] == 0#1` from
    the sentry unseal guard. -/
def execute_JALR_capmode_buggy_odd_sentry : BitVec 12 → regidx → regidx → SailM ExecutionResult :=
  jalrWithTail fun rs1_cap off newPC => do
    let newPCC := if (off == zeros (n := 64)) then unsealCap rs1_cap else rs1_cap
    set_next_pcc (← setCapAddrChecked newPCC newPC false)
    pure RETIRE_SUCCESS

theorem buggy_jalr_odd_sentry_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_odd_sentry imm rs1 rd).run s = .ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1001#64
  let escaped := { unsealCap (sentryAt 0x1001#64) with address := 0x1000#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1000#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_odd_sentry 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_odd_sentry
    refine (jalr_prefix_eval (addr := 0x1001#64) (newPC := 0x1000#64) (imm := 0#12) _ rfl rfl).trans ?_
    have hoff : (sign_extend (m := 64) 0#12 == zeros (n := 64)) = true := rfl
    simp only [hoff, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    have hset : (setCapAddrChecked (unsealCap (sentryAt 0x1001#64)) 0x1000#64 false) s1 = .ok escaped s1 := rfl
    rw [hset]; dsimp only; rw [set_next_pcc_eval s1 (b := 0) (t := 2 ^ 64) (by decide)]; rfl
  rcases (hspec (testAuth 0x1001#64) s0 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2
    (testState_unprivInv 0x1001#64 rfl) hrun).1 Register.nextPCC escaped (regs_get_insert_self _ _ _) with
      hhold | ⟨_, _, c_s, hcs, ht_cs, _, hbit0, _, hle_cs⟩
  · cases (testAuth_global_must_keep_sentry hhold rfl rfl).1
  · have hcs_g : c_s.g = 1#1 := (by decide : ∀ x : BitVec 1, (1#1 : BitVec 1).toNat ≤ x.toNat → x = 1#1) c_s.g (hle_cs rfl).2.2.2.2.2.1
    rw [(testAuth_global_must_keep_sentry hcs ht_cs hcs_g).2] at hbit0; cases hbit0

/-- **Injected Bug #3 (`JALR_capmode`)**: drops `off == zeros()` from the sentry
    unseal guard. -/
def execute_JALR_capmode_buggy_nonzero_imm : BitVec 12 → regidx → regidx → SailM ExecutionResult :=
  jalrWithTail fun rs1_cap _ newPC => do
    let newPCC := if (BitVec.access rs1_cap.address 0 == 0#1) then unsealCap rs1_cap else rs1_cap
    set_next_pcc (← setCapAddrChecked newPCC newPC false)
    pure RETIRE_SUCCESS

theorem buggy_jalr_nonzero_imm_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_nonzero_imm imm rs1 rd).run s = .ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1000#64
  let escaped := { unsealCap (sentryAt 0x1000#64) with address := 0x1004#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1004#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_nonzero_imm 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_nonzero_imm
    refine (jalr_prefix_eval (addr := 0x1000#64) (newPC := 0x1004#64) (imm := 4#12) _ rfl rfl).trans ?_
    have hbit0 : (BitVec.access (sentryAt 0x1000#64).address 0 == 0#1) = true := rfl
    simp only [hbit0, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    have hset : (setCapAddrChecked (unsealCap (sentryAt 0x1000#64)) 0x1004#64 false) s1 = .ok escaped s1 := rfl
    rw [hset]; dsimp only; rw [set_next_pcc_eval s1 (b := 0) (t := 2 ^ 64) (by decide)]; rfl
  rcases (hspec (testAuth 0x1000#64) s0 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2
    (testState_unprivInv 0x1000#64 rfl) hrun).1 Register.nextPCC escaped (regs_get_insert_self _ _ _) with hhold | ⟨h0, _⟩
  · cases (testAuth_global_must_keep_sentry hhold rfl rfl).1
  · cases h0

/-- Definitional check ensuring `jalrWithTail` never drifts from the Sail-generated
    `execute_JALR_capmode` prefix. -/
example :
    jalrWithTail
      (fun rs1_cap off newPC => do
        let newPCC :=
          if ((off == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1)) = true
          then unsealCap rs1_cap
          else rs1_cap
        set_next_pcc (← setCapAddrChecked newPCC newPC false)
        pure RETIRE_SUCCESS)
      = execute_JALR_capmode := rfl

/-- **Injected Bug #4 (`JALR_capmode`)**: unseals with `imm = 0` and even address,
    but jumps to `newPC + 4#64` instead of the sentry's exact entry address `rs1.address`.
    Only the `v.address = c1.address` conjunct in `UnsealedSentryFrom` catches this! -/
def execute_JALR_capmode_buggy_offset_entry : BitVec 12 → regidx → regidx → SailM ExecutionResult :=
  jalrWithTail fun rs1_cap off newPC => do
    let newPCC :=
      if ((off == zeros (n := 64)) && (BitVec.access rs1_cap.address 0 == 0#1)) = true
      then unsealCap rs1_cap
      else rs1_cap
    set_next_pcc (← setCapAddrChecked newPCC (newPC + 4#64) false)
    pure RETIRE_SUCCESS

theorem buggy_jalr_offset_entry_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_offset_entry imm rs1 rd).run s = .ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1000#64
  let escaped := { unsealCap (sentryAt 0x1000#64) with address := 0x1004#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1000#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_offset_entry 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_offset_entry
    refine (jalr_prefix_eval (addr := 0x1000#64) (newPC := 0x1000#64) (imm := 0#12) _ rfl rfl).trans ?_
    have hguard : ((sign_extend (m := 64) 0#12 == zeros (n := 64)) &&
        (BitVec.access (sentryAt 0x1000#64).address 0 == 0#1)) = true := rfl
    simp only [hguard, ↓reduceIte, Bind.bind, EStateM.run, EStateM.bind]
    have hset : (setCapAddrChecked (unsealCap (sentryAt 0x1000#64)) (0x1000#64 + 4#64) false) s1 =
        .ok escaped s1 := rfl
    rw [hset]; dsimp only; rw [set_next_pcc_eval s1 (b := 0) (t := 2 ^ 64) (by decide)]; rfl
  rcases (hspec (testAuth 0x1000#64) s0 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2
    (testState_unprivInv 0x1000#64 rfl) hrun).1 Register.nextPCC escaped (regs_get_insert_self _ _ _) with
      hhold | ⟨_, _, c_s, hcs, ht_cs, _, _, haddr, hle_cs⟩
  · cases (testAuth_global_must_keep_sentry hhold rfl rfl).1
  · have hcs_g : c_s.g = 1#1 :=
      (by decide : ∀ x : BitVec 1, (1#1 : BitVec 1).toNat ≤ x.toNat → x = 1#1) c_s.g (hle_cs rfl).2.2.2.2.2.1
    rw [(testAuth_global_must_keep_sentry hcs ht_cs hcs_g).2] at haddr
    exact (by rw [convertInvalidAddrBits_eq_bv_test]; decide : (0x1004#64 : BitVec 64) ≠ convertInvalidAddrBits 0x1000#64) haddr

end CheriProofs.Tests.SentryDiscipline
