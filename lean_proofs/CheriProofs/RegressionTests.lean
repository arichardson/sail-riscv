/-
  CheriProofs.RegressionTests
  ===========================
  Formal mutation / bug-injection regression tests: for each of 17 realistic or
  historical bugs, we prove the formal negation (`¬ ...`) of our security property
  by executing the Sail monad on a concrete exploit state.
-/

import CheriProofs.MainTheorems
import CheriProofs.CsrAndTraps
import CheriProofs.IntegrityAndMemChecks
import CheriProofs.LoadStoreAndPte
import CheriProofs.NoMalformedTag

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs.RegressionTests

/-! ### 1. Shared Exploit Fixtures & Symbolic Evaluation Helpers -/

private def pccCap : Capability := { root_cap with g := 0#1 }
private def sentryAt (addr : BitVec 64) : Capability := sealCap { root_cap with address := addr }
private def testAuth (addr : BitVec 64) : AuthoritySet := derivableFrom (fun c => c = pccCap ∨ c = sentryAt addr)

private def singleRegState (r : Register) (v : RegisterType r) : State :=
  { (default : State) with regs := (∅ : Std.ExtDHashMap Register RegisterType).insert r v }

private def testState (addr : BitVec 64) : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PCC pccCap).insert
      Register.nextPC 4#64).insert Register.x1 (sentryAt addr)).insert
      Register.x2 { null_cap with address := 0x2000#64 }
  { (default : State) with regs := regs }

private theorem regs_get_insert_self (m : Std.ExtDHashMap Register RegisterType)
    (r : Register) (v : RegisterType r) : (m.insert r v).get? r = some v := by
  rw [Std.ExtDHashMap.get?_insert]; simp

private theorem singleRegState_get (r : Register) (v : RegisterType r) :
    (singleRegState r v).regs.get? r = some v := regs_get_insert_self _ r v

private theorem capWellFormed_pccCap : capWellFormed pccCap := fun _ => by decide

private theorem capWellFormed_sentryAt (addr : BitVec 64) : capWellFormed (sentryAt addr) := fun _ => by
  simp [sentryAt, sealCap, root_cap, null_cap, capIsMalformed, boundsMalformed, permsMalformed,
        capReservedValid, ap_p_valid_bits, root_ap_p, Functions.cap_max_E,
        Functions.cap_mantissa_width, Functions.cap_use_LE]; decide

private theorem testState_unprivInv (addr : BitVec 64) (hbt_s : capBounds (sentryAt addr) = some (0, 2 ^ 64)) :
    UnprivInv (testAuth addr) (testState addr) (testState addr) := by
  refine ⟨fun r v hget => ?_, fun r v hget => ?_, fun _ _ => rfl⟩
  · unfold testState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact (testAuth addr).untagged _ rfl
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨sentryAt addr, Or.inr rfl, capLeq_refl_of_bounds (capWellFormed_sentryAt addr) (fun _ => ⟨0, 2 ^ 64, hbt_s⟩)⟩
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
            exact ⟨Or.inr ⟨pccCap, Or.inl rfl,
              capLeq_refl_of_bounds capWellFormed_pccCap (fun _ => ⟨0, 2 ^ 64, show capBounds pccCap = some (0, 2 ^ 64) from rfl⟩)⟩,
              fun _ => rfl⟩
          · simp at hget
  · unfold testState at hget
    rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact capCanonical_null_cap
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
      · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
        · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; trivial
        · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
          · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget; exact capCanonical_root_cap
          · simp at hget

private theorem testAuth_global_must_keep_sentry {addr : BitVec 64} {v : Capability}
    (hv : (testAuth addr).holds v) (ht : v.tag = true) (hg : v.g = 1#1) :
    v.sealed = true ∧ v.address = addr := by
  rcases hv with h0 | ⟨s, hs, hle⟩
  · rw [h0] at ht; cases ht
  · rcases hs with rfl | rfl
    · have := (hle ht).2.2.2.2.2.1; simp [pccCap, hg] at this
    · have h := (hle ht).2.2.2.2.2.2 rfl
      exact ⟨h.1, h.2.1⟩

private theorem readReg_app {r : Register} {s : State} {v : RegisterType r}
    (h : s.regs.get? r = some v) : (readReg r) s = .ok v s := readReg_eval h

private theorem rY_bits_x1_eval {s : State} {c : Capability} (h : s.regs.get? Register.x1 = some c) :
    (rY_bits (regidx.Regidx 1#5)) s = .ok c s := readReg_app h
private theorem rY_bits_x2_eval {s : State} {c : Capability} (h : s.regs.get? Register.x2 = some c) :
    (rY_bits (regidx.Regidx 2#5)) s = .ok c s := readReg_app h
private theorem rX_bits_x2_eval {s : State} {c : Capability} (h : s.regs.get? Register.x2 = some c) :
    (rX_bits (regidx.Regidx 2#5)) s = .ok c.address s := by
  change (EStateM.bind (readReg Register.x2) (fun a => EStateM.pure (regval_from_reg a))) s = _
  simp only [EStateM.bind, EStateM.pure]; rw [readReg_app h]; rfl

private theorem set_next_pcc_eval {c : Capability} {b t : Nat} (s : State) (hb : capBounds c = some (b, t)) :
    (set_next_pcc c) s = .ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  have hgb : (getCapBounds c).run s = .ok (some (b, t)) s := by
    unfold capBounds at hb
    cases h : (getCapBounds c).run default with
    | error _ _ => rw [h] at hb; cases hb
    | ok opt s' => rw [h] at hb; subst hb; exact (pureSail_getCapBounds c).transfer h s
  have hbi : (capBoundsInfinite c).run s = .ok (decodedBoundsInfinite b t) s := by
    unfold capBoundsInfinite; rw [esm_bind_ok hgb]; rfl
  have h1 : (Pure.pure (Functions.not ((c.address != c.address) && capIsSealed c)) <&&>
      (do Pure.pure ((← capBoundsInfinite c) || (true || (sys_cheri_accurate_tag_clearing && Functions.not (c.address != c.address)))))).run s =
      .ok true s := by
    simp only [bne_self_eq_false, Bool.false_and, Functions.not, Bool.not_false, andM, toBool,
               pure_bind, esm_bind_ok hbi, Bool.true_or, Bool.or_true]; rfl
  change (set_next_pcc c).run s = _
  unfold set_next_pcc convertInvalidAddrCap convertInvalidAddrBits validAddr
  simp only [bind_assoc]; rw [esm_bind_ok h1]
  simp only [Functions.not, Bool.not_true, clearTagIf, Bool.not_false, Bool.and_true, pure_bind]; rfl

private theorem testState_get_x1 (addr : BitVec 64) : (testState addr).regs.get? Register.x1 = some (sentryAt addr) := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
private theorem testState_get_x2 (addr : BitVec 64) : (testState addr).regs.get? Register.x2 = some { null_cap with address := 0x2000#64 } :=
  regs_get_insert_self _ _ _
private theorem testState_get_PCC (addr : BitVec 64) : (testState addr).regs.get? Register.PCC = some pccCap := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]
private theorem testState_get_nextPC (addr : BitVec 64) : (testState addr).regs.get? Register.nextPC = some 4#64 := by
  unfold testState; simp [Std.ExtDHashMap.get?_insert]

/-- Shared `JALR_capmode` prefix parameterized by the target-PCC tail (used by Bugs 1–3). -/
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
    (hbit1 : (BitVec.access newPC 1 == 1#1) = false) :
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
      .ok () { testState addr with regs := (testState addr).regs.insert Register.nextPC newPC } := rfl
  rw [hw0]; dsimp only; rw [hnpc]

/-! ### 2. Bugs 1–3 — JALR Sentry Discipline & Tag Escape -/

/-- **BUGGY `JALR_capmode` #1**: uses `setCapAddr` directly instead of `setCapAddrChecked`. -/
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

/-- **BUGGY `JALR_capmode` #2**: drops `rs1_cap.address[0] == 0#1` from the sentry check. -/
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
      hhold | ⟨_, c_s, hcs, ht_cs, _, hbit0, _, hle_cs⟩
  · cases (testAuth_global_must_keep_sentry hhold rfl rfl).1
  · have hcs_g : c_s.g = 1#1 := (by decide : ∀ x : BitVec 1, (1#1 : BitVec 1).toNat ≤ x.toNat → x = 1#1) c_s.g (hle_cs rfl).2.2.2.2.2.1
    rw [(testAuth_global_must_keep_sentry hcs ht_cs hcs_g).2] at hbit0; cases hbit0

/-- **BUGGY `JALR_capmode` #3**: drops `off == zeros()` from the sentry check. -/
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

/-! ### 3. Bugs 4–7 — `YADDRW`, `YHIW`, `YSEALE` (PR #58), `YMODEW` (`30c6654`) -/

def execute_YADDRW_buggy (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let (_, escaped) ← setCapAddr (← rY_bits rs1) (← rX_bits rs2)
  wY_bits rd escaped; pure RETIRE_SUCCESS

theorem buggy_yaddrw_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx),
        PreservesInv (UnprivInv Auth s0) (execute_YADDRW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 := testState 0x1000#64
  let escaped := { sentryAt 0x1000#64 with address := 0x2000#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.x3 escaped }
  have hrun : (execute_YADDRW_buggy (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YADDRW_buggy; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (testState_get_x1 0x1000#64)]; dsimp only
    rw [rX_bits_x2_eval (testState_get_x2 0x1000#64)]; dsimp only
    rw [show (setCapAddr (sentryAt 0x1000#64) 0x2000#64) s0 = .ok (true, escaped) s0 from rfl]; rfl
  have hpost := (hspec (testAuth 0x1000#64) s0 (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)
    s0 _ s1 (testState_unprivInv 0x1000#64 rfl) hrun).1
  exact absurd (testAuth_global_must_keep_sentry (hpost.1 Register.x3 escaped (regs_get_insert_self _ _ _)) rfl rfl).2 (by decide)

def execute_YHIW_buggy (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let lo ← rX_bits rs1; let hi ← rX_bits rs2
  wY_bits rd (bitsToCap true (hi +++ lo)); pure RETIRE_SUCCESS

theorem buggy_yhiw_breaks_well_formedness :
    ¬ (∀ (rd rs1 rs2 : regidx), PreservesWF (execute_YHIW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 := singleRegState Register.x2 { null_cap with address := BitVec.allOnes 64 }
  have hwf0 : StateWellFormed s0 := fun r v hget => by
    unfold s0 singleRegState at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr := eq_of_beq h; subst hr; cases hget; exact fun ht => by cases ht
    · simp at hget
  let forged := bitsToCap true (BitVec.allOnes 64 +++ 0#64)
  let s1 := { s0 with regs := s0.regs.insert Register.x1 forged }
  have hrun : (execute_YHIW_buggy (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5)).run s0 = .ok RETIRE_SUCCESS s1 := by
    unfold execute_YHIW_buggy; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [show (rX_bits (regidx.Regidx 0#5)) s0 = .ok 0#64 s0 from rfl]; dsimp only
    rw [rX_bits_x2_eval (singleRegState_get _ _)]; rfl
  have hwf' := (hspec (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5) s0 _ s1 hwf0 hrun).1
  exact absurd (hwf' Register.x1 forged (regs_get_insert_self _ _ _) rfl) (by decide)

private def malformedTaggedCap : Capability := { root_cap with reserved_0 := 1#15 }

def execute_YSEALE_buggy_pr58 (rd rs2 : regidx) : SailM ExecutionResult := do
  let rs2_cap ← rY_bits rs2
  wY_bits rd (sealCap (clearTagIf rs2_cap (capIsSealed rs2_cap))); pure RETIRE_SUCCESS

theorem buggy_yseale_malformed_caught :
    ¬ (∀ (rd rs2 : regidx), DestCapWF rd (execute_YSEALE_buggy_pr58 rd rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let resCap := sealCap malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 resCap }
  have hrun : (execute_YSEALE_buggy_pr58 (regidx.Regidx 2#5) (regidx.Regidx 1#5)).run s0 = .ok RETIRE_SUCCESS s1 := by
    unfold execute_YSEALE_buggy_pr58; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) s0 RETIRE_SUCCESS s1 hrun resCap s1
    (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

def execute_YMODEW_buggy_30c6654 (rd rs1 rs2 : regidx) : SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let mode := pointer_mode_encdec_backwards (BitVec.access (← rX_bits rs2) 0)
  let newCap ← if (← canX rs1_cap) then setCapMode (clearTagIf rs1_cap (capIsSealed rs1_cap)) mode
               else pure (clearTagIf rs1_cap (capIsSealed rs1_cap))
  wY_bits rd newCap; pure RETIRE_SUCCESS

theorem buggy_ymodew_malformed_caught :
    ¬ (∀ (rd rs1 rs2 : regidx), DestCapWF rd (execute_YMODEW_buggy_30c6654 rd rs1 rs2)) := by
  intro hspec
  let s0 := singleRegState Register.x1 malformedTaggedCap
  let s1 := { s0 with regs := s0.regs.insert Register.x2 malformedTaggedCap }
  have hrun : (execute_YMODEW_buggy_30c6654 (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      .ok RETIRE_SUCCESS s1 := by
    unfold execute_YMODEW_buggy_30c6654; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_eval (singleRegState_get _ _)]; dsimp only
    rw [show (rX_bits (regidx.Regidx 0#5)) s0 = .ok 0#64 s0 from rfl]; dsimp only
    rw [show (canX malformedTaggedCap) s0 = .ok false s0 from
      (pureSail_canX malformedTaggedCap).transfer (s := default) rfl s0]; rfl
  exact absurd (hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 RETIRE_SUCCESS s1 hrun
    malformedTaggedCap s1 (rY_bits_x2_eval (regs_get_insert_self _ _ _)) rfl) (by decide)

/-! ### 4. Bugs 8–12 — CBO (PR #51), AMOSWAP PTE (PR #44), Perms (PR #34/#43), REAL `mtvec` -/

def anyByteInCapBounds_buggy_pr51 (cap : Capability) (addr : BitVec 64) (size : Nat) : SailM Bool := do
  sail_assert (size >b 0) "size > 0"
  match ← getCapBounds cap with
  | none => pure false
  | some (base, top) =>
    let a := BitVec.toNatInt addr
    pure (((a <b (top : Int)) && ((a + (size : Int)) >b (base : Int))) || decodedBoundsInfinite base top)

private def zeroLenCap : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0x1000#14, T := 0x1000#14, address := 0x1000#64 }

theorem buggy_anyByteInCapBounds_zero_len_caught :
    ¬ (∀ (cap : Capability) (addr : BitVec 64) (size base : Nat),
        size > 0 → capBounds cap = some (base, base) → base < 2 ^ 64 →
        ∀ s res s', (anyByteInCapBounds_buggy_pr51 cap addr size).run s = .ok res s' → res = false) := by
  intro hspec
  cases hspec zeroLenCap 0x0FF8#64 64 0x1000 (by decide) (by decide) (by decide) default true default rfl

def pte_permission_ok_buggy_pr44 (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ptw : ext_ptw) : SailM (Bool × ext_ptw) := do
  let non_cheri_page_ok := (← pte_rwxu_permission_ok ac priv mxr do_sum pte) &&
    (plat_enable_dirty_update || (((_get_PTE_Flags_A pte) == 1#1) && (((_get_PTE_Flags_D pte) == 1#1) || Functions.not (isWriteAc ac))))
  let pte_u_ok ← match (ac, priv) with
    | (_, Privilege.User) => pure (_get_PTE_Flags_U pte == 1#1)
    | (AccessType.InstructionFetch (), Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1)
    | (_, Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1 || do_sum)
    | (_, Privilege.Machine) => internal_error "buggy_pr44" 0 "m-mode"
  let (cap_load_behaviour, cheri_page_fault) ← match ext with
    | some ext =>
      if (_get_Mstatus_YRGE (← readReg Register.mstatus)) == 0#1 then pure (.CapLoadOk, none)
      else
        let pte_rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
        if isTaggedWrite ac then
          pure (.CapLoadOk, if pte_u_ok && (_get_PTE_RVY_SVYRG_YW pte_rvy == 0#1) then some .CheriPage_St else none)
        else if isTaggedRead ac then
          match (_get_PTE_RVY_SVYRG_YR pte_rvy, _get_PTE_RVY_SVYRG_YRG pte_rvy) with
          | (0#1, 0#1) => pure (.CapLoadClear, none) | _ => pure (.CapLoadOk, none)
        else pure (.CapLoadOk, none)
    | none => pure (.CapLoadOk, none)
  pure (non_cheri_page_ok && (cheri_page_fault == none),
        { ptw with cap_load_behaviour := cap_load_behaviour, cheri_page_fault := cheri_page_fault })

theorem buggy_amoswap_pte_elseif_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
        (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        (∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_YRGE ms = 1#1) →
        _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_pr44 (.ReadWrite (.Tagged, .Tagged)) priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = .CapLoadClear) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 := singleRegState Register.mstatus ms
  have hms : s0.regs.get? Register.mstatus = some ms := singleRegState_get Register.mstatus ms
  have hrun : (pte_permission_ok_buggy_pr44 (.ReadWrite (.Tagged, .Tagged)) .User false false 0xFF#8 (some 0#10) init_ext_ptw).run s0 =
      .ok (false, { cap_load_behaviour := .CapLoadOk, cheri_page_fault := some .CheriPage_St }) s0 := by
    unfold pte_permission_ok_buggy_pr44 pte_rwxu_permission_ok
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
               hms, show (_get_Mstatus_YRGE ms == 0#1) = false by decide,
               show isTaggedWrite (.ReadWrite (.Tagged, .Tagged)) = true from rfl,
               show (_get_PTE_Flags_U 0xFF#8 == 1#1) = true by decide,
               show (_get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy 0#10)) == 0#1) = true by decide,
               Bool.false_eq_true, Bool.true_and, ↓reduceIte]; rfl
  cases hspec .User false false 0xFF#8 0#10 init_ext_ptw s0 false _ s0 ⟨ms, hms, by decide⟩ (by decide) (by decide) hrun

def getCapPermsLegalized_buggy_pr34 (c : Capability) : SailM BitPerms := do
  if capIsMalformed c then pure (packPerms null_perms c.g c.sd_perms) else getCapPermsLegalized c

theorem buggy_getCapPermsLegalized_malformed_g_caught :
    ¬ (∀ (c : Capability), capIsMalformed c = true →
        ∀ s res s', (getCapPermsLegalized_buggy_pr34 c).run s = .ok res s' → _get_BitPerms_G res = 0#1) := by
  intro hspec
  exact absurd (hspec malformedTaggedCap (by decide) default
    (packPerms null_perms malformedTaggedCap.g malformedTaggedCap.sd_perms) default rfl) (by decide)

def legalizePermsAndMode_64_buggy_pr43 (p : ArchPerms) (m : PointerMode) : ArchPerms × PointerMode :=
  let (p', m') := legalizePermsAndMode_64 p m; ({ p' with SL := p.SL && p'.C }, m')

theorem buggy_legalizePermsAndMode_sl_caught :
    ¬ (∀ (p : ArchPerms) (m : PointerMode),
        let r := legalizePermsAndMode_64_buggy_pr43 p m; r.1.SL = true → r.1.C = true ∧ r.1.W = true) := by
  intro hspec
  exact absurd (hspec { R := true, W := false, C := true, X := false, LM := false, SL := true, LG := false, ASR := false }
    .IntPtrMode (by decide)).2 (by decide)

private def smallEdgeMtvec : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0#14, T := 0x100#14, address := 0x2FFD#64 }

theorem real_prepare_trap_vector_requires_mtvec_range_check :
    ¬ (∀ (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64),
        PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True)) := by
  intro hspec
  let Auth : AuthoritySet := derivableFrom (fun cap => cap = smallEdgeMtvec)
  let s0 : State :=
    { (singleRegState Register.mtvec_y smallEdgeMtvec) with
      regs := (singleRegState Register.mtvec_y smallEdgeMtvec).regs.insert Register.debug_mode_active false }
  have hcb_m : capBounds smallEdgeMtvec = some (0, 0x100) := by decide
  have hwf_m : capWellFormed smallEdgeMtvec := fun _ => by decide
  have hall0 : AllCapsBoundedBy Auth s0 := fun r v hget => by
    unfold s0 singleRegState at hget; rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
    · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget; trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget; split at hget
      · rename_i h; have hr : Register.mtvec_y = r := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨smallEdgeMtvec, rfl, capLeq_refl_of_bounds hwf_m (fun _ => ⟨0, 0x100, hcb_m⟩)⟩
      · simp at hget
  let mcause1 : BitVec 64 := 0x8000000000000001#64
  let corrupted : Capability := { smallEdgeMtvec with address := 0x3000#64 }
  let s1 : State := { s0 with regs := s0.regs.insert Register.nextPCC corrupted }
  have hcb_c : capBounds corrupted = some (0x4000, 0x4100) := by decide
  have hmtvec : s0.regs.get? Register.mtvec_y = some smallEdgeMtvec := by
    unfold s0 singleRegState; simp [Std.ExtDHashMap.get?_insert]
  have hrun : (prepare_trap_vector .Machine mcause1).run s0 = .ok 0x3000#64 s1 := by
    unfold prepare_trap_vector; simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [readReg_app hmtvec]; dsimp only
    rw [show tvec_addr (Mk_Mtvec smallEdgeMtvec.address) mcause1 = some 0x3000#64 by decide]; dsimp only
    simp only [EStateM.bind]; rw [readReg_app (regs_get_insert_self _ _ _)]; dsimp only
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [set_next_pcc_eval s0 hcb_c]; rfl
  rcases (hspec Auth .Machine mcause1 s0 0x3000#64 s1 hall0 hrun).1 Register.nextPCC corrupted (regs_get_insert_self _ _ _) with
      h0 | ⟨_, rfl, hle⟩
  · cases h0
  · obtain ⟨_, _, _, _, hb1, hb2, _, _⟩ := (hle rfl).2.2.2.1
    rw [hcb_c] at hb1; rw [hcb_m] at hb2; cases hb1; cases hb2; omega

/-! ### 5. Bugs 13–17 — `¬canC`, `¬canLG`, `¬canLM`, `pte.Y=0`, and REAL Svade `pte.YD=0 + D=0` -/

private def capRWNoC : Capability := { root_cap with ap_p := 0x00C#9 }
private def capRCNoLGLM : Capability := { root_cap with ap_p := 0x00A#9 }

def store_cap_prep_buggy_no_C_clear (rs2 : regidx) (auth_val : Capability) : SailM Capability := do
  legalizeStoredPermissions (← rY_bits rs2) auth_val

theorem buggy_store_cap_prep_no_C_clear_caught :
    ¬ (∀ (rs2 : regidx) (auth_val rs2_cap : Capability) (s s' : State),
        (canC auth_val).run s = .ok false s →
        (store_cap_prep_buggy_no_C_clear rs2 auth_val).run s = .ok rs2_cap s' → rs2_cap.tag = false) := by
  intro hspec
  let s0 := singleRegState Register.x1 root_cap
  have hrun : (store_cap_prep_buggy_no_C_clear (regidx.Regidx 1#5) capRWNoC).run s0 = .ok root_cap s0 := by
    change (EStateM.bind (rY_bits (regidx.Regidx 1#5)) (fun c => legalizeStoredPermissions c capRWNoC)) s0 = _
    simp only [EStateM.bind]; rw [rY_bits_x1_eval (singleRegState_get _ _)]; rfl
  cases hspec (regidx.Regidx 1#5) capRWNoC root_cap s0 s0 rfl hrun

def legalizeLoadedPermissions_buggy_no_LG (loaded auth : Capability) : SailM Capability := do
  if loaded.tag && Functions.not (capIsSealed loaded) && Functions.not (← canLM auth) then
    let p ← getArchPermsLegalized loaded; setArchPerms loaded { p with W := false, LM := false }
  else pure loaded

theorem buggy_legalizeLoadedPermissions_no_LG_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLG auth).run s = .ok false s → (legalizeLoadedPermissions_buggy_no_LG loaded auth).run s = .ok res s' →
        (loaded.tag = true → res.g = 0#1) ∧
        (loaded.tag = true → capIsSealed loaded = false → (canLG res).run s' = .ok false s')) := by
  intro hspec
  cases (hspec root_cap capRCNoLGLM default { root_cap with ap_p := 0b010111011#9 } default rfl rfl).1 rfl

def legalizeLoadedPermissions_buggy_no_LM (loaded auth : Capability) : SailM Capability := do
  let loaded_cap ← restrictLoadedG loaded auth
  if loaded_cap.tag && Functions.not (capIsSealed loaded_cap) && Functions.not (← canLG auth) then
    let p ← getArchPermsLegalized loaded_cap; setArchPerms loaded_cap { p with LG := false }
  else pure loaded_cap

theorem buggy_legalizeLoadedPermissions_no_LM_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLM auth).run s = .ok false s → (legalizeLoadedPermissions_buggy_no_LM loaded auth).run s = .ok res s' →
        loaded.tag = true → capIsSealed loaded = false →
          (canW res).run s' = .ok false s' ∧ (canLM res).run s' = .ok false s' ∧ (canSL res).run s' = .ok false s') := by
  intro hspec
  let expected : Capability := { root_cap with g := 0#1, ap_p := 0b101111111#9 }
  have ⟨hW, _, _⟩ := hspec root_cap capRCNoLGLM default expected default rfl rfl rfl rfl
  have hWtrue : (match (canW expected).run default with | .ok b _ => b | .error _ _ => false) = true := by decide
  rw [hW] at hWtrue; cases hWtrue

def pte_permission_ok_buggy_y0_no_clear (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (pte_ext : Option (BitVec 10)) (ptw : ext_ptw) : SailM (Bool × ext_ptw) := do
  let (ok, ptw') ← pte_permission_ok ac priv mxr do_sum pte pte_ext ptw
  pure (ok, { ptw' with cap_load_behaviour := .CapLoadOk })

theorem buggy_pte_y0_no_cap_load_clear_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
          (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 0#1 →
        _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_y0_no_clear (.Read .Tagged) priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = .CapLoadClear) := by
  intro hspec
  let s0 := singleRegState Register.mstatus 0#64
  have hms : s0.regs.get? Register.mstatus = some 0#64 := singleRegState_get Register.mstatus 0#64
  have hrun : (pte_permission_ok_buggy_y0_no_clear (.Read .Tagged) .User false false 0xFF#8 (some 0#10) init_ext_ptw).run s0 =
      .ok (true, { cap_load_behaviour := .CapLoadOk, cheri_page_fault := none }) s0 := by
    unfold pte_permission_ok_buggy_y0_no_clear pte_permission_ok pte_rwxu_permission_ok; sail_run_simp; simp only [hms]; rfl
  cases hspec .User false false 0xFF#8 0#10 init_ext_ptw s0 0#64 true _ s0 hms (by decide) (by decide) hrun

theorem real_svade_yd0_d0_violates_svyrg_step10 :
    ¬ (∀ (pte_flags : BitVec 8) (pte_ext : BitVec 10) (s : State) (ms : BitVec 64)
          (ok : Bool) (ptw' : ext_ptw) (s' : State) (exc : ExceptionType) (s'' : State),
        s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 1#1 →
        _get_PTE_Flags_V pte_flags = 1#1 → _get_PTE_Flags_U pte_flags = 1#1 →
        _get_PTE_Flags_R pte_flags = 1#1 → _get_PTE_Flags_W pte_flags = 1#1 →
        _get_PTE_Flags_A pte_flags = 1#1 → _get_PTE_Flags_D pte_flags = 0#1 →
        _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 1#1 →
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 0#1 →
        (pte_permission_ok (.Write .Tagged) .User false false pte_flags (some pte_ext) init_ext_ptw).run s = .ok (ok, ptw') s' →
        (translationException (.Write .Tagged) (.PTW_No_Permission ()) ptw').run s' = .ok exc s'' →
        exc = .E_Extension (.EXC_CHERI (.CapCheckType_Pte .CheriPage_St))) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 := singleRegState Register.mstatus ms
  have hms := singleRegState_get Register.mstatus ms
  obtain ⟨ptw', hperm, _, hexc⟩ := bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st s0 ms hms (by decide)
  cases hspec 0x57#8 0x008#10 s0 ms false ptw' s0 (.E_SAMO_Page_Fault ()) s0
    hms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hperm hexc

/-! ### 6. Tightness Witness — Memory-Subsystem Corruption Exposes Reserved Bits -/

/-- **Tightness of the Memory-Subsystem Fault Hypothesis** (`NoMalformedTag.lean`):
    If a memory-subsystem fault sets the tag bit to `true` on an aligned 16-byte RAM
    slot whose bytes encode non-zero `reserved_0` bits (`reserved_0 = 1#15`), then
    reading that slot through Sail's actual `read_ram` + `bitsToCap` pipeline DOES
    return a tagged capability with `reserved_0 = 1#15 ≠ 0#15` (`isTaggedMalformedOrReserved`),
    and the state violates `RamCapsWellFormed` / `FullWellFormed`. -/
theorem corrupted_ram_slot_exposes_reserved_bits_tag :
    let v_bad : BitVec 128 := capToMetadataBits { root_cap with reserved_0 := 1#15 } +++ 0#64
    ∀ (s : State) (addr : BitVec 64),
      Sail.BitVec.extractLsb addr 3 0 = 0#4 →
      (∀ i : Fin 16, s.mem[addr.toNat + i.val]? = some (v_bad.extractLsb' (8 * i.val) 8)) →
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s = .ok true s →
      (is_taggable (physaddr.Physaddr addr) 16).run s = .ok true s →
      (read_ram read_kind.Read_plain (physaddr.Physaddr addr) 16 true).run s = .ok (v_bad, true) s ∧
      isTaggedMalformedOrReserved (bitsToCap true v_bad) ∧
      ¬ FullWellFormed s := by
  intro v_bad s addr halign hbytes htag_corrupt htaggable
  have hrb : (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s =
      .ok (v_bad, none) s :=
    readBytes_of_mem_bytes (by omega) addr.toNat v_bad s hbytes
  have hmeta : (__ReadRAM_Meta addr 16).run s = .ok true s := by
    unfold __ReadRAM_Meta
    rw [esm_bind_ok htag_corrupt]
    rw [andM_pure_true, esm_bind_ok htaggable]
    have hca : is_cap_sized_aligned_access addr 16 = true :=
      (is_cap_sized_aligned_access_iff addr 16).mpr ⟨rfl, halign⟩
    simp [hca, EStateM.run_pure]
  have hread : (read_ram read_kind.Read_plain (physaddr.Physaddr addr) 16 true).run s =
      .ok (v_bad, true) s := by
    unfold read_ram
    simp only [↓reduceIte]
    rw [esm_bind_ok hmeta]
    unfold LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read
    simp only [bind_assoc]
    rw [esm_bind_ok hrb]
    rfl
  have hbad : isTaggedMalformedOrReserved (bitsToCap true v_bad) :=
    ⟨rfl, Or.inl (by decide)⟩
  refine ⟨hread, hbad, fun hfull => ?_⟩
  have hwf := hfull.2 addr v_bad none halign htag_corrupt hrb
  have hzero := ((capWellFormed_iff (bitsToCap true v_bad)).mp hwf rfl).1
  exact (by decide : (bitsToCap true v_bad).reserved_0 ≠ 0#15) hzero

end CheriProofs.RegressionTests
