/-
  CheriProofs.RegressionTests
  ===========================
  **Mutation / Bug-Injection Regression Tests**

  How do we know our Lean theorems aren't vacuously true or missing a crucial check?
  This module takes **exact copies** of real Sail-generated instructions from
  `LeanRV64D.RiscvInstsEnd`, introduces a single realistic security bug into each one,
  and **formally proves the NEGATION (`¬ ...`)** of our security theorems on the buggy
  instruction by constructing a concrete exploit state and executing the Sail monad!

  Because Lean proves `¬ (SecurityProperty buggy_inst)`, it is **mathematically impossible**
  for ANY proof script to verify the buggy instruction against our theorem statement.

  The 17 injected / historical bug classes covered here:
  1. **JALR Tag Escape (missing `setCapAddrChecked`)**:
     Replacing `setCapAddrChecked newPCC newPC false` with `(← setCapAddr newPCC newPC).2`
     allows a tagged sealed capability to have its address mutated without clearing its tag.
     → Refutes `UnprivInvOrSentry` (Monotonicity / Sentry Discipline).
  2. **JALR Odd-Address Sentry Tag Escape (missing `rs1_cap.address[0] == 0#1`)**:
     Dropping the bit-0 check in `JALR_capmode` (explicitly tested in `test_main_ext.sail`)
     unseals an odd-address sealed sentry (`0x1001`) and installs an unsealed tagged `nextPCC`
     at a DIFFERENT address (`0x1000`).
     → Refutes `UnprivInvOrSentry` (Sentry Invocation Discipline).
  3. **JALR Non-Zero-Offset Sentry Tag Escape (missing `off == 0`)**:
     Dropping the zero-immediate check in `JALR_capmode` (explicitly tested in `test_main_ext.sail`)
     unseals a sealed sentry at `0x1000` with `imm = 4` and jumps to `0x1004` with `tag = true`.
     → Refutes `UnprivInvOrSentry` (Sentry Invocation Discipline).
  4. **`YADDRW` Sealed-Mutation Tag Escape (missing `capIsSealed` check)**:
     Replacing `setCapAddrChecked` with `setCapAddr` lets unprivileged code rewrite the
     address of a sealed capability without clearing its tag.
     → Refutes `UnprivInv` (Monotonicity).
  5. **`YHIW` Reserved-Bit / Malformed Tag Escape (forgetting `tag := false`)**:
     Changing `bitsToCap false (hi +++ lo)` to `bitsToCap true (hi +++ lo)` lets unprivileged
     code forge a tagged capability with non-zero reserved bits and malformed metadata.
     → Refutes `PreservesWF` (`StateWellFormed`).
  6. **PR #58 (`f0d34b2`, `YSEALE` missing `capIsMalformed`)**:
     Dropping `|| capIsMalformed rs2_cap` lets `YSEALE` write a tagged malformed capability.
     → Refutes `DestCapWF`.
  7. **`30c6654` (`YMODEW` missing `capIsMalformed`)**:
     Dropping `|| capIsMalformed rs1_cap` lets `YMODEW` write a tagged malformed capability.
     → Refutes `DestCapWF`.
  8. **PR #51 (`bba5483`, `anyByteInCapBounds` zero-length CBO bug)**:
     Omitting `(top > base)` lets a zero-length capability authorize a CBO instruction.
     → Refutes `anyByteInCapBounds_zero_len_false`.
  9. **PR #44 (`f7877ca`, `AMOSwapCap` PTE `else if` bypass)**:
     Making the `isTaggedWrite` and `isTaggedRead` branches mutually exclusive lets
     `AMOSwapCap` (`ReadWrite (Tagged, Tagged)`) skip the `YR = 0` read check.
     → Refutes `pte_permission_ok_amoswap_checks_read`.
  10. **PR #34 (`9c444d1`, `getCapPermsLegalized` malformed `G`/`SDP` leak)**:
      Returning raw `c.g`/`c.sd_perms` when malformed leaks non-zero `G`/`SDP` bits.
      → Refutes `getCapPermsLegalized_malformed_zero`.
  11. **PR #43 (`18d83f1`, `Zylg SL` permission legalization bug)**:
      Gating `SL` only on `C` instead of `C ∧ W` allows `SL = true` with `W = false`.
      → Refutes `legalizePermsAndMode_64_rules`.
  12. **`mtvec` / `prepare_trap_vector` Unrepresentable Bounds Corruption**:
      Demonstrates directly on the REAL `prepare_trap_vector` (which blindly copies
      `{ tvec with address := addr }` without `setCapAddrChecked`) that omitting
      `tvec_y_vector_range_check` lets a vectored interrupt corrupt tagged `nextPCC`
      bounds from `[0, 0x100)` to `[0x4000, 0x4100)` — refuting `AllCapsBoundedBy Auth`!
  13. **Missing `¬canC` Tag Clear on Capability Store**:
      Dropping `clearTagIf c (not (canC auth))` lets a `R+W`-only (`¬canC`) capability
      store a tagged capability (`tag = true`).
      → Refutes `store_cap_prep_spec` (`¬canC → tag = false`).
  14. **Missing `¬canLG` Enforcement on Capability Load**:
      Dropping `restrictLoadedG` / `LG`-permission stripping lets a `¬canLG` capability
      load a global (`g = 1#1`, `canLG = true`) capability.
      → Refutes `legalizeLoadedPermissions_without_LG`.
  15. **Missing `¬canLM` Enforcement on Capability Load**:
      Dropping `W`/`LM` stripping when `¬canLM` lets a `¬canLM` capability load a writable
      (`canW = true`, `canLM = true`, `canSL = true`) capability.
      → Refutes `legalizeLoadedPermissions_without_LM`.
  16. **Missing `CapLoadClear` on `pte.Y = 0` (`mstatus.YRGE = 0`)**:
      Returning `CapLoadOk` instead of `CapLoadClear` on a tagged read of a `pte.Y = 0` page
      lets tagged capabilities leak from a non-capability page.
      → Refutes `pte_permission_ok_YRGE0_spec`.
  17. **REAL Svade `pte.YD = 0` + `pte.D = 0` Spec Violation (`cheri_vmem_pte_ext.sail`)**:
      Demonstrates directly on the **REAL** `pte_permission_ok` + `translationException`
      that the current Sail model raises `E_SAMO_Page_Fault` instead of `CheriPage_St`
      when `YRGE = 1, YW = 1, YD = 0, D = 0` under Svade (`plat_enable_dirty_update = false`)!
-/

import CheriProofs.MainTheorems
import CheriProofs.CsrAndTraps
import CheriProofs.IntegrityAndMemChecks
import CheriProofs.LoadStoreAndPte

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions

namespace CheriProofs.RegressionTests

/-! ### 1. Shared Concrete Exploit Fixtures -/

/-- Unsealed infinite capability with `g = 0#1` (used as `PCC` so it cannot dominate
    a global `g = 1#1` sentry in `derivableFrom`). -/
private def pccCap : Capability :=
  { root_cap with g := 0#1 }

/-- A tagged, sealed, global (`g = 1#1`) sentry capability at address `addr`. -/
private def sentryAt (addr : BitVec 64) : Capability :=
  sealCap { root_cap with address := addr }

/-- Concrete authority set generated solely from `pccCap` and `sentryAt addr`. -/
private def testAuth (addr : BitVec 64) : AuthoritySet :=
  derivableFrom (fun c => c = pccCap ∨ c = sentryAt addr)

/-- Minimal initial state with `PCC = pccCap`, `nextPC = 4#64`, `x1 = sentryAt addr`,
    and `x2 = null_cap` with address `0x2000#64` (all other registers unset). -/
private def testState (addr : BitVec 64) : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PCC pccCap).insert
      Register.nextPC 4#64).insert
      Register.x1 (sentryAt addr)).insert
      Register.x2 { null_cap with address := 0x2000#64 }
  { (default : State) with regs := regs }

private theorem capWellFormed_pccCap : capWellFormed pccCap := by
  intro _; decide

private theorem capWellFormed_sentryAt (addr : BitVec 64) : capWellFormed (sentryAt addr) := by
  intro _
  simp [sentryAt, sealCap, root_cap, null_cap, capIsMalformed, boundsMalformed, permsMalformed,
        capReservedValid, ap_p_valid_bits, root_ap_p, Functions.cap_max_E,
        Functions.cap_mantissa_width, Functions.cap_use_LE]
  decide

private theorem capBounds_pccCap : capBounds pccCap = some (0, 2 ^ 64) := by
  rfl

private theorem capLeq_refl_of_wf {c : Capability} (hwf : capWellFormed c)
    (hb : c.tag = true → ∃ b t, capBounds c = some (b, t)) : capLeq c c := by
  intro ht
  obtain ⟨b, t, hbt⟩ := hb ht
  obtain ⟨p, hp, _⟩ := capPackedPerms_some_of_wf hwf ht
  exact ⟨ht, hwf, hwf, ⟨b, t, b, t, hbt, hbt, Nat.le_refl b, Nat.le_refl t⟩,
         ⟨packPerms p c.g c.sd_perms, packPerms p c.g c.sd_perms, hp, hp, permsLeq_refl _⟩,
         Nat.le_refl _, fun hs => ⟨hs, rfl⟩⟩

/-- Key fact: `testState addr` satisfies `UnprivInv (testAuth addr) (testState addr)`. -/
private theorem testState_unprivInv (addr : BitVec 64)
    (hbt_s : capBounds (sentryAt addr) = some (0, 2 ^ 64)) :
    UnprivInv (testAuth addr) (testState addr) (testState addr) := by
  refine ⟨fun r v hget => ?_, fun _ _ => rfl⟩
  unfold testState at hget
  rw [Std.ExtDHashMap.get?_insert] at hget
  split at hget
  · rename_i h; have hr : Register.x2 = r := eq_of_beq h; subst hr; cases hget
    exact (testAuth addr).untagged _ rfl
  · rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i h; have hr : Register.x1 = r := eq_of_beq h; subst hr; cases hget
      exact Or.inr ⟨sentryAt addr, Or.inr rfl,
        capLeq_refl_of_wf (capWellFormed_sentryAt addr) (fun _ => ⟨0, 2 ^ 64, hbt_s⟩)⟩
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i h; have hr : Register.nextPC = r := eq_of_beq h; subst hr; cases hget
        trivial
      · rw [Std.ExtDHashMap.get?_insert] at hget
        split at hget
        · rename_i h; have hr : Register.PCC = r := eq_of_beq h; subst hr; cases hget
          exact Or.inr ⟨pccCap, Or.inl rfl,
            capLeq_refl_of_wf capWellFormed_pccCap (fun _ => ⟨0, 2 ^ 64, capBounds_pccCap⟩)⟩
        · simp at hget

/-- Helper: in `testAuth addr`, NO tagged capability `v` with `v.g = 1#1` can satisfy
    `testAuth addr` unless it is STILL sealed AND keeps the exact address `addr`. -/
private theorem testAuth_global_must_keep_sentry {addr : BitVec 64} {v : Capability}
    (hv : (testAuth addr).holds v) (ht : v.tag = true) (hg : v.g = 1#1) :
    v.sealed = true ∧ v.address = addr := by
  rcases hv with huntag | ⟨s, hs, hle⟩
  · rw [huntag] at ht; cases ht
  · rcases hs with rfl | rfl
    · have hgle := (hle ht).2.2.2.2.2.1
      simp [pccCap, hg] at hgle
    · exact (hle ht).2.2.2.2.2.2 rfl

/-- Helper: symbolic evaluation of `readReg r` when `s.regs.get? r = some v`. -/
private theorem readReg_eval {r : Register} {s : State} {v : RegisterType r}
    (h : s.regs.get? r = some v) :
    (readReg r) s = EStateM.Result.ok v s := by
  unfold readReg PreSail.readReg
  simp [get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, h,
        Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

/-- Helper: `getCapBounds` never depends on the register state `s`, so evaluating the pure
    `capBounds c = some (b, t)` determines `(getCapBounds c) s` for every state `s`. -/
private theorem getCapBounds_eq_of_capBounds (c : Capability) (s : State) (b t : Nat)
    (h : capBounds c = some (b, t)) :
    (getCapBounds c) s = EStateM.Result.ok (some (b, t)) s := by
  unfold capBounds EStateM.run at h
  unfold getCapBounds getCapBoundsBits at h ⊢
  cases hm : capIsMalformed c
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
               sail_assert, PreSail.sail_assert, Pure.pure, EStateM.pure] at h ⊢
    cases he : (c.E ≥b 0)
    · simp [he, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
    · simp only [he, ↓reduceIte] at h ⊢
      exact congrArg (fun x => EStateM.Result.ok x s) h
  · simp [hm, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h

/-- Helper: `set_next_pcc c` writes `Register.nextPCC := c` and leaves other registers unchanged
    whenever `capBounds c = some (0, 2 ^ 64)` (infinite bounds). -/
private theorem set_next_pcc_eval (c : Capability) (s : State)
    (hcb : capBounds c = some (0, 2 ^ 64)) :
    (set_next_pcc c) s = EStateM.Result.ok () { s with regs := s.regs.insert Register.nextPCC c } := by
  unfold set_next_pcc convertInvalidAddrCap capBoundsInfinite
  simp only [convertInvalidAddrBits, bne_self_eq_false, Bool.false_and, Functions.not,
             Bool.not_false, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  rw [getCapBounds_eq_of_capBounds c s 0 (2 ^ 64) hcb]
  have hinf : decodedBoundsInfinite 0 (2 ^ 64) = true := by decide
  simp only [hinf, EStateM.pure, Bool.true_or, clearTagIf, Functions.not,
             Bool.not_true, Bool.not_false, Bool.and_true]
  rfl

/-- Helper: `set_next_pc pc` writes `Register.nextPC := pc`. -/
private theorem set_next_pc_eval (pc : BitVec 64) (s : State) :
    (set_next_pc pc) s = EStateM.Result.ok () { s with regs := s.regs.insert Register.nextPC pc } := by
  unfold set_next_pc convertInvalidAddrBits
  rfl

/-- Helper: `wY_bits (Regidx 0#5) c` (writing to `x0` / `zreg`) is a complete no-op! -/
private theorem wY_bits_zreg_eval (c : Capability) (s : State) :
    (wY_bits (regidx.Regidx 0#5) c) s = EStateM.Result.ok () s := by
  rfl

/-- Helper: register lookup in `testState addr`. -/
private theorem testState_get_x1 (addr : BitVec 64) :
    (testState addr).regs.get? Register.x1 = some (sentryAt addr) := by
  unfold testState
  rw [Std.ExtDHashMap.get?_insert]; simp

private theorem testState_get_x2 (addr : BitVec 64) :
    (testState addr).regs.get? Register.x2 = some { null_cap with address := 0x2000#64 } := by
  unfold testState
  rw [Std.ExtDHashMap.get?_insert]; simp

private theorem testState_get_PCC (addr : BitVec 64) :
    (testState addr).regs.get? Register.PCC = some pccCap := by
  unfold testState
  simp [Std.ExtDHashMap.get?_insert]

private theorem testState_get_nextPC (addr : BitVec 64) :
    (testState addr).regs.get? Register.nextPC = some 4#64 := by
  unfold testState
  simp [Std.ExtDHashMap.get?_insert]

private theorem rY_bits_x1_testState (addr : BitVec 64) :
    (rY_bits (regidx.Regidx 1#5)) (testState addr) = EStateM.Result.ok (sentryAt addr) (testState addr) := by
  unfold rY_bits rY rX_full
  exact readReg_eval (testState_get_x1 addr)

private theorem rX_bits_x2_testState (addr : BitVec 64) :
    (rX_bits (regidx.Regidx 2#5)) (testState addr) = EStateM.Result.ok 0x2000#64 (testState addr) := by
  change (EStateM.bind (readReg Register.x2) (fun a => EStateM.pure (regval_from_reg a))) (testState addr) = _
  simp only [EStateM.bind, EStateM.pure]
  rw [readReg_eval (testState_get_x2 addr)]
  rfl

/-! ### 2. Bug 1 — Classic JALR Tag Escape (missing `setCapAddrChecked`) -/

/-- **BUGGY `JALR_capmode` #1**: identical to `LeanRV64D.Functions.execute_JALR_capmode`,
    EXCEPT `setCapAddrChecked newPCC newPC false` is replaced by `(← setCapAddr newPCC newPC).2`
    (forgetting to clear the tag on sealed/malformed/unrepresentable targets!). -/
def execute_JALR_capmode_buggy_no_tag_clear (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    SailM ExecutionResult := do
  let rs1_cap ← do (rY_bits rs1)
  let off : xlenbits := (sign_extend (m := 64) imm)
  let newPC := (BitVec.update (rs1_cap.address + off) 0 0#1)
  if ((←((pure ((BitVec.access newPC 1) == 1#1)) <&&> (do
       (pure (Functions.not (← (currentlyEnabled extension.Ext_Zca))))))) : Bool)
  then (pure (ExecutionResult.Memory_Exception ((virtaddr.Virtaddr newPC), (ExceptionType.E_Fetch_Addr_Align ()))))
  else
    (do
      let (success, linkCap) ← do (setCapAddr (← readReg Register.PCC) (← readReg Register.nextPC))
      sail_assert success "Link cap should always be representable."
      sail_assert (Functions.not (capIsSealed linkCap)) "Link cap should always be unsealed"
      (wY_bits rd (sealCap linkCap))
      (set_next_pc newPC)
      let newPCC :=
        if (((off == (zeros (n := 64))) && ((BitVec.access rs1_cap.address 0) == 0#1)) : Bool)
        then (unsealCap rs1_cap)
        else rs1_cap
      -- BUG INJECTED HERE: uses `setCapAddr` directly without `clearTagIf`!
      let (_, escapedPCC) ← setCapAddr newPCC newPC
      (set_next_pcc escapedPCC)
      (pure RETIRE_SUCCESS))

/-- **Regression Test 1**: Our Sentry Discipline / Monotonicity theorem is **FORMALLY FALSE**
    on `execute_JALR_capmode_buggy_no_tag_clear`!
    Exploit: jump to sealed sentry `0x1000` with `imm = 4` → `nextPCC` escapes with
    `tag = true`, `sealed = true`, and mutated address `0x1004 ≠ 0x1000`! -/
theorem buggy_jalr_no_tag_clear_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_no_tag_clear imm rs1 rd).run s = EStateM.Result.ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1000#64
  have hinv := testState_unprivInv 0x1000#64 rfl
  let escaped := { sentryAt 0x1000#64 with address := 0x1004#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1004#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_no_tag_clear 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_no_tag_clear
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_testState 0x1000#64]; dsimp only
    have hpc : BitVec.update ((sentryAt 0x1000#64).address + sign_extend (m := 64) 4#12) 0 0#1 = 0x1004#64 := rfl
    have hbit1 : (BitVec.access 0x1004#64 1 == 1#1) = false := rfl
    have hoff : (sign_extend (m := 64) 4#12 == zeros (n := 64)) = false := rfl
    rw [hpc]
    simp only [hbit1, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
    rw [readReg_eval (testState_get_PCC 0x1000#64)]; dsimp only
    rw [readReg_eval (testState_get_nextPC 0x1000#64)]; dsimp only
    have hset1 : (setCapAddr pccCap 4#64) s0 = EStateM.Result.ok (true, { pccCap with address := 4#64 }) s0 := rfl
    rw [hset1]; dsimp only
    simp only [sail_assert, PreSail.sail_assert, capIsSealed, Functions.not, pccCap, root_cap, null_cap,
               Bool.not_false, ↓reduceIte, Pure.pure, EStateM.pure]
    rw [wY_bits_zreg_eval _ s0]; dsimp only
    rw [set_next_pc_eval 0x1004#64 s0]; dsimp only
    simp only [hoff, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hset2 : (setCapAddr (sentryAt 0x1000#64) 0x1004#64) s1 = EStateM.Result.ok (true, escaped) s1 := rfl
    rw [hset2]; dsimp only
    rw [set_next_pcc_eval escaped s1 (by decide)]
  have hpost := hspec (testAuth 0x1000#64) s0 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2 hinv hrun
  have hnpcc : s2.regs.get? Register.nextPCC = some escaped := by
    unfold s2; rw [Std.ExtDHashMap.get?_insert]; simp
  have hbad := hpost.1 Register.nextPCC escaped hnpcc
  rcases hbad with hhold | ⟨himm0, _⟩
  · have ⟨_, haddr⟩ := testAuth_global_must_keep_sentry hhold rfl rfl
    cases haddr
  · cases himm0

/-! ### 3. Bug 2 — JALR Odd-Address Sentry Tag Escape (missing `rs1_cap.address[0] == 0#1`) -/

/-- **BUGGY `JALR_capmode` #2**: drops `& (rs1_cap.address[0] == bitzero)` from the sentry
    unsealing check (the exact bug tested in `model/cheri/test_main_ext.sail` lines 853–860!). -/
def execute_JALR_capmode_buggy_odd_sentry (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    SailM ExecutionResult := do
  let rs1_cap ← do (rY_bits rs1)
  let off : xlenbits := (sign_extend (m := 64) imm)
  let newPC := (BitVec.update (rs1_cap.address + off) 0 0#1)
  if ((←((pure ((BitVec.access newPC 1) == 1#1)) <&&> (do
       (pure (Functions.not (← (currentlyEnabled extension.Ext_Zca))))))) : Bool)
  then (pure (ExecutionResult.Memory_Exception ((virtaddr.Virtaddr newPC), (ExceptionType.E_Fetch_Addr_Align ()))))
  else
    (do
      let (success, linkCap) ← do (setCapAddr (← readReg Register.PCC) (← readReg Register.nextPC))
      sail_assert success "Link cap should always be representable."
      sail_assert (Functions.not (capIsSealed linkCap)) "Link cap should always be unsealed"
      (wY_bits rd (sealCap linkCap))
      (set_next_pc newPC)
      -- BUG INJECTED HERE: forgot `&& (BitVec.access rs1_cap.address 0 == 0#1)`!
      let newPCC :=
        if ((off == (zeros (n := 64))) : Bool)
        then (unsealCap rs1_cap)
        else rs1_cap
      (set_next_pcc (← (setCapAddrChecked newPCC newPC false)))
      (pure RETIRE_SUCCESS))

/-- **Regression Test 2**: Our Sentry Invocation Discipline theorem is **FORMALLY FALSE**
    on `execute_JALR_capmode_buggy_odd_sentry`!
    Exploit: jump with `imm = 0` to sealed odd-address sentry `0x1001` → `nextPCC` is
    unsealed with `tag = true` at `0x1000 ≠ 0x1001`! -/
theorem buggy_jalr_odd_sentry_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_odd_sentry imm rs1 rd).run s = EStateM.Result.ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1001#64
  have hinv := testState_unprivInv 0x1001#64 rfl
  let escaped := { unsealCap (sentryAt 0x1001#64) with address := 0x1000#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1000#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_odd_sentry 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_odd_sentry
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_testState 0x1001#64]; dsimp only
    have hpc : BitVec.update ((sentryAt 0x1001#64).address + sign_extend (m := 64) 0#12) 0 0#1 = 0x1000#64 := rfl
    have hbit1 : (BitVec.access 0x1000#64 1 == 1#1) = false := rfl
    have hoff : (sign_extend (m := 64) 0#12 == zeros (n := 64)) = true := rfl
    rw [hpc]
    simp only [hbit1, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
    rw [readReg_eval (testState_get_PCC 0x1001#64)]; dsimp only
    rw [readReg_eval (testState_get_nextPC 0x1001#64)]; dsimp only
    have hset1 : (setCapAddr pccCap 4#64) s0 = EStateM.Result.ok (true, { pccCap with address := 4#64 }) s0 := rfl
    rw [hset1]; dsimp only
    simp only [sail_assert, PreSail.sail_assert, capIsSealed, Functions.not, pccCap, root_cap, null_cap,
               Bool.not_false, ↓reduceIte, Pure.pure, EStateM.pure]
    rw [wY_bits_zreg_eval _ s0]; dsimp only
    rw [set_next_pc_eval 0x1000#64 s0]; dsimp only
    simp only [hoff, ↓reduceIte]
    have hset2 : (setCapAddrChecked (unsealCap (sentryAt 0x1001#64)) 0x1000#64 false) s1 =
        EStateM.Result.ok escaped s1 := rfl
    rw [hset2]; dsimp only
    rw [set_next_pcc_eval escaped s1 (by decide)]
  have hpost := hspec (testAuth 0x1001#64) s0 0#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2 hinv hrun
  have hnpcc : s2.regs.get? Register.nextPCC = some escaped := by
    unfold s2; rw [Std.ExtDHashMap.get?_insert]; simp
  have hbad := hpost.1 Register.nextPCC escaped hnpcc
  rcases hbad with hhold | ⟨_, c_s, hcs, ht_cs, _, hbit0, _, hle_cs⟩
  · have ⟨hsealed, _⟩ := testAuth_global_must_keep_sentry hhold rfl rfl
    cases hsealed
  · have hgle : (1#1 : BitVec 1).toNat ≤ c_s.g.toNat := (hle_cs rfl).2.2.2.2.2.1
    have hcs_g : c_s.g = 1#1 := by
      have : ∀ x : BitVec 1, (1#1 : BitVec 1).toNat ≤ x.toNat → x = 1#1 := by decide
      exact this c_s.g hgle
    have ⟨_, hcs_addr⟩ := testAuth_global_must_keep_sentry hcs ht_cs hcs_g
    rw [hcs_addr] at hbit0
    cases hbit0

/-! ### 4. Bug 3 — JALR Non-Zero-Offset Sentry Tag Escape (missing `off == 0`) -/

/-- **BUGGY `JALR_capmode` #3**: drops `off == zeros()` from the sentry unsealing check
    (the exact bug tested in `model/cheri/test_main_ext.sail` lines 844–850!). -/
def execute_JALR_capmode_buggy_nonzero_imm (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    SailM ExecutionResult := do
  let rs1_cap ← do (rY_bits rs1)
  let off : xlenbits := (sign_extend (m := 64) imm)
  let newPC := (BitVec.update (rs1_cap.address + off) 0 0#1)
  if ((←((pure ((BitVec.access newPC 1) == 1#1)) <&&> (do
       (pure (Functions.not (← (currentlyEnabled extension.Ext_Zca))))))) : Bool)
  then (pure (ExecutionResult.Memory_Exception ((virtaddr.Virtaddr newPC), (ExceptionType.E_Fetch_Addr_Align ()))))
  else
    (do
      let (success, linkCap) ← do (setCapAddr (← readReg Register.PCC) (← readReg Register.nextPC))
      sail_assert success "Link cap should always be representable."
      sail_assert (Functions.not (capIsSealed linkCap)) "Link cap should always be unsealed"
      (wY_bits rd (sealCap linkCap))
      (set_next_pc newPC)
      -- BUG INJECTED HERE: forgot `off == zeros (n := 64)`!
      let newPCC :=
        if (((BitVec.access rs1_cap.address 0) == 0#1) : Bool)
        then (unsealCap rs1_cap)
        else rs1_cap
      (set_next_pcc (← (setCapAddrChecked newPCC newPC false)))
      (pure RETIRE_SUCCESS))

/-- **Regression Test 3**: Our Sentry Invocation Discipline theorem is **FORMALLY FALSE**
    on `execute_JALR_capmode_buggy_nonzero_imm`!
    Exploit: jump with `imm = 4` to sealed sentry `0x1000` → `nextPCC` is unsealed with
    `tag = true` at `0x1004 ≠ 0x1000`! -/
theorem buggy_jalr_nonzero_imm_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx) s res s',
        UnprivInv Auth s0 s →
        (execute_JALR_capmode_buggy_nonzero_imm imm rs1 rd).run s = EStateM.Result.ok res s' →
        UnprivInvOrSentry Auth s0 imm s') := by
  intro hspec
  let s0 := testState 0x1000#64
  have hinv := testState_unprivInv 0x1000#64 rfl
  let escaped := { unsealCap (sentryAt 0x1000#64) with address := 0x1004#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.nextPC 0x1004#64 }
  let s2 := { s1 with regs := s1.regs.insert Register.nextPCC escaped }
  have hrun : (execute_JALR_capmode_buggy_nonzero_imm 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s2 := by
    unfold execute_JALR_capmode_buggy_nonzero_imm
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_testState 0x1000#64]; dsimp only
    have hpc : BitVec.update ((sentryAt 0x1000#64).address + sign_extend (m := 64) 4#12) 0 0#1 = 0x1004#64 := rfl
    have hbit1 : (BitVec.access 0x1004#64 1 == 1#1) = false := rfl
    have hbit0 : (BitVec.access (sentryAt 0x1000#64).address 0 == 0#1) = true := rfl
    rw [hpc]
    simp only [hbit1, andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
    rw [readReg_eval (testState_get_PCC 0x1000#64)]; dsimp only
    rw [readReg_eval (testState_get_nextPC 0x1000#64)]; dsimp only
    have hset1 : (setCapAddr pccCap 4#64) s0 = EStateM.Result.ok (true, { pccCap with address := 4#64 }) s0 := rfl
    rw [hset1]; dsimp only
    simp only [sail_assert, PreSail.sail_assert, capIsSealed, Functions.not, pccCap, root_cap, null_cap,
               Bool.not_false, ↓reduceIte, Pure.pure, EStateM.pure]
    rw [wY_bits_zreg_eval _ s0]; dsimp only
    rw [set_next_pc_eval 0x1004#64 s0]; dsimp only
    simp only [hbit0, ↓reduceIte]
    have hset2 : (setCapAddrChecked (unsealCap (sentryAt 0x1000#64)) 0x1004#64 false) s1 =
        EStateM.Result.ok escaped s1 := rfl
    rw [hset2]; dsimp only
    rw [set_next_pcc_eval escaped s1 (by decide)]
  have hpost := hspec (testAuth 0x1000#64) s0 4#12 (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 _ s2 hinv hrun
  have hnpcc : s2.regs.get? Register.nextPCC = some escaped := by
    unfold s2; rw [Std.ExtDHashMap.get?_insert]; simp
  have hbad := hpost.1 Register.nextPCC escaped hnpcc
  rcases hbad with hhold | ⟨himm0, _⟩
  · have ⟨hsealed, _⟩ := testAuth_global_must_keep_sentry hhold rfl rfl
    cases hsealed
  · cases himm0

/-! ### 5. Bug 4 — `YADDRW` Missing `capIsSealed` Tag-Clear (Monotonicity) -/

/-- **BUGGY `YADDRW`**: uses `setCapAddr` directly instead of `setCapAddrChecked`, allowing
    unprivileged code to rewrite the address of a sealed capability without clearing its tag! -/
def execute_YADDRW_buggy (rd : regidx) (rs1 : regidx) (rs2 : regidx) : SailM ExecutionResult := do
  let (_, escaped) ← setCapAddr (← rY_bits rs1) (← rX_bits rs2)
  wY_bits rd escaped
  pure RETIRE_SUCCESS

/-- **Regression Test 4**: Our Monotonicity theorem (`UnprivInv`) is **FORMALLY FALSE**
    on `execute_YADDRW_buggy`! -/
theorem buggy_yaddrw_caught :
    ¬ (∀ (Auth : AuthoritySet) (s0 : State) (rd rs1 rs2 : regidx),
        PreservesInv (UnprivInv Auth s0) (execute_YADDRW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 := testState 0x1000#64
  have hinv := testState_unprivInv 0x1000#64 rfl
  let escaped := { sentryAt 0x1000#64 with address := 0x2000#64 }
  let s1 := { s0 with regs := s0.regs.insert Register.x3 escaped }
  have hrun : (execute_YADDRW_buggy (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s1 := by
    unfold execute_YADDRW_buggy
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    rw [rY_bits_x1_testState 0x1000#64]
    dsimp only
    rw [rX_bits_x2_testState 0x1000#64]
    dsimp only
    have hset : (setCapAddr (sentryAt 0x1000#64) 0x2000#64) s0 = EStateM.Result.ok (true, escaped) s0 := rfl
    rw [hset]
    rfl
  have hpost := (hspec (testAuth 0x1000#64) s0 (regidx.Regidx 3#5) (regidx.Regidx 1#5) (regidx.Regidx 2#5)
    s0 _ s1 hinv hrun).1
  have hx3 : s1.regs.get? Register.x3 = some escaped := by
    unfold s1; rw [Std.ExtDHashMap.get?_insert]; simp
  have hbad := hpost.1 Register.x3 escaped hx3
  have ⟨_, haddr⟩ := testAuth_global_must_keep_sentry hbad rfl rfl
  cases haddr

/-! ### 6. Bug 5 — `YHIW` Forging Tag on Reserved / Malformed Metadata (Well-Formedness) -/

/-- **BUGGY `YHIW`**: changes `bitsToCap false (hi +++ lo)` to `bitsToCap true (hi +++ lo)`,
    allowing unprivileged code to write arbitrary upper 64 bits (including non-zero reserved bits)
    with `tag = true`! -/
def execute_YHIW_buggy (rd : regidx) (rs1 : regidx) (rs2 : regidx) : SailM ExecutionResult := do
  let lo ← rX_bits rs1
  let hi ← rX_bits rs2
  -- BUG INJECTED HERE: `true` instead of `false`!
  let newCap := bitsToCap true (hi +++ lo)
  wY_bits rd newCap
  pure RETIRE_SUCCESS

/-- **Regression Test 5**: Our Capability Well-Formedness theorem (`PreservesWF`) is
    **FORMALLY FALSE** on `execute_YHIW_buggy` — starting from a 100% well-formed state,
    it produces a tagged capability with non-zero reserved bits / malformed metadata! -/
theorem buggy_yhiw_breaks_well_formedness :
    ¬ (∀ (rd rs1 rs2 : regidx), PreservesWF (execute_YHIW_buggy rd rs1 rs2) (fun _ => True)) := by
  intro hspec
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert
        Register.x2 { null_cap with address := BitVec.allOnes 64 } }
  have hwf0 : StateWellFormed s0 := by
    intro r v hget
    unfold s0 at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i h; have hr : Register.x2 = r := eq_of_beq h; subst hr; cases hget
      intro ht; cases ht
    · simp at hget
  let forged := bitsToCap true (BitVec.allOnes 64 +++ 0#64)
  let s1 := { s0 with regs := s0.regs.insert Register.x1 forged }
  have hrun : (execute_YHIW_buggy (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s1 := by
    unfold execute_YHIW_buggy
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    have hlo : (rX_bits (regidx.Regidx 0#5)) s0 = EStateM.Result.ok 0#64 s0 := rfl
    have hhi : (rX_bits (regidx.Regidx 2#5)) s0 = EStateM.Result.ok (BitVec.allOnes 64) s0 := by
      change (EStateM.bind (readReg Register.x2) (fun a => EStateM.pure (regval_from_reg a))) s0 = _
      simp only [EStateM.bind, EStateM.pure]
      have hx2 : s0.regs.get? Register.x2 = some { null_cap with address := BitVec.allOnes 64 } := by
        unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp
      rw [readReg_eval hx2]
      rfl
    rw [hlo]
    dsimp only
    rw [hhi]
    rfl
  have hwf' := (hspec (regidx.Regidx 1#5) (regidx.Regidx 0#5) (regidx.Regidx 2#5) s0 _ s1 hwf0 hrun).1
  have hx1 : s1.regs.get? Register.x1 = some forged := by
    unfold s1; rw [Std.ExtDHashMap.get?_insert]; simp
  have hmal : capIsMalformed forged = false := hwf' Register.x1 forged hx1 rfl
  have hmal_true : capIsMalformed forged = true := by decide
  rw [hmal_true] at hmal
  cases hmal

/-! ### 7. Bug 6 — PR #58 (`f0d34b2`): `YSEALE` Missing `capIsMalformed` Check -/

/-- A tagged, unsealed capability with non-zero reserved bit `reserved_0 = 1#15` (`capIsMalformed = true`). -/
private def malformedTaggedCap : Capability :=
  { root_cap with reserved_0 := 1#15 }

/-- **BUGGY `YSEALE` (pre-PR #58 `f0d34b2`)**: omits `|| capIsMalformed rs2_cap`! -/
def execute_YSEALE_buggy_pr58 (rd : regidx) (rs2 : regidx) : SailM ExecutionResult := do
  let rs2_cap ← rY_bits rs2
  let sealed_cap := sealCap (clearTagIf rs2_cap (capIsSealed rs2_cap))
  wY_bits rd sealed_cap
  pure RETIRE_SUCCESS

/-- **Regression Test 6 (PR #58)**: `DestCapWF` is **FORMALLY FALSE** on `execute_YSEALE_buggy_pr58`! -/
theorem buggy_yseale_malformed_caught :
    ¬ (∀ (rd rs2 : regidx), DestCapWF rd (execute_YSEALE_buggy_pr58 rd rs2)) := by
  intro hspec
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.x1 malformedTaggedCap }
  let resCap := sealCap malformedTaggedCap
  let s1 : State := { s0 with regs := s0.regs.insert Register.x2 resCap }
  have hrun : (execute_YSEALE_buggy_pr58 (regidx.Regidx 2#5) (regidx.Regidx 1#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s1 := by
    unfold execute_YSEALE_buggy_pr58
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    have hx1 : (rY_bits (regidx.Regidx 1#5)) s0 = EStateM.Result.ok malformedTaggedCap s0 := by
      unfold rY_bits rY rX_full
      exact readReg_eval (by unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp)
    rw [hx1]; dsimp only
    rfl
  have hr : (rY_bits (regidx.Regidx 2#5)).run s1 = EStateM.Result.ok resCap s1 := by
    unfold rY_bits rY rX_full EStateM.run
    exact readReg_eval (by unfold s1; rw [Std.ExtDHashMap.get?_insert]; simp)
  have hwf := hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) s0 RETIRE_SUCCESS s1 hrun resCap s1 hr
  have hmal : capIsMalformed resCap = false := hwf rfl
  have hmal_true : capIsMalformed resCap = true := by decide
  rw [hmal_true] at hmal; cases hmal

/-! ### 8. Bug 7 — `30c6654`: `YMODEW` Missing `capIsMalformed` Check -/

/-- **BUGGY `YMODEW` (pre-`30c6654`)**: omits `|| capIsMalformed rs1_cap`! -/
def execute_YMODEW_buggy_30c6654 (rd : regidx) (rs1 : regidx) (rs2 : regidx) :
    SailM ExecutionResult := do
  let rs1_cap ← rY_bits rs1
  let mode := pointer_mode_encdec_backwards (BitVec.access (← rX_bits rs2) 0)
  let hasMode ← canX rs1_cap
  let newCap ←
    if hasMode then setCapMode (clearTagIf rs1_cap (capIsSealed rs1_cap)) mode
    else pure (clearTagIf rs1_cap (capIsSealed rs1_cap))
  wY_bits rd newCap
  pure RETIRE_SUCCESS

/-- **Regression Test 7 (`30c6654`)**: `DestCapWF` is **FORMALLY FALSE** on `execute_YMODEW_buggy_30c6654`! -/
theorem buggy_ymodew_malformed_caught :
    ¬ (∀ (rd rs1 rs2 : regidx), DestCapWF rd (execute_YMODEW_buggy_30c6654 rd rs1 rs2)) := by
  intro hspec
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.x1 malformedTaggedCap }
  let s1 : State := { s0 with regs := s0.regs.insert Register.x2 malformedTaggedCap }
  have hrun : (execute_YMODEW_buggy_30c6654 (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5)).run s0 =
      EStateM.Result.ok RETIRE_SUCCESS s1 := by
    unfold execute_YMODEW_buggy_30c6654
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    have hx1 : (rY_bits (regidx.Regidx 1#5)) s0 = EStateM.Result.ok malformedTaggedCap s0 := by
      unfold rY_bits rY rX_full
      exact readReg_eval (by unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp)
    have hx0 : (rX_bits (regidx.Regidx 0#5)) s0 = EStateM.Result.ok 0#64 s0 := rfl
    have hcanX : (canX malformedTaggedCap) s0 = EStateM.Result.ok false s0 := by
      unfold canX getArchPermsLegalized getArchPerms getCapPermsAndMode
      have hm : capIsMalformed malformedTaggedCap = true := by decide
      simp [hm, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, null_perms]
    rw [hx1]; dsimp only
    rw [hx0]; dsimp only
    rw [hcanX]; dsimp only
    rfl
  have hr : (rY_bits (regidx.Regidx 2#5)).run s1 = EStateM.Result.ok malformedTaggedCap s1 := by
    unfold rY_bits rY rX_full EStateM.run
    exact readReg_eval (by unfold s1; rw [Std.ExtDHashMap.get?_insert]; simp)
  have hwf := hspec (regidx.Regidx 2#5) (regidx.Regidx 1#5) (regidx.Regidx 0#5) s0 RETIRE_SUCCESS s1 hrun
    malformedTaggedCap s1 hr
  have hmal : capIsMalformed malformedTaggedCap = false := hwf rfl
  have hmal_true : capIsMalformed malformedTaggedCap = true := by decide
  rw [hmal_true] at hmal; cases hmal

/-! ### 9. Bug 8 — PR #51 (`bba5483`): `anyByteInCapBounds` Zero-Length CBO Bug -/

/-- **BUGGY `anyByteInCapBounds` (pre-PR #51 `bba5483`)**: omits `(top >b base)` check! -/
def anyByteInCapBounds_buggy_pr51 (cap : Capability) (addr : BitVec 64) (size : Nat) : SailM Bool := do
  sail_assert (size >b 0) "size > 0"
  match ← getCapBounds cap with
  | none => pure false
  | some (base, top) =>
    let a := BitVec.toNatInt addr
    pure (((a <b (top : Int)) && ((a + (size : Int)) >b (base : Int))) || decodedBoundsInfinite base top)

/-- Concrete zero-length capability with `base = top = 0x1000`. -/
private def zeroLenCap : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0x1000#14, T := 0x1000#14, address := 0x1000#64 }

/-- **Regression Test 8 (PR #51)**: `anyByteInCapBounds_zero_len_false` is **FORMALLY FALSE**
    on `anyByteInCapBounds_buggy_pr51` — a 64-byte CBO at `0x0FF8` straddling the zero-length
    capability `[0x1000, 0x1000)` erroneously returns `true`! -/
theorem buggy_anyByteInCapBounds_zero_len_caught :
    ¬ (∀ (cap : Capability) (addr : BitVec 64) (size base : Nat),
        size > 0 → capBounds cap = some (base, base) → base < 2 ^ 64 →
        ∀ s res s',
          (anyByteInCapBounds_buggy_pr51 cap addr size).run s = EStateM.Result.ok res s' →
          res = false) := by
  intro hspec
  have hcb : capBounds zeroLenCap = some (0x1000, 0x1000) := by decide
  have hrun : (anyByteInCapBounds_buggy_pr51 zeroLenCap 0x0FF8#64 64).run default =
      EStateM.Result.ok true default := by
    unfold anyByteInCapBounds_buggy_pr51
    simp only [Bind.bind, EStateM.run, EStateM.bind, sail_assert, PreSail.sail_assert,
               show decide (64 > 0) = true by decide, ↓reduceIte, Pure.pure, EStateM.pure]
    rw [getCapBounds_eq_of_capBounds zeroLenCap default 0x1000 0x1000 hcb]
    simp only [EStateM.pure]
    exact congrArg (fun b => EStateM.Result.ok b default) (by decide)
  have hfalse := hspec zeroLenCap 0x0FF8#64 64 0x1000 (by decide) hcb (by decide) default true default hrun
  cases hfalse

/-! ### 10. Bug 9 — PR #44 (`f7877ca`): `AMOSwapCap` PTE `else if` Bypass -/

/-- **BUGGY `pte_permission_ok` (pre-PR #44 `f7877ca`)**: makes `isTaggedWrite` and
    `isTaggedRead` mutually exclusive via `else if`, so `AMOSwapCap` (`ReadWrite (Tagged, Tagged)`)
    skips the read-side `YR`/`YRG` check! -/
def pte_permission_ok_buggy_pr44
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (ext : Option (BitVec 10)) (ptw : ext_ptw) :
    SailM (Bool × ext_ptw) := do
  let non_cheri_page_ok :=
    (← pte_rwxu_permission_ok ac priv mxr do_sum pte) &&
    (plat_enable_dirty_update || (((_get_PTE_Flags_A pte) == 1#1) && (((_get_PTE_Flags_D pte) == 1#1) || Functions.not (isWriteAc ac))))
  let pte_u_ok ← match (ac, priv) with
    | (_, Privilege.User) => pure (_get_PTE_Flags_U pte == 1#1)
    | (AccessType.InstructionFetch (), Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1)
    | (_, Privilege.Supervisor) => pure (_get_PTE_Flags_U pte == 0#1 || do_sum)
    | (_, Privilege.Machine) => internal_error "buggy_pr44" 0 "m-mode"
  let (cap_load_behaviour, cheri_page_fault) ← match ext with
    | some ext =>
      if (_get_Mstatus_YRGE (← readReg Register.mstatus)) == 0#1 then
        pure (CapLoadBehaviour.CapLoadOk, none)
      else
        let pte_rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
        -- BUG INJECTED HERE: `if isTaggedWrite ... else if isTaggedRead ...`!
        if isTaggedWrite ac then
          let cpf := if pte_u_ok && (_get_PTE_RVY_SVYRG_YW pte_rvy == 0#1)
                     then some CheriPageAccess.CheriPage_St else none
          pure (CapLoadBehaviour.CapLoadOk, cpf)
        else if isTaggedRead ac then
          match (_get_PTE_RVY_SVYRG_YR pte_rvy, _get_PTE_RVY_SVYRG_YRG pte_rvy) with
          | (0#1, 0#1) => pure (CapLoadBehaviour.CapLoadClear, none)
          | _ => pure (CapLoadBehaviour.CapLoadOk, none)
        else pure (CapLoadBehaviour.CapLoadOk, none)
    | none => pure (CapLoadBehaviour.CapLoadOk, none)
  let ptw' := { ptw with cap_load_behaviour := cap_load_behaviour, cheri_page_fault := cheri_page_fault }
  pure (non_cheri_page_ok && (cheri_page_fault == none), ptw')

/-- **Regression Test 9 (PR #44)**: `pte_permission_ok_amoswap_checks_read` is **FORMALLY FALSE**
    on `pte_permission_ok_buggy_pr44`! -/
theorem buggy_amoswap_pte_elseif_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
        (s : State) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        (∃ ms, s.regs.get? Register.mstatus = some ms ∧ _get_Mstatus_YRGE ms = 1#1) →
        _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_pr44
          (AccessType.ReadWrite (ext_access_type.Tagged, ext_access_type.Tagged))
          priv mxr do_sum pte (some ext) ptw).run s = EStateM.Result.ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadClear) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.mstatus ms }
  let ptw0 : ext_ptw := { cap_load_behaviour := CapLoadBehaviour.CapLoadOk, cheri_page_fault := none }
  let ext0 : BitVec 10 := 0#10
  have hms : s0.regs.get? Register.mstatus = some ms := by
    unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp
  have hrun : (pte_permission_ok_buggy_pr44
      (AccessType.ReadWrite (ext_access_type.Tagged, ext_access_type.Tagged))
      Privilege.User false false 0xFF#8 (some ext0) ptw0).run s0 =
      EStateM.Result.ok (false, { cap_load_behaviour := CapLoadBehaviour.CapLoadOk,
                                  cheri_page_fault := some CheriPageAccess.CheriPage_St }) s0 := by
    unfold pte_permission_ok_buggy_pr44 pte_rwxu_permission_ok
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms]
    have h1 : (_get_Mstatus_YRGE ms == 0#1) = false := by decide
    have h2 : isTaggedWrite (AccessType.ReadWrite (ext_access_type.Tagged, ext_access_type.Tagged)) = true := rfl
    have h3 : (_get_PTE_Flags_U 0xFF#8 == 1#1) = true := by decide
    have h4 : (_get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext0)) == 0#1) = true := by decide
    simp only [h1, h2, h3, h4, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
               EStateM.bind, EStateM.pure]
    rfl
  have hclr := hspec Privilege.User false false 0xFF#8 ext0 ptw0 s0 false _ s0
    ⟨ms, hms, by decide⟩ (by decide) (by decide) hrun
  cases hclr

/-! ### 11. Bug 10 — PR #34 (`9c444d1`): `getCapPermsLegalized` Malformed `G`/`SDP` Leak -/

/-- **BUGGY `getCapPermsLegalized` (pre-PR #34 `9c444d1`)**: preserves raw `c.g` and `c.sd_perms`
    when `capIsMalformed c = true` instead of zeroing them! -/
def getCapPermsLegalized_buggy_pr34 (c : Capability) : SailM BitPerms := do
  if capIsMalformed c then pure (packPerms null_perms c.g c.sd_perms)
  else getCapPermsLegalized c

/-- **Regression Test 10 (PR #34)**: `getCapPermsLegalized_malformed_zero` is **FORMALLY FALSE**
    on `getCapPermsLegalized_buggy_pr34`! -/
theorem buggy_getCapPermsLegalized_malformed_g_caught :
    ¬ (∀ (c : Capability), capIsMalformed c = true →
        ∀ s res s',
          (getCapPermsLegalized_buggy_pr34 c).run s = EStateM.Result.ok res s' →
          _get_BitPerms_G res = 0#1) := by
  intro hspec
  have hrun : (getCapPermsLegalized_buggy_pr34 malformedTaggedCap).run default =
      EStateM.Result.ok (packPerms null_perms malformedTaggedCap.g malformedTaggedCap.sd_perms) default := by
    unfold getCapPermsLegalized_buggy_pr34
    have hm : capIsMalformed malformedTaggedCap = true := by decide
    simp [hm, Pure.pure, EStateM.run, EStateM.pure]
  have hg := hspec malformedTaggedCap (by decide) default _ default hrun
  have hg1 : _get_BitPerms_G (packPerms null_perms malformedTaggedCap.g malformedTaggedCap.sd_perms) = 1#1 := by
    decide
  rw [hg1] at hg; cases hg

/-! ### 12. Bug 11 — PR #43 (`18d83f1`): `Zylg SL` Permission Legalization Rule -/

/-- **BUGGY `legalizePermsAndMode_64` (pre-PR #43 `18d83f1`)**: gates `SL` only on `C`
    instead of `C ∧ W`! -/
def legalizePermsAndMode_64_buggy_pr43 (p : ArchPerms) (m : PointerMode) :
    ArchPerms × PointerMode :=
  let (p', m') := legalizePermsAndMode_64 p m
  ({ p' with SL := p.SL && p'.C }, m')

/-- **Regression Test 11 (PR #43)**: `legalizePermsAndMode_64_rules` (`SL → C ∧ W`) is
    **FORMALLY FALSE** on `legalizePermsAndMode_64_buggy_pr43`! -/
theorem buggy_legalizePermsAndMode_sl_caught :
    ¬ (∀ (p : ArchPerms) (m : PointerMode),
        let r := legalizePermsAndMode_64_buggy_pr43 p m
        r.1.SL = true → r.1.C = true ∧ r.1.W = true) := by
  intro hspec
  let pBad : ArchPerms :=
    { R := true, W := false, C := true, X := false, LM := false, SL := true, LG := false, ASR := false }
  have hcw := hspec pBad PointerMode.IntPtrMode (by decide)
  have hw : (legalizePermsAndMode_64_buggy_pr43 pBad PointerMode.IntPtrMode).1.W = false := by decide
  rw [hw] at hcw
  cases hcw.2

/-! ### 13. Bug 12 — `mtvec` / `prepare_trap_vector` Unrepresentable Bounds Corruption -/

/-- Bounded small capability `[0x0000, 0x0100)` (`E = 0`) placed at `0x2FFD` (Vectored mode,
    2 bytes below its representable limit `R = 0x3000`). -/
private def smallEdgeMtvec : Capability :=
  { root_cap with internal_exponent := false, E := 0, B := 0#14, T := 0x100#14, address := 0x2FFD#64 }

/-- **Regression Test 12 (`mtvec` / REAL `prepare_trap_vector`)**:
    Proves directly on the **REAL** `LeanRV64D.Functions.prepare_trap_vector` (which blindly
    executes `set_next_pcc { tvec with address := addr }` WITHOUT calling `setCapAddrChecked`)
    that WITHOUT `tvec_y_vector_range_check`'s representability invariant `hpre`, a vectored
    interrupt (`cause = 1`, target `0x3000`) **silently corrupts the bounds of tagged `nextPCC`**
    from `[0x0000, 0x0100)` to `[0x4000, 0x4100)` — **refuting `AllCapsBoundedBy Auth`!** -/
theorem real_prepare_trap_vector_requires_mtvec_range_check :
    ¬ (∀ (Auth : AuthoritySet) (p : Privilege) (c : BitVec 64),
        PreservesInv (AllCapsBoundedBy Auth) (prepare_trap_vector p c) (fun _ => True)) := by
  intro hspec
  let Auth : AuthoritySet := derivableFrom (fun cap => cap = smallEdgeMtvec)
  let s0 : State :=
    { (default : State) with
      regs := ((∅ : Std.ExtDHashMap Register RegisterType).insert
        Register.mtvec_y smallEdgeMtvec).insert
        Register.debug_mode_active false }
  have hwf_m : capWellFormed smallEdgeMtvec := by intro _; decide
  have hcb_m : capBounds smallEdgeMtvec = some (0, 0x100) := by decide
  have hall0 : AllCapsBoundedBy Auth s0 := by
    intro r v hget
    unfold s0 at hget
    rw [Std.ExtDHashMap.get?_insert] at hget
    split at hget
    · rename_i h; have hr : Register.debug_mode_active = r := eq_of_beq h; subst hr; cases hget
      trivial
    · rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i h; have hr : Register.mtvec_y = r := eq_of_beq h; subst hr; cases hget
        exact Or.inr ⟨smallEdgeMtvec, rfl,
          capLeq_refl_of_wf hwf_m (fun _ => ⟨0, 0x100, hcb_m⟩)⟩
      · simp at hget
  -- Vectored interrupt cause = 1: `tvec_addr(0x2FFD, 0x8000...0001) = some 0x3000`.
  let mcause1 : BitVec 64 := 0x8000000000000001#64
  let corrupted : Capability := { smallEdgeMtvec with address := 0x3000#64 }
  let s1 : State := { s0 with regs := s0.regs.insert Register.nextPCC corrupted }
  have hrun : (prepare_trap_vector Privilege.Machine mcause1).run s0 =
      EStateM.Result.ok 0x3000#64 s1 := by
    unfold prepare_trap_vector
    simp only [Bind.bind, EStateM.run, EStateM.bind]
    have hmtv : (readReg Register.mtvec_y) s0 = EStateM.Result.ok smallEdgeMtvec s0 :=
      readReg_eval (by unfold s0; simp [Std.ExtDHashMap.get?_insert])
    have hdbg : (readReg Register.debug_mode_active) s0 = EStateM.Result.ok false s0 :=
      readReg_eval (by unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp)
    have hta : tvec_addr (Mk_Mtvec smallEdgeMtvec.address) mcause1 = some 0x3000#64 := by decide
    have hconv : (convertInvalidAddrCap corrupted) s0 = EStateM.Result.ok corrupted s0 := by
      unfold convertInvalidAddrCap
      simp only [convertInvalidAddrBits, validAddr, bne_self_eq_false, Bool.false_and,
                 Functions.not, Bool.not_false, Bool.true_or, Bool.or_true, Bool.and_true,
                 andM, toBool, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, clearTagIf]
      have hcb_c : capBounds corrupted = some (0x4000, 0x4100) := by decide
      unfold capBoundsInfinite
      simp only [Bind.bind, EStateM.bind]
      rw [getCapBounds_eq_of_capBounds corrupted s0 0x4000 0x4100 hcb_c]
      simp [decodedBoundsInfinite, Pure.pure, EStateM.pure]
    rw [hmtv]; dsimp only
    rw [hta]; dsimp only
    simp only [EStateM.bind]
    rw [hdbg]; dsimp only
    simp only [Functions.not, Bool.not_false, ↓reduceIte, set_next_pcc, Bind.bind, EStateM.bind]
    rw [hconv]; dsimp only
    rfl
  have hall1 := (hspec Auth Privilege.Machine mcause1 s0 0x3000#64 s1 hall0 hrun).1
  have hnpcc : s1.regs.get? Register.nextPCC = some corrupted := by
    unfold s1; rw [Std.ExtDHashMap.get?_insert]; simp
  have hhold := hall1 Register.nextPCC corrupted hnpcc
  rcases hhold with huntag | ⟨src, hsrc, hle⟩
  · cases huntag
  · subst hsrc
    obtain ⟨b1, t1, b2, t2, hb1, hb2, _, htle⟩ := (hle rfl).2.2.2.1
    have hcb_c : capBounds corrupted = some (0x4000, 0x4100) := by decide
    rw [hcb_c] at hb1; rw [hcb_m] at hb2
    cases hb1; cases hb2
    omega

/-! ### 14. Bug 13 — Missing `¬canC` Tag Clear on Capability Store -/

/-- Valid capability with `R=1, W=1, C=0, X=0, LM=0, SL=0, LG=0, ASR=0, CapPtrMode`
    (`ap_p = 0b000001100 = 0x00C`). Has `R` and `W`, lacks `C`. -/
private def capRWNoC : Capability :=
  { root_cap with ap_p := 0x00C#9 }

/-- Valid capability with `R=1, W=0, C=1, X=0, LM=0, SL=0, LG=0, ASR=0, CapPtrMode`
    (`ap_p = 0b000001010 = 0x00A`). Has `R` and `C`, lacks `LG` and `LM`. -/
private def capRCNoLGLM : Capability :=
  { root_cap with ap_p := 0x00A#9 }

/-- **BUGGY capability store preparation**: omits `clearTagIf c (not (canC auth_val))`
    before calling `legalizeStoredPermissions`. -/
def store_cap_prep_buggy_no_C_clear (rs2 : regidx) (auth_val : Capability) : SailM Capability := do
  let c ← rY_bits rs2
  legalizeStoredPermissions c auth_val

/-- **Regression Test 13 (`¬canC` → no tag)**: `store_cap_prep_spec`'s `¬canC → rs2_cap.tag = false`
    property is **FORMALLY FALSE** on `store_cap_prep_buggy_no_C_clear`! -/
theorem buggy_store_cap_prep_no_C_clear_caught :
    ¬ (∀ (rs2 : regidx) (auth_val rs2_cap : Capability) (s s' : State),
        (canC auth_val).run s = EStateM.Result.ok false s →
        (store_cap_prep_buggy_no_C_clear rs2 auth_val).run s = EStateM.Result.ok rs2_cap s' →
        rs2_cap.tag = false) := by
  intro hspec
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.x1 root_cap }
  have hnoC : (canC capRWNoC).run s0 = EStateM.Result.ok false s0 := rfl
  have hrun : (store_cap_prep_buggy_no_C_clear (regidx.Regidx 1#5) capRWNoC).run s0 =
      EStateM.Result.ok root_cap s0 := by
    have hr1 : (rY_bits (regidx.Regidx 1#5)) s0 = EStateM.Result.ok root_cap s0 := by
      unfold rY_bits rY rX_full
      exact readReg_eval (by unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp)
    change (EStateM.bind (rY_bits (regidx.Regidx 1#5)) (fun c => legalizeStoredPermissions c capRWNoC)) s0 = _
    simp only [EStateM.bind]
    rw [hr1]; rfl
  have htag := hspec (regidx.Regidx 1#5) capRWNoC root_cap s0 s0 hnoC hrun
  cases htag

/-! ### 15. Bug 14 — Missing `¬canLG` Enforcement on Capability Load -/

/-- **BUGGY `legalizeLoadedPermissions` (missing `LG` enforcement)**: strips `W`/`LM`
    when `¬canLM auth`, but omits `restrictLoadedG` and omits clearing `LG` when `¬canLG auth`! -/
def legalizeLoadedPermissions_buggy_no_LG (loaded auth : Capability) : SailM Capability := do
  if loaded.tag && Functions.not (capIsSealed loaded) && Functions.not (← canLM auth) then
    let p ← getArchPermsLegalized loaded
    setArchPerms loaded { p with W := false, LM := false }
  else
    pure loaded

/-- **Regression Test 14 (`¬canLG` → `g = 0#1 ∧ ¬canLG`)**:
    `legalizeLoadedPermissions_without_LG` is **FORMALLY FALSE** on
    `legalizeLoadedPermissions_buggy_no_LG`! -/
theorem buggy_legalizeLoadedPermissions_no_LG_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLG auth).run s = EStateM.Result.ok false s →
        (legalizeLoadedPermissions_buggy_no_LG loaded auth).run s = EStateM.Result.ok res s' →
        (loaded.tag = true → res.g = 0#1) ∧
        (loaded.tag = true → capIsSealed loaded = false →
          (canLG res).run s' = EStateM.Result.ok false s')) := by
  intro hspec
  let s0 : State := default
  have hnoLG : (canLG capRCNoLGLM).run s0 = EStateM.Result.ok false s0 := rfl
  let expected : Capability := { root_cap with ap_p := 0b010111011#9 }
  have hrun : (legalizeLoadedPermissions_buggy_no_LG root_cap capRCNoLGLM).run s0 =
      EStateM.Result.ok expected s0 := rfl
  have hg0 := (hspec root_cap capRCNoLGLM s0 expected s0 hnoLG hrun).1 rfl
  cases hg0

/-! ### 16. Bug 15 — Missing `¬canLM` Enforcement on Capability Load -/

/-- **BUGGY `legalizeLoadedPermissions` (missing `LM` enforcement)**: runs `restrictLoadedG`
    and clears `LG` when `¬canLG auth`, but forgets to clear `W`/`LM` when `¬canLM auth`! -/
def legalizeLoadedPermissions_buggy_no_LM (loaded auth : Capability) : SailM Capability := do
  let loaded_cap ← restrictLoadedG loaded auth
  if loaded_cap.tag && Functions.not (capIsSealed loaded_cap) && Functions.not (← canLG auth) then
    let p ← getArchPermsLegalized loaded_cap
    setArchPerms loaded_cap { p with LG := false }
  else
    pure loaded_cap

/-- **Regression Test 15 (`¬canLM` → `¬canW ∧ ¬canLM ∧ ¬canSL`)**:
    `legalizeLoadedPermissions_without_LM` is **FORMALLY FALSE** on
    `legalizeLoadedPermissions_buggy_no_LM`! -/
theorem buggy_legalizeLoadedPermissions_no_LM_caught :
    ¬ (∀ (loaded auth : Capability) (s : State) (res : Capability) (s' : State),
        (canLM auth).run s = EStateM.Result.ok false s →
        (legalizeLoadedPermissions_buggy_no_LM loaded auth).run s = EStateM.Result.ok res s' →
        loaded.tag = true → capIsSealed loaded = false →
          (canW res).run s' = EStateM.Result.ok false s' ∧
          (canLM res).run s' = EStateM.Result.ok false s' ∧
          (canSL res).run s' = EStateM.Result.ok false s') := by
  intro hspec
  let s0 : State := default
  have hnoLM : (canLM capRCNoLGLM).run s0 = EStateM.Result.ok false s0 := rfl
  let expected : Capability := { root_cap with g := 0#1, ap_p := 0b101111111#9 }
  have hrun : (legalizeLoadedPermissions_buggy_no_LM root_cap capRCNoLGLM).run s0 =
      EStateM.Result.ok expected s0 := rfl
  have ⟨hW, _, _⟩ := hspec root_cap capRCNoLGLM s0 expected s0 hnoLM hrun rfl rfl
  have hWtrue : (match (canW expected).run s0 with | .ok b _ => b | .error _ _ => false) = true := by
    decide
  rw [hW] at hWtrue; cases hWtrue

/-! ### 17. Bug 16 — Missing `CapLoadClear` on `pte.Y = 0` (`mstatus.YRGE = 0`) -/

/-- **BUGGY `pte_permission_ok` (`Y = 0` fails to clear loaded tag)**: forces
    `cap_load_behaviour := CapLoadOk` even when `pte.Y = 0` on a tagged read! -/
def pte_permission_ok_buggy_y0_no_clear
    (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
    (pte : BitVec 8) (pte_ext : Option (BitVec 10)) (ptw : ext_ptw) : SailM (Bool × ext_ptw) := do
  let (ok, ptw') ← pte_permission_ok ac priv mxr do_sum pte pte_ext ptw
  pure (ok, { ptw' with cap_load_behaviour := CapLoadBehaviour.CapLoadOk })

/-- **Regression Test 16 (`pte.Y = 0` → `CapLoadClear`)**:
    `pte_permission_ok_YRGE0_spec` is **FORMALLY FALSE** on
    `pte_permission_ok_buggy_y0_no_clear`! -/
theorem buggy_pte_y0_no_cap_load_clear_caught :
    ¬ (∀ (priv : Privilege) (mxr do_sum : Bool) (pte : BitVec 8) (ext : BitVec 10)
          (ptw : ext_ptw) (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State),
        s.regs.get? Register.mstatus = some ms →
        _get_Mstatus_YRGE ms = 0#1 →
        _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext)) = 0#1 →
        (pte_permission_ok_buggy_y0_no_clear
          (AccessType.Read ext_access_type.Tagged) priv mxr do_sum pte (some ext) ptw).run s =
          EStateM.Result.ok (ok, ptw') s' →
        ptw'.cap_load_behaviour = CapLoadBehaviour.CapLoadClear) := by
  intro hspec
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.mstatus 0#64 }
  have hms : s0.regs.get? Register.mstatus = some 0#64 := by
    unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp
  have hrun : (pte_permission_ok_buggy_y0_no_clear
      (AccessType.Read ext_access_type.Tagged) Privilege.User false false 0xFF#8 (some 0#10) init_ext_ptw).run s0 =
      EStateM.Result.ok (true, { cap_load_behaviour := CapLoadBehaviour.CapLoadOk, cheri_page_fault := none }) s0 := by
    unfold pte_permission_ok_buggy_y0_no_clear pte_permission_ok pte_rwxu_permission_ok
    simp only [Bind.bind, EStateM.run, EStateM.bind, Pure.pure, EStateM.pure,
               readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
               EStateM.get, hms]
    rfl
  have hclr := hspec Privilege.User false false 0xFF#8 0#10 init_ext_ptw s0 0#64 true _ s0
    hms (by decide) (by decide) hrun
  cases hclr

/-! ### 18. Bug 17 — REAL Svade `pte.YD = 0` + `pte.D = 0` Spec Violation -/

/-- **Regression Test 17 (REAL Sail bug in `cheri_vmem_pte_ext.sail`)**:
    Proves directly on the **REAL** `LeanRV64D.Functions.pte_permission_ok` and
    `LeanRV64D.Functions.translationException` that the RISC-V CHERI `Svyrg` Step 10
    requirement — under Svade (`plat_enable_dirty_update = false`), a tagged capability
    store to a writable page with `YRGE = 1, YW = 1, YD = 0, D = 0` MUST raise
    `CheriPage_St` (cause 36) rather than `E_SAMO_Page_Fault` (cause 15) — is
    **FORMALLY FALSE** on the current Sail model! -/
theorem real_svade_yd0_d0_violates_svyrg_step10 :
    ¬ (∀ (pte_flags : BitVec 8) (pte_ext : BitVec 10) (s : State) (ms : BitVec 64)
          (ok : Bool) (ptw' : ext_ptw) (s' : State) (exc : ExceptionType) (s'' : State),
        s.regs.get? Register.mstatus = some ms →
        _get_Mstatus_YRGE ms = 1#1 →
        _get_PTE_Flags_V pte_flags = 1#1 →
        _get_PTE_Flags_U pte_flags = 1#1 →
        _get_PTE_Flags_R pte_flags = 1#1 →
        _get_PTE_Flags_W pte_flags = 1#1 →
        _get_PTE_Flags_A pte_flags = 1#1 →
        _get_PTE_Flags_D pte_flags = 0#1 →
        _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 1#1 →
        _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy pte_ext)) = 0#1 →
        (pte_permission_ok (AccessType.Write ext_access_type.Tagged) Privilege.User false false
          pte_flags (some pte_ext) init_ext_ptw).run s = EStateM.Result.ok (ok, ptw') s' →
        (translationException (AccessType.Write ext_access_type.Tagged)
          (PTW_Error.PTW_No_Permission ()) ptw').run s' = EStateM.Result.ok exc s'' →
        exc = ExceptionType.E_Extension
          (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_St))) := by
  intro hspec
  let ms : BitVec 64 := _update_Mstatus_YRGE 0#64 1#1
  let s0 : State :=
    { (default : State) with
      regs := (∅ : Std.ExtDHashMap Register RegisterType).insert Register.mstatus ms }
  have hms : s0.regs.get? Register.mstatus = some ms := by
    unfold s0; rw [Std.ExtDHashMap.get?_insert]; simp
  obtain ⟨ptw', hperm, _, hexc⟩ :=
    bug_svade_yd0_with_d0_raises_samo_page_fault_not_cheri_st s0 ms hms (by decide)
  have hbad := hspec 0x57#8 0x008#10 s0 ms false ptw' s0 (ExceptionType.E_SAMO_Page_Fault ()) s0
    hms (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hperm hexc
  cases hbad

end CheriProofs.RegressionTests
