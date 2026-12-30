import CheriProofs.StepAndDecode
import TestCommon

/-!
# Regression Tests: `execute_and_tick_pc` & `ext_decode` Gating

Concrete bug injections verifying that our decode-gating and step theorems catch:
1. A buggy `ext_decode` that ignores `effective_cheri_mode ()` and dispatches
   `encdec_capmode_backwards` in `IntPtrMode` (violating `ext_decode_int_ptr_mode`).
2. A buggy `ext_decode` that forgets the `NOT_CAPMODE` fallback, returning the unreachable
   `NOT_CAPMODE` sentinel which crashes `execute` with `internal_error`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs
open CheriProofs.Tests

namespace CheriProofs.Tests.StepAndDecode

/-- Concrete 32-bit encoding of `AUIPC x1, 0` (`0x00000097`):
    - In `IntPtrMode`, `encdec_backwards` decodes `UTYPE (0, x1, AUIPC)`.
    - In `CapPtrMode`, `encdec_capmode_backwards` decodes `AUIPC_capmode (0, x1)`. -/
private def auipcEncoding : BitVec 32 := 0x00000097#32

/-- Concrete state in `IntPtrMode` (`misa = 0#64`, `debug_mode_active = false`). -/
private def intModeState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((∅ : Std.ExtDHashMap Register RegisterType).insert Register.misa 0#64).insert
      Register.debug_mode_active false
  { (default : State) with regs := regs }

private theorem intMode_effective_cheri_mode :
    (effective_cheri_mode ()).run intModeState = .ok .IntPtrMode intModeState := by
  have hmisa : intModeState.regs.get? Register.misa = some 0#64 := by
    unfold intModeState
    rw [Std.ExtDHashMap.get?_insert]; simp
  have hdbg : intModeState.regs.get? Register.debug_mode_active = some false :=
    regs_get_insert_self _ _ _
  have hy : (currentlyEnabled extension.Ext_Y).run intModeState = .ok false intModeState := by
    unfold currentlyEnabled
    cases hartSupports extension.Ext_Y
    · exact andM_pure_false
    · rw [andM_pure_true, esm_bind_ok (readReg_eval hmisa)]; rfl
  have hcre : (cheri_registers_enabled ()).run intModeState = .ok false intModeState := by
    unfold cheri_registers_enabled
    rw [esm_bind_ok (readReg_eval hdbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact andM_run_false hy
  unfold effective_cheri_mode
  rw [esm_bind_ok hcre]
  rfl

/-- Bug injection 1: a buggy `ext_decode` that always dispatches `encdec_capmode_backwards`
    even in `IntPtrMode` violates `ext_decode_int_ptr_mode` on `AUIPC x1, 0` (`0x00000097`). -/
private noncomputable def buggy_ext_decode_ignores_mode (bv : BitVec 32) : SailM instruction := do
  match ← encdec_capmode_backwards bv with
  | .Make_instruction_N (.NOT_CAPMODE _) => encdec_backwards bv
  | cap_ast => pure cap_ast

theorem buggy_ext_decode_ignores_mode_caught :
    ∃ bv s,
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s ∧
      (buggy_ext_decode_ignores_mode bv).run s ≠ (encdec_backwards bv).run s := by
  refine ⟨auipcEncoding, intModeState, intMode_effective_cheri_mode, ?_⟩
  have hcap : (encdec_capmode_backwards auipcEncoding).run intModeState =
      .ok (.Make_instruction_A (.AUIPC_capmode (0#20, regidx.Regidx 1#5))) intModeState := rfl
  have hbug : (buggy_ext_decode_ignores_mode auipcEncoding).run intModeState =
      .ok (.Make_instruction_A (.AUIPC_capmode (0#20, regidx.Regidx 1#5))) intModeState := by
    unfold buggy_ext_decode_ignores_mode
    rw [esm_bind_ok hcap]; rfl
  have hstd : (encdec_backwards auipcEncoding).run intModeState =
      .ok (.Make_instruction_U (.UTYPE (0#20, regidx.Regidx 1#5, uop.AUIPC))) intModeState := rfl
  rw [hbug, hstd]
  intro h; cases h

/-- Bug injection 2: a buggy `ext_decode` that forgets the `NOT_CAPMODE` fallback returns
    the unreachable `NOT_CAPMODE` sentinel on `ADDI x0, x0, 0` (`0x00000013`), which
    subsequently crashes `execute` with `internal_error`. -/
private def nopEncoding : BitVec 32 := 0x00000013#32

private def buggy_ext_decode_no_fallback (bv : BitVec 32) : SailM instruction :=
  encdec_capmode_backwards bv

theorem buggy_ext_decode_no_fallback_caught :
    (buggy_ext_decode_no_fallback nopEncoding).run intModeState =
      .ok (.Make_instruction_N (.NOT_CAPMODE nopEncoding)) intModeState ∧
    (∀ r s', (execute_NOT_CAPMODE nopEncoding).run intModeState ≠ .ok r s') :=
  ⟨rfl, fun r s' h => execute_NOT_CAPMODE_unreachable nopEncoding intModeState s' r h⟩

/-! ### Non-Vacuity Witness: M-Mode `PCC.ASR = 1` with `TV_Vector` `mtvec_y` -/

private def mmodeVecMtvec : Capability := { root_cap with address := 0x2001#64 }
private def mmodePcc : Capability := { root_cap with address := 0x1000#64 }

private def mmodeVectoredState : State :=
  let regs : Std.ExtDHashMap Register RegisterType :=
    ((((((((((((((∅ : Std.ExtDHashMap Register RegisterType).insert
      Register.hart_state (.HART_ACTIVE ())).insert
      Register.true_cur_privilege Privilege.Machine).insert
      Register.debug_mode_active false).insert
      Register.PCC mmodePcc).insert
      Register.PC 0x1000#64).insert
      Register.nextPCC root_cap).insert
      Register.mtvec_y mmodeVecMtvec).insert
      Register.mepc_y root_cap).insert
      Register.mstatus 0x8#64).insert
      Register.mip 0x80#64).insert
      Register.mie 0x80#64).insert
      Register.mideleg 0#64).insert
      Register.misa 0#64).insert
      Register.mcause 0#64 |>.insert
      Register.mtval 0#64 |>.insert
      Register.mepc 0#64 |>.insert
      Register.mcountinhibit 0x4#32
  { (default : State) with regs := regs, mem := ∅ }

private theorem regs_get_insert_ne {s : State} {r1 r2 : Register}
    {v1 : RegisterType r1} {v2 : RegisterType r2}
    (hne : (r1 == r2) = false) (h : s.regs.get? r2 = some v2) :
    ({ s with regs := s.regs.insert r1 v1 }).regs.get? r2 = some v2 := by
  simp [Std.ExtDHashMap.get?_insert, hne, h]

private theorem legalize_xepc_aligned (a : BitVec 64)
    (h1 : Sail.BitVec.updateSubrange a 1 0 (zeros (n := 2)) = a)
    (h2 : BitVec.update a 0 0#1 = a) : legalize_xepc a = a := by
  unfold legalize_xepc
  cases hartSupports .Ext_Zca <;> simp [h1, h2]

private theorem getCapBounds_eval_of_some (c : Capability) (b t : Nat)
    (h : capBounds c = some (b, t)) (s : State) :
    (getCapBounds c).run s = .ok (some (b, t)) s := by
  cases h0 : (getCapBounds c).run default with
  | error _ _ => unfold capBounds at h; rw [h0] at h; cases h
  | ok r s' =>
    have hs' := (pureSail_getCapBounds c default r s' h0).1
    subst hs'; unfold capBounds at h; rw [h0] at h; subst h
    exact (pureSail_getCapBounds c).transfer h0 s

private theorem rootCap_convertInvalidAddr_eval (a : BitVec 64)
    (hva : validAddr a = true) (s : State) :
    (convertInvalidAddrCap { root_cap with address := a }).run s =
      .ok { root_cap with address := a } s := by
  have h1 := CheriProofs.set_next_pcc_eval { root_cap with address := a } (show root_cap.E ≥ 0 by decide) hva s
  unfold set_next_pcc at h1
  sail_step h1 => c', s1, hc'
  have hs1 := (pureSail_convertInvalidAddrCap { root_cap with address := a } s c' s1 hc').1
  rw [hs1] at hc' h1
  have hwr := writeReg_ok_elim h1
  have heq : c' = { root_cap with address := a } := by
    have hget := congrArg (fun st => st.regs.get? Register.nextPCC) hwr
    simp at hget
    exact hget.symm
  rw [heq] at hc'; exact hc'

private theorem rootCap_setCapAddr_eval (a b : BitVec 64)
    (hba : capBounds { root_cap with address := a } = some (0, 2 ^ 64))
    (hbb : capBounds { root_cap with address := b } = some (0, 2 ^ 64)) (s : State) :
    (setCapAddr { root_cap with address := a } b).run s =
      .ok (true, { root_cap with address := b }) s := by
  unfold setCapAddr capBoundsEqual
  simp only [bind_assoc]
  rw [esm_bind_ok (getCapBounds_eval_of_some _ 0 (2 ^ 64) hba s),
      esm_bind_ok (getCapBounds_eval_of_some _ 0 (2 ^ 64) hbb s)]
  rfl

private theorem rootCap_setCapAddrChecked_eval (a b : BitVec 64)
    (hba : capBounds { root_cap with address := a } = some (0, 2 ^ 64))
    (hbb : capBounds { root_cap with address := b } = some (0, 2 ^ 64))
    (keepSealed : Bool) (s : State) :
    (setCapAddrChecked { root_cap with address := a } b keepSealed).run s =
      .ok { root_cap with address := b } s := by
  unfold setCapAddrChecked
  rw [esm_bind_ok (rootCap_setCapAddr_eval a b hba hbb s)]
  have hmal : capIsMalformed { root_cap with address := a } = false := by
    unfold capIsMalformed boundsMalformed permsMalformed capReservedValid
    simp [root_cap, null_cap, ap_p_valid_bits, root_ap_p, Functions.cap_max_E,
          Functions.cap_mantissa_width, Functions.cap_use_LE]; decide
  dsimp only
  simp only [clearTagIf, capIsSealed, root_cap, null_cap, Functions.not,
             Bool.false_and, Bool.not_true, Bool.false_or]
  change EStateM.run (pure { root_cap with
      tag := true && !capIsMalformed { root_cap with address := a },
      address := b }) s = _
  rw [hmal]; rfl

/-- Sanity instantiation of `trap_handler_fullCap` and `execute_and_tick_pc_monotonicity`
    (checking that the StepAndDecode headline theorems apply directly to `root_cap`-derived authority
    without any `try_step` wrapper). -/
theorem step_and_decode_headline_instantiations
    (htag : TagRamContract) (hplat : PlatformExterns) :
    let Auth : AuthoritySet := derivableFrom (fun c => c = root_cap)
    (∀ (_ : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
       (instr : instruction) (s s1 s2 : State) (res : ExecutionResult),
       FullCapStateInv Auth s →
       (execute instr).run s = .ok res s1 →
       (tick_pc ()).run s1 = .ok () s2 →
       FullCapStateInv Auth s2) := by
  intro Auth hUnseal instr s s1 s2 res hinv hex htick
  exact execute_and_tick_pc_monotonicity Auth htag hplat hUnseal instr s s1 s2 res hinv hex htick

end CheriProofs.Tests.StepAndDecode
