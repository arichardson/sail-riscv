import CheriProofs.StepAndDecode
import CheriProofs.RvyGatingAndExactSpecs
import TestCommon

/-!
# Regression Tests: `try_step` / `run_hart_active` & `ext_decode` Gating

Concrete bug injections verifying that our decode-gating and whole-step theorems catch:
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
    have hspec := currentlyEnabled_Y_spec intModeState 0#64 hmisa
    rw [hspec]
    cases hartSupports extension.Ext_Y <;> rfl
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

private theorem mmodeVectored_eval_try_step :
    ∃ s', (try_step 0 false).run mmodeVectoredState = .ok false s' ∧
      s'.regs.get? Register.PC = some 0x201C#64 := by
  let s0 := mmodeVectoredState
  have hget_hs : s0.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_priv : s0.regs.get? Register.true_cur_privilege = some .Machine := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_dbg : s0.regs.get? Register.debug_mode_active = some false := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_pcc : s0.regs.get? Register.PCC = some mmodePcc := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_pc : s0.regs.get? Register.PC = some 0x1000#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mtvec : s0.regs.get? Register.mtvec_y = some mmodeVecMtvec := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mepc_y : s0.regs.get? Register.mepc_y = some root_cap := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_ms : s0.regs.get? Register.mstatus = some 0x8#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mip : s0.regs.get? Register.mip = some 0x80#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mie : s0.regs.get? Register.mie = some 0x80#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mid : s0.regs.get? Register.mideleg = some 0#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_misa : s0.regs.get? Register.misa = some 0#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mc : s0.regs.get? Register.mcause = some 0#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mepc : s0.regs.get? Register.mepc = some 0#64 := by
    unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
  have hget_mci : s0.regs.get? Register.mcountinhibit = some 0x4#32 := by
    unfold s0 mmodeVectoredState; simp
  have hcur0 : (cur_privilege ()).run s0 = .ok .Machine s0 := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hget_dbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact readReg_eval hget_priv
  have hinc : (should_inc_minstret .Machine).run s0 = .ok false s0 := by
    unfold should_inc_minstret get_countinhibit _root_.andM toBool
    have hci : (do
        let __do_lift ← readReg Register.mcountinhibit
        pure (Mk_Counterin (__do_lift ||| sys_force_countinhibit_bits ()))).run s0 =
        .ok (Mk_Counterin (0x4#32 ||| sys_force_countinhibit_bits ())) s0 := by
      rw [esm_bind_ok (readReg_eval hget_mci)]; rfl
    rw [esm_bind_ok hci]
    have hir : _get_Counterin_IR (Mk_Counterin (0x4#32 ||| sys_force_countinhibit_bits ())) = 1#1 := by
      unfold _get_Counterin_IR Mk_Counterin Sail.BitVec.extractLsb
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have : i = 0 := by omega
      subst this
      simp
    rw [hir]; rfl
  let s1 := { s0 with regs := s0.regs.insert Register.minstret_increment false }
  have hhs1 : s1.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := regs_get_insert_ne rfl hget_hs
  have hdbg1 : s1.regs.get? Register.debug_mode_active = some false := regs_get_insert_ne rfl hget_dbg
  have hpriv1 : s1.regs.get? Register.true_cur_privilege = some .Machine := regs_get_insert_ne rfl hget_priv
  have hmisa1 : s1.regs.get? Register.misa = some 0#64 := regs_get_insert_ne rfl hget_misa
  have hmid1 : s1.regs.get? Register.mideleg = some 0#64 := regs_get_insert_ne rfl hget_mid
  have hmip1 : s1.regs.get? Register.mip = some 0x80#64 := regs_get_insert_ne rfl hget_mip
  have hmie1 : s1.regs.get? Register.mie = some 0x80#64 := regs_get_insert_ne rfl hget_mie
  have hms1 : s1.regs.get? Register.mstatus = some 0x8#64 := regs_get_insert_ne rfl hget_ms
  have hpc1 : s1.regs.get? Register.PC = some 0x1000#64 := regs_get_insert_ne rfl hget_pc
  have hmc1 : s1.regs.get? Register.mcause = some 0#64 := regs_get_insert_ne rfl hget_mc
  have hmepcy1 : s1.regs.get? Register.mepc_y = some root_cap := regs_get_insert_ne rfl hget_mepc_y
  have hmepc1 : s1.regs.get? Register.mepc = some 0#64 := regs_get_insert_ne rfl hget_mepc
  have hmtv1 : s1.regs.get? Register.mtvec_y = some mmodeVecMtvec := regs_get_insert_ne rfl hget_mtvec
  have hpcc1 : s1.regs.get? Register.PCC = some mmodePcc := regs_get_insert_ne rfl hget_pcc
  have hdi : (dispatchInterrupt .Machine).run s1 = .ok (some (.I_M_Timer, .Machine)) s1 := by
    unfold dispatchInterrupt getPendingSet
    have hnoS : (currentlyEnabled .Ext_S).run s1 = .ok false s1 := by
      unfold currentlyEnabled
      cases hartSupports .Ext_S
      · exact andM_pure_false
      · rw [andM_pure_true, esm_bind_ok (readReg_eval hmisa1)]; rfl
    have hassert : ((currentlyEnabled .Ext_S) <||> (do pure ((← readReg Register.mideleg) == zeros (n := 64)))).run s1 = .ok true s1 := by
      unfold _root_.orM toBool; rw [esm_bind_ok hnoS]; simp only [instToBoolBool]
      rw [esm_bind_ok (readReg_eval hmid1)]; rfl
    simp only [bind_assoc]
    rw [esm_bind_ok hassert]
    simp only [sail_assert, PreSail.sail_assert, ↓reduceIte, pure_bind]
    rw [esm_bind_ok (readReg_eval hmip1), esm_bind_ok (readReg_eval hmie1), esm_bind_ok (readReg_eval hmid1)]
    rw [esm_bind_ok (readReg_eval hmip1), esm_bind_ok (readReg_eval hmie1), esm_bind_ok (readReg_eval hmid1)]
    have hm_ie : (pure (Privilege.Machine == Privilege.Machine) <&&>
        (do let x ← readReg Register.mstatus; pure (_get_Mstatus_MIE x == 1#1))).run s1 = .ok true s1 := by
      rw [show (Privilege.Machine == Privilege.Machine) = true from rfl, andM_pure_true,
          esm_bind_ok (readReg_eval hms1)]; rfl
    have hs_ie : (pure (Privilege.Machine == Privilege.Supervisor) <&&>
        (do let x ← readReg Register.mstatus; pure (_get_Mstatus_SIE x == 1#1))).run s1 = .ok false s1 := by
      rw [show (Privilege.Machine == Privilege.Supervisor) = false from rfl, andM_pure_false]
    rw [esm_bind_ok hm_ie, esm_bind_ok hs_ie]
    rfl
  let s2 := { s1 with regs := s1.regs.insert Register.mcause (Sail.BitVec.updateSubrange 0#64 (64 -i 1) (64 -i 1) (bool_to_bits true)) }
  let mcause_val := Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange 0#64 (64 -i 1) (64 -i 1) (bool_to_bits true)) (64 -i 2) 0 (zero_extend (m := 64 -i 1) (interruptType_to_bits .I_M_Timer))
  let s3 := { s2 with regs := s2.regs.insert Register.mcause mcause_val }
  let ms_a := Sail.BitVec.updateSubrange 0x8#64 7 7 (_get_Mstatus_MIE 0x8#64)
  let s4 := { s3 with regs := s3.regs.insert Register.mstatus ms_a }
  let ms_b := Sail.BitVec.updateSubrange ms_a 3 3 0#1
  let s5 := { s4 with regs := s4.regs.insert Register.mstatus ms_b }
  let ms_c := Sail.BitVec.updateSubrange ms_b 12 11 (privLevel_to_bits .Machine)
  let s6 := { s5 with regs := s5.regs.insert Register.mstatus ms_c }
  let s7 := { s6 with regs := s6.regs.insert Register.mtval (tval none) }
  let mepc_new : Capability := { root_cap with address := 0x1000#64 }
  let s8 := { s7 with regs := s7.regs.insert Register.mepc_y mepc_new }
  let s9 := { s8 with regs := s8.regs.insert Register.true_cur_privilege .Machine }
  let npcc_new : Capability := { root_cap with address := 0x201C#64 }
  let s10 := { s9 with regs := s9.regs.insert Register.nextPCC npcc_new }
  let s11 := { s10 with regs := s10.regs.insert Register.mepc_y mepc_new }
  let s12 := { s11 with regs := s11.regs.insert Register.nextPC 0x201C#64 }
  let s13 := { s12 with regs := s12.regs.insert Register.PCC npcc_new }
  let s14 := { s13 with regs := s13.regs.insert Register.PC 0x201C#64 }
  have hms3 : s3.regs.get? Register.mstatus = some 0x8#64 := regs_get_insert_ne rfl (regs_get_insert_ne rfl hms1)
  have hdbg5 : s5.regs.get? Register.debug_mode_active = some false :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hdbg1)))
  have hpriv5 : s5.regs.get? Register.true_cur_privilege = some .Machine :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hpriv1)))
  have hmepcy7 : s7.regs.get? Register.mepc_y = some root_cap :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hmepcy1)))))
  have hms9 : s9.regs.get? Register.mstatus = some ms_c :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_self _ _ _)))
  have hmc9 : s9.regs.get? Register.mcause = some mcause_val :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_self _ _ _))))))
  have htv9 : s9.regs.get? Register.mtval = some (tval none) :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_self _ _ _))
  have hepc9 : s9.regs.get? Register.mepc = some 0#64 :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hmepc1)))))))
  have hmtv9 : s9.regs.get? Register.mtvec_y = some mmodeVecMtvec :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hmtv1)))))))
  have hdbg9 : s9.regs.get? Register.debug_mode_active = some false :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hdbg5)))
  have hdbg10 : s10.regs.get? Register.debug_mode_active = some false := regs_get_insert_ne rfl hdbg9
  have hpcc10 : s10.regs.get? Register.PCC = some mmodePcc :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hpcc1))))))))
  have hhs12 : s12.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_ne rfl hhs1))))))))))
  have hnp12 : s12.regs.get? Register.nextPCC = some npcc_new :=
    regs_get_insert_ne rfl (regs_get_insert_ne rfl (regs_get_insert_self _ _ _))
  have hnpc13 : s13.regs.get? Register.nextPC = some 0x201C#64 :=
    regs_get_insert_ne rfl (regs_get_insert_self _ _ _)
  have hpc14 : s14.regs.get? Register.PC = some 0x201C#64 := regs_get_insert_self _ _ _
  refine ⟨s14, ?_, hpc14⟩
  unfold try_step get_config_print_instr get_config_rvfi
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [esm_bind_ok hcur0, esm_bind_ok hinc]
  rw [esm_bind_ok (show (writeReg Register.minstret_increment false).run s0 = .ok () s1 from rfl)]
  rw [esm_bind_ok (readReg_eval hhs1)]
  have hcur1 : (cur_privilege ()).run s1 = .ok .Machine s1 := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg1)]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact readReg_eval hpriv1
  have hrha : (run_hart_active 0).run s1 = .ok (.Step_Pending_Interrupt (.I_M_Timer, .Machine)) s1 := by
    unfold run_hart_active ext_fetch_hook
    rw [esm_bind_ok hcur1, esm_bind_ok hdi]; rfl
  rw [esm_bind_ok hrha]
  have hcur5 : (cur_privilege ()).run s5 = .ok .Machine s5 := by
    unfold cur_privilege; rw [esm_bind_ok (readReg_eval hdbg5)]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact readReg_eval hpriv5
  have hconv_1000 : convertInvalidAddrBits 0x1000#64 = 0x1000#64 := by
    rw [convertInvalidAddrBits_eq_bv_test]; decide
  have hva_1000 : validAddr 0x1000#64 = true := by rw [validAddr_eq_bv_test]; decide
  have hva_201C : validAddr 0x201C#64 = true := by rw [validAddr_eq_bv_test]; decide
  have hleg_1000 : legalize_xepc 0x1000#64 = 0x1000#64 := legalize_xepc_aligned 0x1000#64 (by decide) (by decide)
  have hcb_0 : capBounds { root_cap with address := root_cap.address } = some (0, 2 ^ 64) := rfl
  have hcb_1000 : capBounds { root_cap with address := 0x1000#64 } = some (0, 2 ^ 64) := rfl
  have hcb_201C : capBounds { root_cap with address := 0x201C#64 } = some (0, 2 ^ 64) := rfl
  have hset_mepc : (set_mepc 0x1000#64).run s7 = .ok () s8 := by
    unfold set_mepc
    rw [hconv_1000, hleg_1000, esm_bind_ok (readReg_eval hmepcy7)]
    unfold setCapCSRAddr
    simp only [bind_assoc]
    have hsc := rootCap_setCapAddrChecked_eval root_cap.address 0x1000#64 hcb_0 hcb_1000 false s7
    rw [show { root_cap with address := root_cap.address } = root_cap from rfl] at hsc
    rw [esm_bind_ok hsc]
    unfold _root_.orM toBool
    rw [show validAddr mepc_new.address = true from hva_1000]; rfl
  have htrack : (track_trap .Machine).run s9 = .ok () s9 := by
    unfold track_trap long_csr_write_callback csr_name_write_callback
    rw [esm_bind_ok (readReg_eval hms9)]
    simp only [show csr_name_map_backwards "mstatus" = pure (0x300#12) from rfl, pure_bind]
    rw [esm_bind_ok (readReg_eval hmc9)]
    simp only [show csr_name_map_backwards "mcause" = pure (0x342#12) from rfl, pure_bind]
    rw [esm_bind_ok (readReg_eval htv9)]
    simp only [show csr_name_map_backwards "mtval" = pure (0x343#12) from rfl, pure_bind]
    rw [esm_bind_ok (readReg_eval hepc9)]
    simp only [show csr_name_map_backwards "mepc" = pure (0x341#12) from rfl, pure_bind]
    rfl
  have hptv : (prepare_trap_vector .Machine mcause_val).run s9 = .ok 0x201C#64 s10 := by
    unfold prepare_trap_vector
    rw [esm_bind_ok (readReg_eval hmtv9)]
    rw [show tvec_addr (Mk_Mtvec mmodeVecMtvec.address) mcause_val = some 0x201C#64 by decide]
    simp only [bind_assoc]
    rw [esm_bind_ok (readReg_eval hdbg9)]
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    have hsn : (set_next_pcc npcc_new).run s9 = .ok () s10 :=
      set_next_pcc_eval (c := npcc_new) s9 (b := 0) (t := 2 ^ 64) hcb_201C hva_201C
    rw [show ({ mmodeVecMtvec with address := 0x201C#64 } : Capability) = npcc_new from rfl]
    rw [esm_bind_ok hsn]; rfl
  have hte : (handle_trap_extension .Machine 0x1000#64).run s10 = .ok () s11 := by
    unfold handle_trap_extension
    rw [esm_bind_ok (readReg_eval hdbg10)]
    simp only [Functions.not, Bool.not_false, ↓reduceIte]
    rw [esm_bind_ok (readReg_eval hpcc10)]
    have hsa : (setCapAddr mmodePcc 0x1000#64).run s10 = .ok (true, mepc_new) s10 :=
      rootCap_setCapAddr_eval 0x1000#64 0x1000#64 hcb_1000 hcb_1000 s10
    rw [esm_bind_ok hsa]
    dsimp only
    unfold set_mepc_y legalize_epc_y
    rw [esm_bind_ok (rootCap_convertInvalidAddr_eval 0x1000#64 hva_1000 s10)]
    dsimp only
    rw [hleg_1000]
    rw [esm_bind_ok (rootCap_setCapAddrChecked_eval 0x1000#64 0x1000#64 hcb_1000 hcb_1000 true s10)]; rfl
  have hwr_eq : ∀ (r : Register) (v : RegisterType r) (st : State),
      (writeReg r v).run st = .ok () { st with regs := st.regs.insert r v } := fun _ _ _ => rfl
  have hcur_eq : ∀ (p : Privilege) (st : State),
      (set_cur_privilege p).run st = .ok () { st with regs := st.regs.insert Register.true_cur_privilege p } :=
    fun _ _ => rfl
  have hnpc_eq : ∀ (v : BitVec 64) (st : State), convertInvalidAddrBits v = v →
      (set_next_pc v).run st = .ok () { st with regs := st.regs.insert Register.nextPC v } :=
    fun v st hv => by unfold set_next_pc; rw [hv]; rfl
  have hconv_201C : convertInvalidAddrBits 0x201C#64 = 0x201C#64 := by
    rw [convertInvalidAddrBits_eq_bv_test]; decide
  have hhi : (handle_interrupt .I_M_Timer .Machine).run s1 = .ok () s12 := by
    unfold handle_interrupt trap_handler get_config_print_platform
    simp only [bind_assoc]
    rw [esm_bind_ok (readReg_eval hpc1)]
    rw [esm_bind_ok (readReg_eval hmc1)]
    rw [esm_bind_ok (hwr_eq Register.mcause _ s1)]
    rw [esm_bind_ok (readReg_eval (regs_get_insert_self _ _ _))]
    rw [esm_bind_ok (hwr_eq Register.mcause mcause_val s2)]
    rw [esm_bind_ok (readReg_eval hms3), esm_bind_ok (readReg_eval hms3)]
    rw [esm_bind_ok (hwr_eq Register.mstatus ms_a s3)]
    rw [esm_bind_ok (readReg_eval (regs_get_insert_self _ _ _))]
    rw [esm_bind_ok (hwr_eq Register.mstatus ms_b s4)]
    rw [esm_bind_ok (readReg_eval (regs_get_insert_self _ _ _))]
    rw [esm_bind_ok hcur5]
    rw [esm_bind_ok (hwr_eq Register.mstatus ms_c s5)]
    rw [esm_bind_ok (hwr_eq Register.mtval (tval none) s6)]
    rw [esm_bind_ok hset_mepc]
    rw [esm_bind_ok (hcur_eq .Machine s8)]
    rw [esm_bind_ok htrack]
    rw [esm_bind_ok (readReg_eval hmc9)]
    rw [esm_bind_ok hptv, esm_bind_ok hte]
    exact hnpc_eq 0x201C#64 s11 hconv_201C
  rw [esm_bind_ok hhi, esm_bind_ok (readReg_eval hhs12)]
  have htick : (tick_pc ()).run s12 = .ok () s14 := by
    unfold tick_pc
    rw [esm_bind_ok (readReg_eval hnp12)]
    rw [esm_bind_ok (readReg_eval (regs_get_insert_self _ _ _))]
    rw [esm_bind_ok (rootCap_setCapAddrChecked_eval 0x201C#64 0x201C#64 hcb_201C hcb_201C false s12)]
    rw [esm_bind_ok (hwr_eq Register.PCC npcc_new s12)]
    rw [esm_bind_ok (readReg_eval hnpc13)]
    rw [esm_bind_ok (hwr_eq Register.PC 0x201C#64 s13)]
    rw [esm_bind_ok (readReg_eval hpc14)]; rfl
  rw [esm_bind_ok htick]
  have hret : ((pure false : SailM Bool) <&&> readReg Register.minstret_increment).run s14 = .ok false s14 := andM_pure_false
  change (do let x ← (pure false : SailM Bool) <&&> readReg Register.minstret_increment; _).run s14 = _
  rw [esm_bind_ok hret]; rfl

/-- **Non-Vacuity Witness (Unconstrained M-Mode `PCC.ASR = 1`, `TV_Vector` `mtvec_y`)**:
    Exhibits a concrete M-mode state with `PCC.ASR = 1` and a `TV_Vector` `mtvec_y`
    satisfying `FullCapStateInv Auth`, executes a real vectored `I_M_Timer` interrupt
    through Sail's top-level `try_step`, lands at `PC = 0x201C` (`0x2000 + 7 * 4`),
    and preserves `FullCapStateInv Auth` via `try_step_monotonicity`. -/
theorem mmode_asr_vectored_try_step_non_vacuous :
    let Auth : AuthoritySet := derivableFrom (fun c => c = root_cap)
    let s0 : State := mmodeVectoredState
    FullCapStateInv Auth s0 ∧
    (pcc_access_system_regs ()).run s0 = .ok true s0 ∧
    _get_Mtvec_Mode (Mk_Mtvec mmodeVecMtvec.address) = 0b01#2 ∧
    (∃ s', (try_step 0 false).run s0 = .ok false s' ∧
      s'.regs.get? Register.PC = some 0x201C#64 ∧
      (TagRamContract → PlatformExterns → FullCapStateInv Auth s')) := by
  intro Auth s0
  have hwf_root : capWellFormed root_cap := fun _ => by decide
  have hcb_root : capBounds root_cap = some (0, 2 ^ 64) := rfl
  have hroot_auth : Auth.holds root_cap :=
    Or.inr ⟨root_cap, rfl, capLeq_refl_of_bounds hwf_root (fun _ => ⟨0, 2 ^ 64, hcb_root⟩)⟩
  have haddr_auth : ∀ (a : BitVec 64), capBounds { root_cap with address := a } = some (0, 2 ^ 64) →
      Auth.holds { root_cap with address := a } := fun a hba => by
    have hsc := rootCap_setCapAddrChecked_eval root_cap.address a rfl hba false default
    rw [show { root_cap with address := root_cap.address } = root_cap from rfl] at hsc
    have hle := (pureSail_setCapAddrChecked root_cap a false default _ default hsc).2.1.authorityLe hwf_root
    exact Auth.downward _ _ hroot_auth hle
  have hbdd : AllCapsBoundedBy Auth s0 := fun r v hget => by
    unfold s0 mmodeVectoredState at hget
    repeat (
      rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget
        first
          | trivial
          | exact hroot_auth
          | exact haddr_auth 0x1000#64 rfl
          | exact haddr_auth 0x2001#64 rfl)
    simp at hget
  have hcan : StateCanonical s0 := fun r v hget => by
    unfold s0 mmodeVectoredState at hget
    repeat (
      rw [Std.ExtDHashMap.get?_insert] at hget
      split at hget
      · rename_i h; have hr := eq_of_beq h; subst hr; cases hget
        first | trivial | exact capCanonical_root_cap)
    simp at hget
  have hram : RamCapsBounded Auth s0 := fun addr v o _ _ _ hrb => by
    change (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes 15 (addr.toNat + 1)
      have h : 8 * 15 + 8 = 8 * 16 := by omega
      pure (h ▸ bytes.append b, bool)).run s0 = _ at hrb
    sail_step hrb => b, s1, hb
    unfold PreSail.readByte at hb
    rw [esm_bind_ok (show (get : SailM State).run s0 = .ok s0 s0 from rfl),
        Std.ExtHashMap.get?_eq_getElem?] at hb
    simp [s0, mmodeVectoredState, throw, throwThe, MonadExceptOf.throw, EStateM.run] at hb
    cases hb
  have hvt : ValidTvec s0 := by
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hm : s0.regs.get? Register.mtvec_y = some mmodeVecMtvec := by
        unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
      rw [hm] at hv; cases hv
      intro _; exact ⟨rfl, Or.inr rfl, rfl, fun _ => rfl⟩
    · unfold s0 mmodeVectoredState at hv; simp [Std.ExtDHashMap.get?_insert] at hv
  have hcoup : PcPccCoupled s0 := fun pc pcc h1 h2 => by
    have hp : s0.regs.get? Register.PC = some 0x1000#64 := by
      unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
    have hq : s0.regs.get? Register.PCC = some mmodePcc := by
      unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
    rw [hp] at h1; rw [hq] at h2; cases h1; cases h2; rfl
  have huns : PccUnsealed s0 := fun pcc hp => by
    have hq : s0.regs.get? Register.PCC = some mmodePcc := by
      unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
    rw [hq] at hp; cases hp; intro _; rfl
  have hinv0 : FullCapStateInv Auth s0 := ⟨hbdd, hcan, hram, hvt, hcoup, huns⟩
  have hasr : (pcc_access_system_regs ()).run s0 = .ok true s0 := by
    unfold pcc_access_system_regs
    have hq : s0.regs.get? Register.PCC = some mmodePcc := by
      unfold s0 mmodeVectoredState; simp [Std.ExtDHashMap.get?_insert]
    rw [esm_bind_ok (readReg_eval hq)]
    exact (pureSail_canASR mmodePcc).transfer (s := default) rfl s0
  have hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c) := by
    intro c hc
    rcases hc with h0 | ⟨src, rfl, hle⟩
    · exact Or.inl h0
    · by_cases ht : c.tag = true
      · obtain ⟨_, hwf_c, _, hb, hp, hg, _⟩ := hle ht
        refine Or.inr ⟨root_cap, rfl, fun _ =>
          ⟨rfl, capWellFormed_unsealCap hwf_c, hwf_root, hb, hp, hg, fun hs => by cases hs⟩⟩
      · exact Or.inl (Bool.eq_false_iff.mpr ht)
  obtain ⟨s', hrun, hpc'⟩ := mmodeVectored_eval_try_step
  refine ⟨hinv0, hasr, rfl, s', hrun, hpc', fun htag hplat => ?_⟩
  exact (try_step_monotonicity Auth htag hplat hUnsealClosed 0 false s0 false s' hinv0 hrun).1

end CheriProofs.Tests.StepAndDecode
