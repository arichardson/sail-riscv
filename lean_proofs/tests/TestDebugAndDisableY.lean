/-
  Tests.TestDebugAndDisableY
  ==========================
  Concrete witnesses for `CheriProofs.DebugAndDisableY`:
  1. `debug_cheri_csrs_illegal_outside_debug`: in Machine mode with
     `PCC.ASR = true` and `debug_mode_active = false`, reading or writing
     `drootcsel` (`0x7BD`), `drootc` (`0x7BE`), and `dddc` (`0x7BF`) all return
     `Illegal_Instruction ()` without mutating state.
  2. `write_misa_blocks_disable_Y_when_ddc_untagged`: attempting
     `write_CSR 0x301#12 0#64` while `misa.Y = 1#1` and `ddc` is untagged leaves
     `misa.Y = 1#1`.
  3. `cre_false_root_ddc_and_pcc_no_cheri_fault`: with `CRE = 0` (`misa.Y = 0`)
     and root `ddc`/`PCC`, `Read .Data`, `Write .Data`, and `Cache .Zero`
     succeed with `Ext_DataAddr_OK`, and fetch succeeds with `Ext_FetchAddr_OK`.
-/

import CheriProofs.DebugAndDisableY
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege PointerMode ExecutionResult

private def makeMModeState (dbg : Bool) (misaVal : BitVec 64) (ddcCap : Capability) : State :=
  let s0 : State := default
  let s1 := setReg s0 .true_cur_privilege Privilege.Machine
  let s2 := setReg s1 .debug_mode_active dbg
  let s3 := setReg s2 .misa misaVal
  let s4 := setReg s3 .menvcfg 0#64
  let s5 := setReg s4 .senvcfg 0#64
  let s6 := setReg s5 .PCC root_cap
  let s7 := setReg s6 .nextPCC root_cap
  let s8 := setReg s7 .nextPC 0#64
  let s9 := setReg s8 .ddc ddcCap
  let s10 := setReg s9 .mepc_y root_cap
  let s11 := setReg s10 .mtvec_y root_cap
  let s12 := setReg s11 .sepc_y root_cap
  let s13 := setReg s12 .stvec_y root_cap
  setReg s13 .x1 { null_cap with address := 0x80001000#64 }

private theorem makeMModeState_dbg (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .debug_mode_active = some dbg := by
  unfold makeMModeState
  repeat rw [setReg_get?_ne _ _ (by decide)]
  exact setReg_get?_eq _ _ _

private theorem makeMModeState_misa (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .misa = some m := by
  unfold makeMModeState
  repeat rw [setReg_get?_ne _ _ (by decide)]
  exact setReg_get?_eq _ _ _

private theorem makeMModeState_nextPC (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .nextPC = some 0#64 := by
  unfold makeMModeState
  repeat rw [setReg_get?_ne _ _ (by decide)]
  exact setReg_get?_eq _ _ _

private theorem makeMModeState_ddc (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .ddc = some d := by
  unfold makeMModeState
  repeat rw [setReg_get?_ne _ _ (by decide)]
  exact setReg_get?_eq _ _ _

private theorem makeMModeState_x1 (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .x1 = some { null_cap with address := 0x80001000#64 } := by
  unfold makeMModeState
  exact setReg_get?_eq _ _ _

private theorem makeMModeState_priv (dbg : Bool) (m : BitVec 64) (d : Capability) :
    (makeMModeState dbg m d).regs.get? .true_cur_privilege = some Privilege.Machine := by
  unfold makeMModeState
  repeat rw [setReg_get?_ne _ _ (by decide)]
  exact setReg_get?_eq _ _ _

/-- Witness 1: `drootcsel` (`0x7BD`), `drootc` (`0x7BE`), and `dddc` (`0x7BF`)
    all return `Illegal_Instruction ()` outside debug mode, even in M-mode with
    `PCC.ASR = true`. -/
theorem debug_cheri_csrs_illegal_outside_debug :
    let s := makeMModeState false (_update_Misa_Y 0#64 1#1) root_cap
    (execute_CSRReg csrDROOTCSEL zreg zreg .CSRRS).run s = .ok (.Illegal_Instruction ()) s ∧
    (execute_CSRReg csrDROOTC zreg zreg .CSRRS).run s = .ok (.Illegal_Instruction ()) s ∧
    (execute_CSRReg csrDDDC zreg zreg .CSRRS).run s = .ok (.Illegal_Instruction ()) s := by
  intro s
  have hndbg : s.regs.get? .debug_mode_active = some false := makeMModeState_dbg ..
  have hpriv : (cur_privilege ()).run s = .ok Privilege.Machine s := by
    unfold cur_privilege
    rw [esm_bind_ok (readReg_eval hndbg)]
    exact readReg_eval (makeMModeState_priv ..)
  have hmenv : s.regs.get? .menvcfg = some 0#64 := by
    unfold s makeMModeState; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hsenv : s.regs.get? .senvcfg = some 0#64 := by
    unfold s makeMModeState; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hcre : (cheri_registers_enabled ()).run s = .ok true s := by
    unfold cheri_registers_enabled
    rw [esm_bind_ok (readReg_eval hndbg)]
    have hcy : (currentlyEnabled extension.Ext_Y).run s = .ok true s := by
      unfold currentlyEnabled
      rw [andM_run_true (by rw [hartSupports]; rfl : (pure (hartSupports extension.Ext_Y) : SailM Bool).run s = .ok true s)]
      rw [esm_bind_ok (readReg_eval (makeMModeState_misa ..))]
      show (pure (_get_Misa_Y (_update_Misa_Y 0#64 1#1) == 1#1) : SailM Bool).run s = .ok true s
      rw [show (_get_Misa_Y (_update_Misa_Y 0#64 1#1) == 1#1) = true by decide]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [andM_run_true hcy, esm_bind_ok hpriv, esm_bind_ok (readReg_eval hmenv), esm_bind_ok (readReg_eval hsenv)]; rfl
  have hcheck : ∀ csr, isDebugCheriCsr csr →
      (execute_CSRReg csr zreg zreg .CSRRS).run s = .ok (.Illegal_Instruction ()) s := by
    intro csr hcsr
    unfold execute_CSRReg doCSR
    rw [esm_bind_ok hpriv]
    have hdef : is_CSR_defined csr =
        ((cheri_registers_enabled ()) <&&> readReg Register.debug_mode_active) := by
      rcases hcsr with rfl | rfl | rfl
      · exact is_CSR_defined_cheri_spec.2.2.2.2.1
      · exact is_CSR_defined_cheri_spec.2.2.2.2.2.1
      · exact is_CSR_defined_cheri_spec.2.2.2.2.2.2
    have hchk : (check_CSR csr Privilege.Machine false).run s = .ok false s := by
      unfold check_CSR
      rw [hdef]
      exact andM_run_false (by rw [andM_run_true hcre, readReg_eval hndbg])
    have hiw : (csrop.CSRRS == csrop.CSRRW || zreg != zreg) = false := by decide
    rw [hiw, esm_bind_ok hchk]; rfl
  exact ⟨hcheck _ (Or.inl rfl), hcheck _ (Or.inr (Or.inl rfl)), hcheck _ (Or.inr (Or.inr rfl))⟩

/-- Witness 2: writing `0#64` to `misa` (`0x301`) while `misa.Y = 1#1` and
    `ddc = null_cap` (untagged) is blocked and keeps `misa.Y = 1#1`. -/
theorem write_misa_blocks_disable_Y_when_ddc_untagged :
    let m := _update_Misa_Y 0#64 1#1
    let s := makeMModeState false m null_cap
    ∃ s', (write_CSR 0x301#12 0#64).run s = .ok (.Ok m) s' ∧
      s'.regs.get? .misa = some m ∧ _get_Misa_Y m = 1#1 := by
  intro m s
  have hm : s.regs.get? .misa = some m := makeMModeState_misa ..
  have hmY : _get_Misa_Y m = 1#1 := by
    show _get_Misa_Y (_update_Misa_Y 0#64 1#1) = 1#1; decide
  have hnpc : s.regs.get? .nextPC = some 0#64 := makeMModeState_nextPC ..
  have hddc : s.regs.get? .ddc = some null_cap := makeMModeState_ddc ..
  have hno : (ext_allow_disable_Y ()).run s = .ok false s := by
    unfold ext_allow_disable_Y
    have hpcc : s.regs.get? .PCC = some root_cap := by
      unfold s makeMModeState
      repeat rw [setReg_get?_ne _ _ (by decide)]
      exact setReg_get?_eq _ _ _
    have hinf : (capBoundsInfinite root_cap).run s = .ok true s :=
      capBoundsInfinite_root_cap_with_addr 0#64 s
    have hroot : (is_root root_cap).run s = .ok true s := by
      unfold is_root
      rw [andM_run_true (rfl : (pure root_cap.tag : SailM Bool).run s = .ok true s),
          andM_run_true (rfl : (pure (Functions.not root_cap.sealed) : SailM Bool).run s = .ok true s),
          esm_bind_ok hinf]
      rfl
    have hnull : (is_root null_cap).run s = .ok false s := by
      unfold is_root
      exact andM_run_false rfl
    rw [esm_bind_ok (readReg_eval hpcc), andM_run_true hroot,
        esm_bind_ok (readReg_eval hddc), andM_run_false hnull]
  have hw := write_CSR_misa_blocks_disable_Y m 0#64 0#64 s hm hmY (by decide) hnpc hno
  exact ⟨_, hw, setReg_get?_eq s .misa m, hmY⟩

/-- Witness 3: with `CRE = 0` (`misa.Y = 0`) and root `ddc`/`PCC`, data loads,
    stores, `CBO.ZERO`, and instruction fetch succeed with zero spurious CHERI faults. -/
theorem cre_false_root_ddc_and_pcc_no_cheri_fault :
    let s := makeMModeState false 0#64 root_cap
    (ext_data_get_addr (.Regidx 1#5) 0#64 (.Read .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr 0x80001000#64)) s ∧
    (ext_data_get_addr (.Regidx 1#5) 0#64 (.Write .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr 0x80001000#64)) s ∧
    (ext_data_get_addr (.Regidx 1#5) 0#64 (.Cache .Zero) 64).run s =
      .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr 0x80001000#64)) s ∧
    (cheri_fetch_addr_check 0x80000000#64 0x80000000#64 root_cap 2).run s =
      .ok (.Ext_FetchAddr_OK (virtaddr.Virtaddr 0x80000000#64)) s := by
  intro s
  have hm : s.regs.get? .misa = some 0#64 := makeMModeState_misa ..
  have hcre : (cheri_registers_enabled ()).run s = .ok false s := by
    unfold cheri_registers_enabled
    rw [esm_bind_ok (readReg_eval (makeMModeState_dbg ..))]
    apply andM_run_false
    unfold currentlyEnabled
    rw [andM_run_true (by rw [hartSupports]; rfl : (pure (hartSupports extension.Ext_Y) : SailM Bool).run s = .ok true s)]
    rw [esm_bind_ok (readReg_eval hm)]; rfl
  have hmode : (effective_cheri_mode ()).run s = .ok .IntPtrMode s :=
    effective_cheri_mode_of_cre_false hcre
  have hddc : s.regs.get? .ddc = some root_cap := makeMModeState_ddc ..
  have hdbg : ∃ d, s.regs.get? .debug_mode_active = some d := ⟨false, makeMModeState_dbg ..⟩
  have hxv : (rX_bits (.Regidx 1#5)).run s = .ok 0x80001000#64 s := by
    unfold rX_bits rX rX_full
    change (readReg Register.x1 >>= fun v => pure (regval_from_reg v)).run s = .ok 0x80001000#64 s
    rw [esm_bind_ok (readReg_eval (makeMModeState_x1 ..))]; rfl
  exact ⟨ext_data_get_addr_cre_false_root_ddc_ok _ 0#64 (.Read .Data) 8 _ s trivial hmode hddc hxv (by omega),
         ext_data_get_addr_cre_false_root_ddc_ok _ 0#64 (.Write .Data) 8 _ s trivial hmode hddc hxv (by omega),
         ext_data_get_addr_cre_false_root_ddc_ok _ 0#64 (.Cache .Zero) 64 _ s trivial hmode hddc hxv (by omega),
         cheri_fetch_addr_check_root_pcc_ok _ _ 2 s hdbg⟩

end CheriProofs.Tests
