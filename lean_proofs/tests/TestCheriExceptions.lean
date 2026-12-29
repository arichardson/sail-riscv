/-
  Tests.TestCheriExceptions
  =========================
  Concrete witnesses for `CheriProofs.CheriExceptions`:
  1. `cap_mem_unaligned_unauthorized_prefers_cheri_exception`: an unaligned AND
     unauthorized capability load (`addr = 0x80001003#64`, `null_cap`) strictly
     returns `CHERI_Exception (CapCheckType_Ld (), vaddr)` rather than
     `Memory_Exception`.
  2. `cbo_error_strips_offset`: failing `ext_data_get_addr` on `.Cache .Zero`
     with `offset = 0x20#64` returns `cause = CapCheckType_St ()` and
     `addr = Virtaddr base` (offset stripped).
  3. `handle_cheri_exception_writes_exact_csrs`: triggering
     `handle_cheri_exception (CapCheckType_Ld ()) (Virtaddr 0x80001234#64)` in
     Machine mode writes `mcause` with interrupt bit `0` and code
     `33`, writes `mtval = 0x80001234#64`, and leaves `x1` and `ddc` untouched.
-/

import CheriProofs.CheriExceptions
import TestCommon

namespace CheriProofs.Tests

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open Privilege CapAccessType CapCheckType ExceptionType ExecutionResult

/-- Witness 1: Unaligned AND unauthorized capability load strictly raises
    `CHERI_Exception (CapCheckType_Ld (), vaddr)` — not `Memory_Exception`. -/
theorem cap_mem_unaligned_unauthorized_prefers_cheri_exception :
    let vaddr := virtaddr.Virtaddr 0x80001003#64
    let s : State := default
    is_aligned_vaddr vaddr Functions.cap_size = false ∧
    (cap_mem_standard_errors null_cap vaddr .Cap_Read).run s =
      .ok (some (.CHERI_Exception (.CapCheckType_Ld (), vaddr))) s := by
  intro vaddr s
  have hna : is_aligned_vaddr vaddr Functions.cap_size = false := by decide
  have hauth : (cap_mem_access_authorised null_cap vaddr .Cap_Read).run s = .ok false s := by
    unfold cap_mem_access_authorised
    rw [esm_bind_ok (by rw [show (Functions.xlen ≥b 32) = true by decide]; rfl : (sail_assert (Functions.xlen ≥b 32) _).run s = .ok () s)]
    rw [esm_bind_ok (by rw [show (Functions.cap_size ≤b Functions.cap_max_len) = true by unfold Functions.cap_max_len; decide]; rfl : (sail_assert (Functions.cap_size ≤b Functions.cap_max_len) _).run s = .ok () s)]
    exact andM_run_false rfl
  have hp := cap_mem_standard_errors_priority null_cap vaddr .Cap_Read false s hauth
  exact ⟨hna, by simpa [expectedCapMemCause] using hp⟩

/-- Witness 2: Failing `ext_data_get_addr` on `.Cache .Zero` with non-zero offset
    returns `CapCheckType_St ()` and strips `offset` from the faulting address. -/
theorem cbo_error_strips_offset :
    let s0 : State := default
    let s1 := setReg s0 .true_cur_privilege Privilege.Machine
    let s2 := setReg s1 .debug_mode_active false
    let s3 := setReg s2 .misa (_update_Misa_Y 0#64 1#1)
    let s4 := setReg s3 .menvcfg 0#64
    let s5 := setReg s4 .senvcfg 0#64
    let pccCap : Capability := { root_cap with ap_p := 0b001111110#9 }
    let s6 := setReg s5 .PCC pccCap
    let s := setReg s6 .x1 { null_cap with address := 0x80001000#64 }
    (ext_data_get_addr (.Regidx 1#5) 0x20#64 (.Cache .Zero) 64).run s =
      .ok (.Ext_DataAddr_Error { cause := .CapCheckType_St (), addr := .Virtaddr 0x80001000#64 }) s := by
  intro s0 s1 s2 s3 s4 s5 pccCap s6 s
  have hdbg : s.regs.get? .debug_mode_active = some false := by
    unfold s s6 s5 s4 s3 s2 s1 s0; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hmisa : s.regs.get? .misa = some (_update_Misa_Y 0#64 1#1) := by
    unfold s s6 s5 s4 s3 s2 s1 s0; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hmenv : s.regs.get? .menvcfg = some 0#64 := by
    unfold s s6 s5 s4 s3 s2 s1 s0; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hsenv : s.regs.get? .senvcfg = some 0#64 := by
    unfold s s6 s5 s4 s3 s2 s1 s0; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hpcc : s.regs.get? .PCC = some pccCap := by
    unfold s s6; rw [setReg_get?_ne _ _ (by decide)]; exact setReg_get?_eq _ _ _
  have hpriv : (cur_privilege ()).run s = .ok Privilege.Machine s := by
    unfold cur_privilege
    rw [esm_bind_ok (readReg_eval hdbg)]
    exact readReg_eval (by
      unfold s s6 s5 s4 s3 s2 s1 s0; repeat rw [setReg_get?_ne _ _ (by decide)]
      exact setReg_get?_eq _ _ _)
  have hcy : (currentlyEnabled extension.Ext_Y).run s = .ok true s := by
    unfold currentlyEnabled
    rw [andM_run_true (by rw [hartSupports]; rfl : (pure (hartSupports extension.Ext_Y) : SailM Bool).run s = .ok true s)]
    rw [esm_bind_ok (readReg_eval hmisa)]
    show (pure (_get_Misa_Y (_update_Misa_Y 0#64 1#1) == 1#1) : SailM Bool).run s = .ok true s
    rw [show (_get_Misa_Y (_update_Misa_Y 0#64 1#1) == 1#1) = true by decide]; rfl
  have hcre : (cheri_registers_enabled ()).run s = .ok true s := by
    unfold cheri_registers_enabled
    rw [esm_bind_ok (readReg_eval hdbg)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [andM_run_true hcy, esm_bind_ok hpriv, esm_bind_ok (readReg_eval hmenv), esm_bind_ok (readReg_eval hsenv)]; rfl
  have hmode : (effective_cheri_mode ()).run s = .ok .CapPtrMode s := by
    unfold effective_cheri_mode
    rw [esm_bind_ok hcre]
    simp only [↓reduceIte]
    rw [esm_bind_ok (readReg_eval hpcc)]
    unfold getCapMode getCapPermsAndMode
    have hnm : capIsMalformed pccCap = false := by
      unfold capIsMalformed pccCap root_cap permsMalformed capReservedValid boundsMalformed
      cases sys_cheri_zylg <;> cases sys_cheri_minimal_integrity_checks <;>
        simp [Functions.not] <;> decide
    rw [hnm]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    have hap : (ap_p_decode pccCap.ap_p).run s =
        .ok ({ R := true, W := true, C := true, LM := true, LG := false,
               SL := false, X := true, ASR := true }, .CapPtrMode) s := by
      unfold ap_p_decode pccCap ap_p_encdec_64_forwards
      cases sys_cheri_zylg <;>
        simp [bool_bits_backwards_matches, bool_bits_backwards,
              pointer_mode_encdec_backwards_matches, pointer_mode_encdec_backwards,
              Functions.not] <;> rfl
    rw [esm_bind_ok hap]; rfl
  have hy1 : (rY_bits (.Regidx 1#5)).run s = .ok { null_cap with address := 0x80001000#64 } s := by
    unfold rY_bits rY rX_full
    exact readReg_eval (setReg_get?_eq _ _ _)
  have hga : (get_cheri_mode_cap_addr (.Regidx 1#5) 0x20#64).run s =
      .ok ({ null_cap with address := 0x80001000#64 }, .Virtaddr (0x80001000#64 + 0x20#64)) s := by
    unfold get_cheri_mode_cap_addr
    rw [esm_bind_ok hmode, esm_bind_ok hy1, esm_bind_ok hy1]; rfl
  have h4096 : (4096 ≤b Functions.cap_max_len) = true := by unfold Functions.cap_max_len; decide
  have hw : (canW { null_cap with address := 0x80001000#64 }).run s = .ok false s := by
    unfold canW getArchPermsLegalized getArchPerms getCapPermsAndMode
    simp [null_cap, capIsMalformed, permsMalformed, capReservedValid, ap_p_decode]; rfl
  unfold ext_data_get_addr
  rw [esm_bind_ok (by rw [h4096]; rfl : (sail_assert (4096 ≤b Functions.cap_max_len) _).run s = .ok () s)]
  dsimp only
  rw [esm_bind_ok hga]
  dsimp only
  simp only [bind_assoc, pure_bind]
  rw [esm_bind_ok hw]
  dsimp only [bits_of_virtaddr]
  have htm : capTaggedAndNotMalformed { null_cap with address := 0x80001000#64 } = false := rfl
  rw [esm_bind_ok (andM_run_false (by rw [htm]; rfl))]
  have hsub : 0x80001000#64 + 0x20#64 - 0x20#64 = 0x80001000#64 := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hsub]; rfl

/-- Witness 3: `handle_cheri_exception` on `CapCheckType_Ld ()` delegated to
    Machine mode writes `mcause` with interrupt bit `0` and code `33`, writes
    `mtval = 0x80001234#64`, and leaves `x1` and `ddc` untouched. -/
theorem handle_cheri_exception_writes_exact_csrs :
    let ddcCap : Capability := { null_cap with address := 0xdeadbeef#64 }
    let x1Cap : Capability := { null_cap with address := 0xcafebabe#64 }
    let s0 : State := default
    let s1 := setReg s0 .true_cur_privilege Privilege.Machine
    let s2 := setReg s1 .debug_mode_active false
    let s3 := setReg s2 .PC 0x80000100#64
    let s4 := setReg s3 .PCC root_cap
    let s5 := setReg s4 .mtvec_y { root_cap with address := 0x80000000#64 }
    let s6 := setReg s5 .mcause 0#64
    let s7 := setReg s6 .mstatus 0#64
    let s8 := setReg s7 .mepc_y root_cap
    let s9 := setReg s8 .mtval 0#64
    let s10 := setReg s9 .nextPC 0#64
    let s11 := setReg s10 .nextPCC root_cap
    let s12 := setReg s11 .ddc ddcCap
    let s13 := setReg s12 .medeleg 0#64
    let s14 := setReg s13 .misa 0#64
    let s := setReg s14 .x1 x1Cap
    ∀ s', (handle_cheri_exception (.CapCheckType_Ld ()) (.Virtaddr 0x80001234#64)).run s = .ok () s' →
      (∃ c, s'.regs.get? .mcause = some c ∧
        Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
        Sail.BitVec.extractLsb c 62 0 = zero_extend (m := 63) (to_bits (l := 8) 33)) ∧
      s'.regs.get? .mtval = some 0x80001234#64 ∧
      s'.regs.get? .x1 = some x1Cap ∧
      s'.regs.get? .ddc = some ddcCap := by
  intro ddcCap x1Cap s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s s' hrun
  have hdbg : s.regs.get? .debug_mode_active = some false := by
    unfold s s14 s13 s12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0
    repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hpriv : (cur_privilege ()).run s = .ok .Machine s := by
    unfold cur_privilege
    rw [esm_bind_ok (readReg_eval hdbg)]
    exact readReg_eval (by
      unfold s s14 s13 s12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0
      repeat rw [setReg_get?_ne _ _ (by decide)]
      exact setReg_get?_eq _ _ _)
  have hpc : s.regs.get? .PC = some 0x80000100#64 := by
    unfold s s14 s13 s12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0
    repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hmedeleg : s.regs.get? .medeleg = some 0#64 := by
    unfold s s14 s13
    repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hmisa : s.regs.get? .misa = some 0#64 := by
    unfold s s14
    rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  have hdel : (exception_delegatee (.E_Extension (.EXC_CHERI (.CapCheckType_Ld ()))) .Machine).run s =
      .ok .Machine s := by
    unfold exception_delegatee
    dsimp only
    rw [esm_bind_ok (readReg_eval hmedeleg)]
    simp only [pure_bind]
    have hbit : bit_to_bool (BitVec.access (0#64) (num_of_ExceptionType (E_Extension (ext_exc_type.EXC_CHERI (CapCheckType_Ld ())))).toNat) = false := by
      decide
    rw [hbit]
    have hS : ∃ b, (currentlyEnabled extension.Ext_S).run s = .ok b s := by
      unfold currentlyEnabled
      cases hartSupports extension.Ext_S with
      | false => exact ⟨false, andM_run_false rfl⟩
      | true =>
        refine ⟨(_get_Misa_S 0#64 == 1#1), ?_⟩
        rw [andM_run_true (rfl : (pure true : SailM Bool).run s = .ok true s)]
        rw [esm_bind_ok (readReg_eval hmisa)]
        rfl
    obtain ⟨bS, hbS⟩ := hS
    rw [esm_bind_ok hbS]
    cases bS <;> (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; split <;> rfl)
  have ⟨hm, _, hgpr⟩ := handle_cheri_exception_exact (.CapCheckType_Ld ()) 0x80001234#64 0x80000100#64
    .Machine .Machine s s' hpriv hpc hdel hrun
  have ⟨hc, htv⟩ := hm rfl
  have hv_addr : validAddr 0x80001234#64 = true := by
    unfold validAddr
    cases sys_invalid_addr_conversion <;> cases hartSupports extension.Ext_Sv57 <;>
      cases hartSupports extension.Ext_Sv48 <;> cases hartSupports extension.Ext_Sv39 <;>
      simp [Functions.not] <;> decide
  have hconv : convertInvalidAddrBits 0x80001234#64 = 0x80001234#64 :=
    validAddr_convertInvalidAddrBits_eq 0x80001234#64 hv_addr
  rw [hconv] at htv
  have hx1 : s.regs.get? .x1 = some x1Cap := setReg_get?_eq _ _ _
  have hddc : s.regs.get? .ddc = some ddcCap := by
    unfold s s14 s13 s12; repeat rw [setReg_get?_ne _ _ (by decide)]
    exact setReg_get?_eq _ _ _
  exact ⟨hc, htv, (hgpr .x1 trivial).trans hx1, (hgpr .ddc trivial).trans hddc⟩

end CheriProofs.Tests
