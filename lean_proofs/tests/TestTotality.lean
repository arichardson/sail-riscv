/-
  Tests.TestTotality
  ==================
  Non-vacuity and concrete witness tests for `CheriProofs.Totality`:
  1. Verifies that `NoError` and `NoInternalError` genuinely reject `internal_error`
     (unlike partial-correctness `Hoare`, which accepts it vacuously).
  2. Constructs a concrete `totalityWitnessState : State` satisfying every
     precondition of `execute_MRET_total`, `execute_SRET_total`, `doCSR_ylen_total`,
     and `translateAddr_svade_total`, proving none of the theorems are vacuous.
-/

import CheriProofs.Totality

open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests.Totality

/-! ### 1. Non-Vacuity of `NoError` and `NoInternalError` -/

example : Hoare (fun _ => True) (internal_error "f" 1 "boom" : SailM Unit) (fun _ _ => False) := by
  intro s res s' _ hrun
  simp [internal_error, sail_assert, PreSail.sail_assert, throw, throwThe, MonadExceptOf.throw,
        EStateM.run, Bind.bind, EStateM.bind, EStateM.throw] at hrun

example : ¬ NoError (fun _ => True) (internal_error "f" 1 "boom" : SailM Unit) := by
  intro h
  obtain ⟨a, s', hrun⟩ := h (default : State) trivial
  simp [internal_error, sail_assert, PreSail.sail_assert, throw, throwThe, MonadExceptOf.throw,
        EStateM.run, Bind.bind, EStateM.bind, EStateM.throw] at hrun

example : ¬ NoInternalError (fun _ => True) (internal_error "f" 1 "boom" : SailM Unit) := by
  intro h
  have herr : (internal_error "f" 1 "boom" : SailM Unit).run (default : State) =
      .error (.Assertion ("f" +++ (":" +++ (Int.repr 1 +++ ": boom")))) (default : State) := by
    simp [internal_error, sail_assert, PreSail.sail_assert, throw, throwThe, MonadExceptOf.throw,
          EStateM.run, Bind.bind, EStateM.bind, EStateM.throw]
  obtain ⟨n, hn⟩ := h (default : State) _ (default : State) trivial herr
  cases hn

/-! ### 2. Concrete Witness State Satisfying All Totality Preconditions -/

private def allRegisters : List Register := [
  .hart_state, .satp, .tlb,
  .htif_payload_writes, .htif_cmd_write, .htif_exit_code, .htif_done, .htif_tohost,
  .stimecmp, .mtimecmp,
  .plat_clint_size, .plat_clint_base, .plat_rom_size, .plat_rom_base, .plat_ram_size, .plat_ram_base,
  .minstretcfg, .mcyclecfg, .fcsr,
  .f31, .f30, .f29, .f28, .f27, .f26, .f25, .f24, .f23, .f22, .f21, .f20, .f19, .f18, .f17, .f16,
  .f15, .f14, .f13, .f12, .f11, .f10, .f9, .f8, .f7, .f6, .f5, .f4, .f3, .f2, .f1, .f0,
  .float_fflags, .float_result, .mhpmcounter, .mhpmevent,
  .vcsr, .vtype, .vl, .vstart,
  .vr31, .vr30, .vr29, .vr28, .vr27, .vr26, .vr25, .vr24, .vr23, .vr22, .vr21, .vr20, .vr19, .vr18,
  .vr17, .vr16, .vr15, .vr14, .vr13, .vr12, .vr11, .vr10, .vr9, .vr8, .vr7, .vr6, .vr5, .vr4,
  .vr3, .vr2, .vr1, .vr0,
  .mscratch_y, .utidc, .stidc, .mtidc, .sscratch_y, .nextPCC,
  .pmpaddr_n, .pmpcfg_n,
  .tselect, .stval, .sepc, .sscratch, .stvec,
  .mconfigptr, .mhartid, .marchid, .mimpid, .mvendorid,
  .minstret_increment, .minstret, .mtime, .mcycle,
  .mcountinhibit, .mcounteren, .scounteren,
  .mscratch, .mtval, .mepc, .scause, .mcause, .mtvec,
  .mideleg, .medeleg, .mip, .mie,
  .nmi_pending, .nmi_cause, .nmi_taken,
  .senvcfg, .mseccfg, .menvcfg, .mstatus,
  .stvec_y, .sepc_y, .mtvec_y, .mepc_y, .ddc, .PCC,
  .misa, .cur_inst, .true_cur_privilege, .debug_mode_active,
  .x31, .x30, .x29, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x17, .x16,
  .x15, .x14, .x13, .x12, .x11, .x10, .x9, .x8, .x7, .x6, .x5, .x4, .x3, .x2, .x1,
  .nextPC, .PC,
  .rvfi_mem_data_present, .rvfi_mem_data, .rvfi_int_data_present, .rvfi_int_data,
  .rvfi_pc_data, .rvfi_inst_data, .rvfi_instruction,
  .pma_regions
]

private def defaultRegVal : (r : Register) → RegisterType r
  | .hart_state => .HART_ACTIVE ()
  | .satp => 0#64
  | .tlb => Vector.replicate 64 none
  | .htif_payload_writes => 0#4
  | .htif_cmd_write => 0#1
  | .htif_exit_code => 0#64
  | .htif_done => false
  | .htif_tohost => 0#64
  | .stimecmp => 0#64
  | .mtimecmp => 0#64
  | .plat_clint_size => 0#64
  | .plat_clint_base => 0#64
  | .plat_rom_size => 0#64
  | .plat_rom_base => 0#64
  | .plat_ram_size => 0#64
  | .plat_ram_base => 0#64
  | .minstretcfg => 0#64
  | .mcyclecfg => 0#64
  | .fcsr => 0#32
  | .f31 | .f30 | .f29 | .f28 | .f27 | .f26 | .f25 | .f24
  | .f23 | .f22 | .f21 | .f20 | .f19 | .f18 | .f17 | .f16
  | .f15 | .f14 | .f13 | .f12 | .f11 | .f10 | .f9 | .f8
  | .f7 | .f6 | .f5 | .f4 | .f3 | .f2 | .f1 | .f0 => 0#64
  | .float_fflags => 0#64
  | .float_result => 0#64
  | .mhpmcounter => Vector.replicate 32 0#64
  | .mhpmevent => Vector.replicate 32 0#64
  | .vcsr => 0#3
  | .vtype => 0#64
  | .vl => 0#64
  | .vstart => 0#64
  | .vr31 | .vr30 | .vr29 | .vr28 | .vr27 | .vr26 | .vr25 | .vr24
  | .vr23 | .vr22 | .vr21 | .vr20 | .vr19 | .vr18 | .vr17 | .vr16
  | .vr15 | .vr14 | .vr13 | .vr12 | .vr11 | .vr10 | .vr9 | .vr8
  | .vr7 | .vr6 | .vr5 | .vr4 | .vr3 | .vr2 | .vr1 | .vr0 => 0#65536
  | .mscratch_y | .utidc | .stidc | .mtidc | .sscratch_y | .nextPCC => null_cap
  | .pmpaddr_n => Vector.replicate 64 0#64
  | .pmpcfg_n => Vector.replicate 64 0#8
  | .tselect | .stval | .sepc | .sscratch | .stvec => 0#64
  | .mconfigptr | .mhartid | .marchid | .mimpid => 0#64
  | .mvendorid => 0#32
  | .minstret_increment => false
  | .minstret | .mtime | .mcycle => 0#64
  | .mcountinhibit | .mcounteren | .scounteren => 0#32
  | .mscratch | .mtval | .mepc | .scause | .mcause | .mtvec => 0#64
  | .mideleg | .medeleg | .mip | .mie => 0#64
  | .nmi_pending => false
  | .nmi_cause => 0#8
  | .nmi_taken => false
  | .senvcfg | .mseccfg | .menvcfg => 0#64
  | .mstatus => _update_Mstatus_SXL 0#64 2#2
  | .stvec_y | .sepc_y | .mtvec_y | .mepc_y | .ddc | .PCC => null_cap
  | .misa | .cur_inst => 0#64
  | .true_cur_privilege => .Machine
  | .debug_mode_active => false
  | .x31 | .x30 | .x29 | .x28 | .x27 | .x26 | .x25 | .x24
  | .x23 | .x22 | .x21 | .x20 | .x19 | .x18 | .x17 | .x16
  | .x15 | .x14 | .x13 | .x12 | .x11 | .x10 | .x9 | .x8
  | .x7 | .x6 | .x5 | .x4 | .x3 | .x2 | .x1 => null_cap
  | .nextPC | .PC => 0#64
  | .rvfi_mem_data_present => false
  | .rvfi_mem_data => 0#704
  | .rvfi_int_data_present => false
  | .rvfi_int_data => 0#320
  | .rvfi_pc_data => 0#128
  | .rvfi_inst_data => 0#192
  | .rvfi_instruction => 0#64
  | .pma_regions => []

private def baseRegs : Std.ExtDHashMap Register RegisterType :=
  allRegisters.foldl (fun m r => m.insert r (defaultRegVal r)) ∅

def totalityWitnessState : State :=
  let regs :=
    (((((((baseRegs
      |>.insert Register.debug_mode_active false)
      |>.insert Register.mstatus (_update_Mstatus_SXL 0#64 2#2))
      |>.insert Register.satp 0#64)
      |>.insert Register.mtvec_y null_cap)
      |>.insert Register.stvec_y null_cap)
      |>.insert Register.tlb (Vector.replicate 64 none))
      |>.insert Register.pmpcfg_n (Vector.replicate 64 0#8))
  { (default : State) with regs := regs }

private theorem mem_allRegisters (r : Register) : r ∈ allRegisters := by
  cases r <;> decide

private theorem foldl_insert_isSome (l : List Register)
    (m : Std.ExtDHashMap Register RegisterType) (r : Register)
    (h : r ∈ l ∨ (m.get? r).isSome = true) :
    ((l.foldl (fun m k => m.insert k (defaultRegVal k)) m).get? r).isSome = true := by
  induction l generalizing m with
  | nil => exact h.resolve_left (by simp)
  | cons k ks ih =>
    apply ih
    rcases h with hmem | hsome
    · rcases List.mem_cons.mp hmem with rfl | htail
      · right; rw [Std.ExtDHashMap.get?_insert]; simp
      · exact Or.inl htail
    · right
      rw [Std.ExtDHashMap.get?_insert]
      by_cases heq : (k == r) = true
      · simp [heq]
      · simp [heq, hsome]

private theorem insert_preserves_isSome {m : Std.ExtDHashMap Register RegisterType}
    (h : ∀ r, (m.get? r).isSome = true) (k : Register) (v : RegisterType k) :
    ∀ r, ((m.insert k v).get? r).isSome = true := fun r => by
  rw [Std.ExtDHashMap.get?_insert]
  by_cases heq : (k == r) = true
  · simp [heq]
  · simp [heq, h r]

private theorem defaultRegVal_nonNegE (r : Register) :
    RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r (defaultRegVal r) := by
  cases r <;> first | trivial | exact (show null_cap.E ≥ 0 from by decide)

private theorem foldl_insert_nonNegE (l : List Register)
    (m : Std.ExtDHashMap Register RegisterType)
    (hm : ∀ r v, m.get? r = some v → RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v) :
    ∀ r v, (l.foldl (fun m k => m.insert k (defaultRegVal k)) m).get? r = some v →
      RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v := by
  induction l generalizing m with
  | nil => exact hm
  | cons k ks ih =>
    apply ih
    intro r v hg
    rw [Std.ExtDHashMap.get?_insert] at hg
    by_cases heq : (k == r) = true
    · have hkr : k = r := eq_of_beq heq
      subst hkr
      simp only [BEq.rfl, ↓reduceDIte, Option.some.injEq] at hg
      cases hg
      exact defaultRegVal_nonNegE k
    · simp only [heq, Bool.false_eq_true, ↓reduceDIte] at hg
      exact hm r v hg

theorem totalityWitnessState_allRegsPresent : AllRegsPresent totalityWitnessState := by
  have hbase : ∀ r, (baseRegs.get? r).isSome = true := fun r =>
    foldl_insert_isSome allRegisters ∅ r (Or.inl (mem_allRegisters r))
  intro r
  unfold totalityWitnessState
  dsimp only
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  apply insert_preserves_isSome
  exact hbase

theorem totalityWitnessState_allCapsNonNegE : AllCapsNonNegE totalityWitnessState := by
  have hempty : ∀ r v, (∅ : Std.ExtDHashMap Register RegisterType).get? r = some v →
      RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v := by
    intro r v hg; rw [Std.ExtDHashMap.get?_empty] at hg; cases hg
  have hbase : ∀ r v, baseRegs.get? r = some v →
      RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v :=
    fun r v hg => by
      unfold baseRegs at hg
      exact foldl_insert_nonNegE allRegisters ∅ hempty r v hg
  have hstep : ∀ {m : Std.ExtDHashMap Register RegisterType}
      (_ : ∀ r v, m.get? r = some v → RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r v)
      (k : Register) (v : RegisterType k)
      (_ : RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) k v),
      ∀ r w, (m.insert k v).get? r = some w →
        RegCapProp (fun c => c.E ≥ 0) (fun c => c.E ≥ 0) r w :=
    fun {m} hm k v hv => AllCapsNonNegE.insert (s := { (default : State) with regs := m }) hm k v hv
  intro r w hw
  dsimp only [totalityWitnessState] at hw
  refine hstep ?_ Register.pmpcfg_n _ trivial r w hw
  refine hstep ?_ Register.tlb _ trivial
  refine hstep ?_ Register.stvec_y null_cap (show null_cap.E ≥ 0 from by decide)
  refine hstep ?_ Register.mtvec_y null_cap (show null_cap.E ≥ 0 from by decide)
  refine hstep ?_ Register.satp _ trivial
  refine hstep ?_ Register.mstatus _ trivial
  exact hstep hbase Register.debug_mode_active _ trivial

theorem totalityWitnessState_debug_false :
    totalityWitnessState.regs.get? Register.debug_mode_active = some false := by
  dsimp only [totalityWitnessState]
  simp [Std.ExtDHashMap.get?_insert]

theorem totalityWitnessState_validMstatusMpp : ValidMstatusMpp totalityWitnessState := by
  intro ms hms
  dsimp only [totalityWitnessState] at hms
  simp [Std.ExtDHashMap.get?_insert] at hms
  subst hms
  decide

theorem totalityWitnessState_validTvecMode : ValidTvecMode totalityWitnessState := by
  constructor <;> intro c hc
  · dsimp only [totalityWitnessState] at hc
    simp [Std.ExtDHashMap.get?_insert] at hc
    subst hc; decide
  · dsimp only [totalityWitnessState] at hc
    simp [Std.ExtDHashMap.get?_insert] at hc
    subst hc; decide

theorem totalityWitnessState_validSatpForVmem : ValidSatpForVmem totalityWitnessState := by
  intro ms satp_v hms hsatp
  dsimp only [totalityWitnessState] at hms hsatp
  simp [Std.ExtDHashMap.get?_insert] at hms hsatp
  subst hms; subst hsatp
  left; decide

theorem totalityWitnessState_validPmpConfig : ValidPmpConfig totalityWitnessState := by
  right
  intro cfgs hcfgs i hi
  dsimp only [totalityWitnessState] at hcfgs
  simp at hcfgs
  subst hcfgs
  have hi' : i < 64 := hi
  have hget : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by
    rw [getElem!_pos (c := Vector.replicate 64 (0#8 : BitVec 8)) i hi']
    simp
  rw [hget]
  decide

theorem totalityWitnessState_tlbValidPbmt : TlbValidPbmt totalityWitnessState := by
  intro tbl htbl i hi ent hent
  dsimp only [totalityWitnessState] at htbl
  simp [Std.ExtDHashMap.get?_insert] at htbl
  subst htbl
  have hi' : i < 64 := hi
  have hget : (Vector.replicate 64 (none : Option TLB_Entry))[i]! = none := by
    rw [getElem!_pos (c := Vector.replicate 64 (none : Option TLB_Entry)) i hi']
    simp
  rw [hget] at hent
  cases hent

end CheriProofs.Tests.Totality
