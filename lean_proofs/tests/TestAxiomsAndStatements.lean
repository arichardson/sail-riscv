/-
  Tests.TestAxiomsAndStatements
  =============================
  CI trust-boundary audit and statement-pinning suite for `CheriProofs`:
  1. Runs `Lean.collectAxioms` on every headline theorem in `CheriProofs` and
     rejects any dependency outside:
       - Lean's standard three kernel axioms (`propext`, `Classical.choice`, `Quot.sound`)
       - Lean's compiled `bv_decide` LRAT checker (`_native.bv_decide.ax_*`)
       - Non-`Prop` Sail external data stubs under `LeanRV64D.Functions.*`
         (explicitly rejecting `sys_pmp_count_ok`, `sys_pmp_grain_ok`, and any
         `Prop`-valued external declaration).
  2. Pins the exact architectural statements of the headline theorems via
     `example : <exact type> := <theorem>` so unintended weakenings fail to build.
-/

import CheriProofs
import Lean

open Lean Elab Command Meta
open Sail
open Sail.ConcurrencyInterfaceV1
open LeanRV64D
open LeanRV64D.Functions
open CheriProofs

namespace CheriProofs.Tests.AxiomsAndStatements

private def headlineTheorems : List Name := [
  ``execute_all_well_formed,
  ``cheri_no_tagged_malformed_or_reserved_without_mem_fault,
  ``execute_all_monotonicity,
  ``execute_all_unpriv_monotonicity,
  ``execute_all_user_step_monotonicity,
  ``try_step_monotonicity,
  ``try_step_trace_monotonicity,
  ``tvec_vector_bounds_convex,
  ``prepare_trap_vector_bounded_of_validTvec,
  ``execute_trap_pc_eq_PC,
  ``pureSail_convertInvalidAddrCap,
  ``execute_not_xret_trap,
  ``cheri_jalr_sentry_discipline,
  ``try_step_full_wf,
  ``try_step_trace_full_wf,
  ``run_hart_active_unpriv_monotonicity,
  ``execute_all_preserves_ramGlobalOn,
  ``execute_all_non_priv_non_cap_non_sfence_regionCtrlRel,
  ``flush_TLB_preserves_ctrl_mem_tlbSubset,
  ``translateAddr_sound_of_vmemInv,
  ``try_step_user_sandbox_trichotomy,
  ``try_step_user_no_asr_preserves_utidc,
  ``try_step_user_trace_until_exit,
  ``user_sandbox_bare_trace_until_exit,
  ``user_sandbox_isolation_trace,
  ``try_step_user_preserves_ramGlobalOn,
  ``user_sandbox_local_non_leakage,
  ``user_sandbox_no_SL_ram_global,
  ``try_step_supervisor_sandbox_trichotomy,
  ``try_step_supervisor_trace_until_exit,
  ``supervisor_sandbox_bare_trace_until_exit,
  ``supervisor_sandbox_isolation_trace,
  ``try_step_supervisor_preserves_ramGlobalOn,
  ``supervisor_sandbox_local_non_leakage,
  ``supervisor_sandbox_no_SL_ram_global,
  ``cheri_mem_access_authorised,
  ``fetch_rvc_or_base_requires_pcc_bounds,
  ``execute_YBLD_tag_iff,
  ``setCapBounds_monotonic_canonical,
  ``check_CSR_cheri_iff,
  ``doCSR_cheri_disabled_illegal,
  ``write_medeleg_delegates_cheri_exception,
  ``read_ylen_csr_mepc_spec,
  ``execute_MRET_total,
  ``execute_SRET_total,
  ``doCSR_denied_total,
  ``doCSR_ylen_total,
  ``translateAddr_svade_total,
  ``write_pte_svadu_locality,
  ``translateAddr_svadu_pt_integrity,
  ``execute_strict_sealed_immutability,
  ``execute_zylg_sealed_immutability,
  ``execute_no_zylg_strict_sealed_immutability,
  ``execute_all_sealed_unseal_discipline,
  ``execute_no_zylg_all_sealed_unseal_discipline,
  ``trap_handler_strict_sealed_immutability,
  ``try_step_sealed_discipline,
  ``try_step_no_zylg_sealed_discipline,
  ``sealed_cap_no_unseal_or_modify_without_superset,
  ``sealed_cap_completely_immutable_without_superset,
  ``ext_data_get_addr_int_ptr_mode,
  ``intPtrSandboxAuth_hasNoASR,
  ``intPtrSandboxAuth_boundedToVAddr,
  ``intPtrSandboxAuth_writeBoundedToVAddr,
  ``intPtrSandboxAuth_writeBoundedToVAddr_rw,
  ``intPtrSandboxAuth_boundedToVAddr_xo,
  ``ext_decode_int_ptr_mode_no_sentry,
  ``ext_decode_compressed_int_ptr_mode_no_sentry,
  ``ext_decode_cre_false_no_cheri,
  ``ext_decode_compressed_cre_false_no_cheri,
  ``execute_YMODESW_exact,
  ``try_step_user_int_ptr_no_direct_sentry,
  ``try_step_supervisor_int_ptr_no_direct_sentry,
  ``int_ptr_user_sandbox_trace,
  ``int_ptr_user_wx_sandbox_trace,
  ``int_ptr_supervisor_sandbox_trace,
  ``try_step_user_int_ptr_locked_dichotomy,
  ``try_step_supervisor_int_ptr_locked_dichotomy,
  ``int_ptr_locked_user_sandbox_trace,
  ``int_ptr_locked_supervisor_sandbox_trace,
  ``int_ptr_locked_user_trace_until_exit,
  ``int_ptr_locked_supervisor_trace_until_exit,
  ``ext_reset_cheri_establishes_wf,
  ``ext_reset_cheri_allow_disable_Y,
  ``reset_establishes_wf,
  ``cold_boot_establishes_invariants,
  ``try_step_trace_full_wf_from_cold_boot,
  ``try_step_trace_monotonicity_from_cold_boot,
  ``is_CSR_defined_debug_cheri_false,
  ``doCSR_debug_cheri_illegal,
  ``ext_allow_disable_Y_false_of_non_root,
  ``write_CSR_misa_blocks_disable_Y,
  ``doCSR_misa_preserves_Y_when_non_root,
  ``ext_data_get_addr_cre_false_root_ddc_ok,
  ``cheri_fetch_addr_check_root_pcc_ok,
  ``cre_false_baseline_rv64_compatible,
  ``encdec_ybndsw_imm_forwards_exact,
  ``execute_YBNDSWI_spec,
  ``execute_YBNDSW_exact_bounds,
  ``execute_YBNDSWI_exact_bounds,
  ``execute_YBNDSRW_enclosing_bounds,
  ``execute_YADDRW_spec,
  ``execute_YADDI_spec,
  ``execute_YADD_spec,
  ``execute_ZBA_Y_RTYPE_spec,
  ``execute_ZBA_Y_RTYPEUW_spec,
  ``execute_AUIPC_capmode_spec,
  ``capIsSubset_true_iff,
  ``execute_YSS_true_implies_capLeq,
  ``cap_mem_standard_errors_priority,
  ``ext_data_get_addr_error_exact,
  ``handle_cheri_exception_exact,
  ``ext_handle_fetch_check_error_exact,
  ``update_pte_preserves_cap_load_behaviour,
  ``translateAddr_ok_ptw_spec,
  ``translateAddr_ok_YRGE0_cor,
  ``translateAddr_ok_YRGE1_cor,
  ``execute_LoadResCap_CapLoadClear_no_tag,
  ``execute_AMOSwapCap_CapLoadClear_no_tag,
  ``execute_LoadCapImm_CapLoadTrap_rejects_tagged,
  ``execute_LoadResCap_CapLoadTrap_rejects_tagged,
  ``ext_pma_check_spec,
  ``pmpCheck_first_match_sound,
  ``pmpCheck_no_match_denies_non_machine,
  ``pmaCheck_rejects_untaggable_or_unmapped,
  ``phys_access_check_propagates_fault,
  ``mem_read_cap_err_of_phys_access_fault,
  ``mem_write_cap_err_of_phys_access_fault,
  ``execute_YBASER_spec,
  ``execute_YTOPR_spec,
  ``execute_YLENR_spec,
  ``execute_YTAGR_spec,
  ``execute_YTYPER_spec,
  ``execute_YPERMR_spec,
  ``execute_YMODER_spec,
  ``execute_YHIR_spec,
  ``execute_YEQ_spec,
  ``execute_YMV_spec,
  ``execute_C_YMV_spec,
  ``execute_YSEALE_spec,
  ``execute_YHIW_untagged_spec,
  ``execute_YMODESW_spec,
  ``cheri_reg_insts_total,
  ``fetch_nonInterf,
  ``execute_all_nonInterf,
  ``try_step_sandbox_confidentiality,
  ``user_sandbox_confidentiality_until_exit,
  ``supervisor_sandbox_confidentiality_until_exit,
  ``user_sandbox_confidentiality_with_handlers,
  ``user_sandbox_bare_confidentiality,
  ``two_comp_step_isolation,
  ``two_comp_step_confidentiality,
  ``two_comp_phase_isolation_and_confidentiality,
  ``two_comp_call_return_roundtrip,
  ``two_comp_bare_call_return_roundtrip,
  ``two_comp_mutual_integrity_trace,
  ``two_comp_multi_round_confidentiality,
  ``regClearingSwitch_satisfies_contract,
  ``detRegClearingSwitch_lowEq
]

private def forbiddenSailExterns : List Name := [
  `sys_pmp_count_ok,
  `sys_pmp_grain_ok,
  `LeanRV64D.Functions.sys_pmp_count_ok,
  `LeanRV64D.Functions.sys_pmp_grain_ok
]

private def isBvDecideAxiom (env : Environment) (n : Name) : Bool :=
  match n, env.find? n with
  | .str (.str (.str _ "_native") "bv_decide") s, some (.axiomInfo ai) =>
    s.startsWith "ax_" && (s.drop 3).all (fun c => c.isDigit || c == '_') &&
    match ai.type.eq? with
    | some (ty, lhs, rhs) =>
      ty.isConstOf ``Bool &&
      lhs.isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
      rhs.isConstOf ``Bool.true
    | none => false
  | _, _ => false

private def isAllowedDependency (env : Environment) (n : Name) : MetaM (Except String Unit) := do
  if n == ``propext || n == ``Classical.choice || n == ``Quot.sound then
    return .ok ()
  if isBvDecideAxiom env n then
    return .ok ()
  if forbiddenSailExterns.contains n then
    return .error s!"forbidden Prop-valued Sail extern `{n}`"
  match env.getModuleIdxFor? n, env.find? n with
  | some idx, some ci =>
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.toString.startsWith "LeanRV64D" then
      let prop? ← Meta.isProp ci.type
      if prop? then
        return .error s!"disallowed Prop-valued Sail extern `{n}` (from {modName}) : {ci.type}"
      return .ok ()
    return .error s!"unexpected dependency `{n}` (from module `{modName}`) outside the allowlist"
  | _, _ =>
    return .error s!"unexpected dependency `{n}` outside the allowlist"

run_cmd do
  let env ← getEnv
  let mut checkedDeps : Std.HashSet Name := {}
  let mut auditedCount : Nat := 0
  let isCheriMod (modName : Name) : Bool :=
    modName == `CheriProofs || modName.toString.startsWith "CheriProofs."
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if !isCheriMod modName then continue
    match ci with
    | .axiomInfo _ =>
      if !isBvDecideAxiom env n then
        throwError "Unexpected trust-boundary declaration `{n}` in module `{modName}`"
    | .thmInfo _ =>
      auditedCount := auditedCount + 1
      let deps ← liftCoreM (Lean.collectAxioms n)
      let mut bad : Array String := #[]
      for dep in deps do
        if checkedDeps.contains dep then continue
        let res ← liftTermElabM <| MetaM.run' <| isAllowedDependency env dep
        match res with
        | .ok () => checkedDeps := checkedDeps.insert dep
        | .error msg => bad := bad.push msg
      if !bad.isEmpty then
        throwError "Trust-boundary check failed for `{n}` (in `{modName}`):\n  {String.intercalate "\n  " bad.toList}"
    | _ => pure ()
  if auditedCount < 2500 then
    throwError "Expected at least 2500 CheriProofs theorems audited, got {auditedCount}"
  for thm in headlineTheorems do
    let deps ← liftCoreM (Lean.collectAxioms thm)
    for dep in deps do
      if checkedDeps.contains dep then continue
      let res ← liftTermElabM <| MetaM.run' <| isAllowedDependency env dep
      match res with
      | .ok () => checkedDeps := checkedDeps.insert dep
      | .error msg =>
        throwError "Trust-boundary check failed for headline `{thm}`: {msg}"

/-! ### Headline Statement Pinning -/

section StatementPinning
set_option linter.unusedVariables false

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns) (instr : instruction),
      PreservesInv FullWellFormed (execute instr) :=
  execute_all_well_formed

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (trace : List CheriSystemOp) (s0 s' : State),
      FullWellFormed s0 →
      (execSystemTrace trace).run s0 = .ok () s' →
      RegPredInv (RegCapProp CapFieldsValid CapFieldsValid) s' ∧
      (∀ (addr : BitVec 64) (v : BitVec 128) (o : Option Bool),
        Sail.BitVec.extractLsb addr 3 0 = 0#4 →
        (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' →
        (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' →
        let c := bitsToCap true v
        c.reserved_0 = 0#15 ∧ c.reserved_1 = 0#7 ∧
        permsMalformed c = false ∧ boundsMalformed c = false ∧
        (sys_cheri_zylg = false → c.g = 0#1)) :=
  cheri_no_tagged_malformed_or_reserved_without_mem_fault

example :
    ∀ (Auth : AuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      (instr : instruction),
      PreservesInv (FullCapStateInv Auth) (execute instr) :=
  execute_all_monotonicity

example :
    ∀ (Auth : AuthoritySet) (s0 : State)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hno_asr : AuthHasNoASR Auth)
      (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      ReadableTidcBounded Auth s →
      FullUnprivInv Auth s0 s → PccTagged s →
      (execute instr).run s = .ok res s' →
      FullUnprivInv Auth s0 s' :=
  execute_all_unpriv_monotonicity

example :
    ∀ (Auth : AuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      (step_no : Nat) (exit_wait : Bool),
      PreservesInv (FullCapStateInv Auth) (try_step step_no exit_wait) :=
  try_step_monotonicity

example :
    ∀ (Auth : AuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      {s s' : State},
      TryStepTrace s s' → FullCapStateInv Auth s → FullCapStateInv Auth s' :=
  try_step_trace_monotonicity

example :
    ∀ (tvec : Capability) (base M off : BitVec 64),
      capIsMalformed tvec = false → CapCanonical tvec →
      M.toNat < 2 ^ 14 → off.toNat ≤ M.toNat →
      capBounds { tvec with address := base + M } = capBounds { tvec with address := base } →
      capBounds { tvec with address := base + off } = capBounds { tvec with address := base } :=
  tvec_vector_bounds_convex

example :
    ∀ (Auth : AuthoritySet) (p : Privilege) (cause : BitVec 64),
      (_get_Mcause_IsInterrupt (Mk_Mcause cause) = 0#1 ∨
        (_get_Mcause_Cause (Mk_Mcause cause)).toNat ≤ 13) →
      ∀ (s : State) (addr : BitVec 64) (s' : State),
        AllCapsBoundedCanon Auth s → ValidTvec s →
        (prepare_trap_vector p cause).run s = .ok addr s' →
        AllCapsBoundedCanon Auth s' ∧ ValidTvec s' :=
  prepare_trap_vector_bounded_of_validTvec

example :
    ∀ (instr : instruction) (s : State)
      (priv : Privilege) (ctl : ctl_result) (pc : BitVec 64) (s' : State),
      (execute instr).run s = .ok (.Trap (priv, ctl, pc)) s' →
      s'.regs.get? Register.PC = some pc ∧ s' = s :=
  execute_trap_pc_eq_PC

example :
    ∀ (cap : Capability),
      PureSail (convertInvalidAddrCap cap) (ConvertInvalidAddrCapSpec cap) :=
  pureSail_convertInvalidAddrCap

example (cap c' : Capability) (h : ConvertInvalidAddrCapSpec cap c') :
    c'.address = convertInvalidAddrBits cap.address ∧
    c'.E = cap.E ∧
    c'.sealed = cap.sealed ∧
    (c'.tag = true → cap.tag = true) ∧
    (capWellFormed cap → capWellFormed c') ∧
    (CapCanonical cap → CapCanonical c') ∧
    (capWellFormed cap → CapCanonical cap →
      (cap.tag = true → ∃ b t, capBounds cap = some (b, t)) → capLeqStrict c' cap) :=
  ⟨h.addressEq, h.exponentEq, h.sealedEq, h.tagImplies,
   h.preservesWellFormed, h.preservesCanonical, h.authorityLeStrict⟩

example :
    ∀ (Auth : AuthoritySet) (s0 : State)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hno_asr : AuthHasNoASR Auth)
      (hUnsealClosed : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      FullUnprivInv Auth s0 s → PccTagged s → UserMode s →
      (execute instr).run s = .ok res s' →
      FullUnprivInv Auth s0 s' :=
  execute_all_user_step_monotonicity

example :
    ∀ (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      (execute instr).run s = .ok res s' →
      NotXretResult res :=
  execute_not_xret_trap

example :
    ∀ (Auth : AuthoritySet) (s0 : State) (imm : BitVec 12) (rs1 rd : regidx)
      (s : State) (res : ExecutionResult) (s' : State),
      UnprivInv Auth s0 s →
      (execute_JALR_capmode imm rs1 rd).run s = .ok res s' →
      UnprivInvOrSentry Auth s0 imm s' :=
  cheri_jalr_sentry_discipline

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns) (step_no : Nat) (exit_wait : Bool),
      PreservesInv FullWellFormed (try_step step_no exit_wait) :=
  try_step_full_wf

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns) {s s' : State},
      TryStepTrace s s' → FullWellFormed s → FullWellFormed s' :=
  try_step_trace_full_wf

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (Auth : AuthoritySet) (s0 s s' : State) (step_no : Nat) (instbits : BitVec 32),
      AuthHasNoASR Auth →
      (∀ c, Auth.holds c → Auth.holds (unsealCap c)) →
      ReadableTidcBounded Auth s →
      s.regs.get? Register.debug_mode_active = some false →
      FullUnprivInv Auth s0 s →
      (run_hart_active step_no).run s = .ok (.Step_Execute (.Retire_Success (), instbits)) s' →
      FullUnprivInv Auth s0 s' :=
  run_hart_active_unpriv_monotonicity

example :
    ∀ (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
      (SharedVAddr SharedPAddr : BitVec 64 → Prop)
      (htag : TagRamContract) (hplat : PlatformExterns),
      AuthHasNoSLOn Auth SharedVAddr →
      SharedAddrTranslation TransInv SharedVAddr SharedPAddr →
      ∀ (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
        UnprivInv Auth s0 s → TransInv s → RamGlobalOn SharedPAddr s →
        (execute instr).run s = .ok res s' →
        RamGlobalOn SharedPAddr s' :=
  execute_all_preserves_ramGlobalOn

example :
    ∀ {P : State → Prop} {Auth : AuthoritySet} {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
      (ctx : RegionStoreCtx P Auth SandboxVAddr SandboxPAddr)
      (instr : instruction)
      (hNotPriv : isPrivInstr instr = false)
      (hnf : isTlbFlushInstr instr = false)
      (hnc : isCheriUnprivInstr instr = false)
      (hvalid : ValidMemWidthInstr instr),
      RegionCtrlRel P SandboxPAddr (execute instr) :=
  @execute_all_non_priv_non_cap_non_sfence_regionCtrlRel

example :
    ∀ (htag : TagRamContract)
      (asid : Option (BitVec 16)) (addr : Option (BitVec 64))
      (s0 s s' : State),
      TlbSubset s0 s →
      (flush_TLB asid addr).run s = .ok () s' →
      NonCapStep s s' ∧ CtrlRegsEq s s' ∧ TlbSubset s0 s' ∧ MemTagsEq s s' :=
  flush_TLB_preserves_ctrl_mem_tlbSubset

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 s : State},
      Functions.plat_enable_dirty_update = false →
      InitialVmemSafe SandboxVAddr SandboxPAddr s0 →
      s.regs.get? Register.debug_mode_active = s0.regs.get? Register.debug_mode_active →
      s.regs.get? Register.true_cur_privilege = s0.regs.get? Register.true_cur_privilege →
      CtrlRegsEq s0 s →
      TlbSubset s0 s →
      MemTagsEqOutside SandboxPAddr s0 s →
      PointwiseTranslateOk SandboxVAddr SandboxPAddr s :=
  @translateAddr_sound_of_vmemInv

example {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
    (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0) :
    Functions.plat_enable_dirty_update = false ∧
    TagRamContract ∧ PlatformExterns ∧
    GranuleClosed SandboxPAddr ∧
    InitialVmemSafe SandboxVAddr SandboxPAddr s0 ∧
    AuthBoundedToVAddr Auth SandboxVAddr ∧
    AuthWriteBoundedToVAddr Auth SandboxVAddr :=
  ⟨ctx.svade, ctx.tagRam, ctx.plat, ctx.granuleClosed, ctx.vmemSafe, ctx.vaddrBound, ctx.writeBound⟩

example {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
    {Auth : AuthoritySet} {s0 : State}
    (sctx : SharedSandboxCtx SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0) :
    Functions.plat_enable_dirty_update = false ∧
    TagRamContract ∧ PlatformExterns ∧
    InitialVmemSafe SandboxVAddr SandboxPAddr s0 ∧
    InitialSharedVmemSafe SharedVAddr SharedPAddr s0 ∧
    AuthHasNoSLOn Auth SharedVAddr :=
  ⟨sctx.svade, sctx.tagRam, sctx.plat, sctx.vmemSafe, sctx.sharedVmemSafe, sctx.noSL⟩

example {Auth : AuthoritySet} {s0 s : State} (h : UnprivInv Auth s0 s) :
    StateBoundedBy Auth s ∧ StateCanonical s ∧ PrivCapCsrsEq s0 s ∧ ModeRegsEq s0 s :=
  ⟨h.bounded, h.canonical, h.privCapCsrs, h.mode⟩

example {Auth : AuthoritySet} {s0 s : State} (h : FullUnprivInv Auth s0 s) :
    UnprivInv Auth s0 s ∧ RamCapsBounded Auth s :=
  ⟨h.unpriv, h.ram⟩

example {s : State} (h : ValidTvec s) :
    (∀ v, s.regs.get? Register.mtvec_y = some v → ValidTvecCap v) ∧
    (∀ v, s.regs.get? Register.stvec_y = some v → ValidTvecCap v) :=
  ⟨h.mtvec, h.stvec⟩

example {P : Capability → Prop} {s : State} (h : MachineCapStateInv P s) :
    RegPredInv (RegCapProp P P) s ∧ StateCanonical s ∧
    RamCapsPredOn (fun _ => True) P s ∧ ValidTvec s ∧
    PcPccCoupled s ∧ PccUnsealed s :=
  ⟨h.regsBounded, h.canonical, h.ramBounded, h.validTvec, h.pcPccCoupled, h.pccUnsealed⟩

example {P : Capability → Prop} {s : State} (h : FullCapStateInvOrNextPccSentry P s) :
    (∀ r v, r ≠ Register.nextPCC → s.regs.get? r = some v → RegCapProp P P r v) ∧
    (∀ c, s.regs.get? Register.nextPCC = some c → P c ∨ UnsealedSentryTarget P c) ∧
    StateCanonical s ∧ RamCapsPredOn (fun _ => True) P s ∧
    ValidTvec s ∧ PcPccCoupled s ∧ PccUnsealed s :=
  ⟨h.regsBounded, h.nextPccBounded, h.canonical, h.ramBounded,
   h.validTvec, h.pcPccCoupled, h.pccUnsealed⟩

example {P : Capability → Prop} {s : State} (h : FullCapStateInvOrPccSentry P s) :
    (∀ r v, r ≠ Register.PCC → r ≠ Register.nextPCC → s.regs.get? r = some v → RegCapProp P P r v) ∧
    (∀ c, s.regs.get? Register.nextPCC = some c → P c ∨ UnsealedSentryTarget P c) ∧
    (∀ c, s.regs.get? Register.PCC = some c → P c ∨ UnsealedSentryTarget P c) ∧
    StateCanonical s ∧ RamCapsPredOn (fun _ => True) P s ∧
    ValidTvec s ∧ PcPccCoupled s ∧ PccUnsealed s :=
  ⟨h.regsBounded, h.nextPccBounded, h.pccBounded, h.canonical, h.ramBounded,
   h.validTvec, h.pcPccCoupled, h.pccUnsealed⟩

example {Auth : AuthoritySet} {s0 s' : State} {imm : BitVec 12}
    (h : UnprivInvOrSentry Auth s0 imm s') :
    (∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .nextPCC =>
          Auth.holds v ∨
          (imm = 0#12 ∧
           s'.regs.get? Register.nextPC = some v.address ∧
           UnsealedSentryFrom Auth v)
      | r => RegBoundedBy Auth r v) ∧
    StateCanonical s' ∧ PrivCapCsrsEq s0 s' ∧ ModeRegsEq s0 s' :=
  ⟨h.regsBounded, h.canonical, h.privCapCsrs, h.mode⟩

example {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {s0 : State}
    (h : InitialVmemSafe SandboxVAddr SandboxPAddr s0) :
    PtTreeProtected SandboxPAddr s0 ∧
    PointwiseTranslateOk SandboxVAddr SandboxPAddr s0 ∧
    PointwiseTranslateOk SandboxVAddr SandboxPAddr (emptyTlbState s0) :=
  ⟨h.ptTreeProtected, h.translateOk, h.emptyTlbTranslateOk⟩

example {SharedVAddr SharedPAddr : BitVec 64 → Prop} {s0 : State}
    (h : InitialSharedVmemSafe SharedVAddr SharedPAddr s0) :
    ReverseTranslateOk SharedVAddr SharedPAddr s0 ∧
    ReverseTranslateOk SharedVAddr SharedPAddr (emptyTlbState s0) :=
  ⟨h.reverseTranslateOk, h.emptyTlbReverseTranslateOk⟩

example {s1 s2 : State} (h : MemTagsEq s1 s2) :
    s2.mem = s1.mem ∧
    ∀ ta b, (read_tag_bool ta).run s2 = .ok b s2 ↔ (read_tag_bool ta).run s1 = .ok b s1 :=
  ⟨h.memEq, h.tagsEq⟩

example {SandboxPAddr : BitVec 64 → Prop} {s1 s2 : State}
    (h : MemTagsEqOutside SandboxPAddr s1 s2) :
    (∀ addr : BitVec 64, ¬ SandboxPAddr addr → s2.mem[addr.toNat]? = s1.mem[addr.toNat]?) ∧
    (∀ addr : BitVec 64, ¬ SandboxPAddr addr → ∀ b : Bool,
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s2 = .ok b s2 ↔
      (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s1 = .ok b s1) :=
  ⟨h.memEqOutside, h.tagsEqOutside⟩

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      UserSandboxInv Auth SandboxPAddr s0 s' ∨
      SentryEntryStateOn SandboxPAddr Auth s s' ∨
      TrapEntryStateOn SandboxPAddr Auth s0 s' :=
  @try_step_user_sandbox_trichotomy

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      s'.regs.get? Register.utidc = s.regs.get? Register.utidc :=
  @try_step_user_no_asr_preserves_utidc

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_exit,
          UserSandboxInv Auth SandboxPAddr s0 s_prev ∧
          (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
           TrapEntryStateOn SandboxPAddr Auth s0 s_exit) ∧
          TryStepTrace s_exit s' :=
  @try_step_user_trace_until_exit

example :
    ∀ {R : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (hSvade : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed R)
      (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
      (hva_bound : AuthBoundedToVAddr Auth R)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth R),
      UserSandboxInv Auth R s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        UserSandboxInv Auth R s0 s' ∨
        ∃ s_prev s_exit,
          UserSandboxInv Auth R s0 s_prev ∧
          (SentryEntryStateOn R Auth s_prev s_exit ∨
           TrapEntryStateOn R Auth s0 s_exit) ∧
          TryStepTrace s_exit s' :=
  @user_sandbox_bare_trace_until_exit

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (calleeRel trapRel : State → State → Prop),
      UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      UserTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' :=
  @user_sandbox_isolation_trace

example :
    ∀ {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
      {Auth : AuthoritySet} {s0 : State}
      (sctx : SharedSandboxCtx SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      RamGlobalOn SharedPAddr s →
      (try_step step_no exit_wait).run s = .ok b s' →
      RamGlobalOn SharedPAddr s' :=
  @try_step_user_preserves_ramGlobalOn

example :
    ∀ {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
      {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
      (calleeRel trapRel : State → State → Prop),
      UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      UserTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      (∀ s1 s2, RamGlobalOn SharedPAddr s1 → calleeRel s1 s2 → RamGlobalOn SharedPAddr s2) →
      (∀ s1 s2, RamGlobalOn SharedPAddr s1 → trapRel s1 s2 → RamGlobalOn SharedPAddr s2) →
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      RamGlobalOn SharedPAddr s0 →
      ∀ {s' : State},
        UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn SharedPAddr s' :=
  @user_sandbox_local_non_leakage

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hnoSL : AuthHasNoSL Auth)
      (calleeRel trapRel : State → State → Prop),
      UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      UserTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      (∀ s1 s2, RamGlobalOn (fun _ => True) s1 → calleeRel s1 s2 → RamGlobalOn (fun _ => True) s2) →
      (∀ s1 s2, RamGlobalOn (fun _ => True) s1 → trapRel s1 s2 → RamGlobalOn (fun _ => True) s2) →
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      RamGlobalOn (fun _ => True) s0 →
      ∀ {s' : State},
        UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn (fun _ => True) s' :=
  @user_sandbox_no_SL_ram_global

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      SupervisorSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
      SentryEntryStateOn SandboxPAddr Auth s s' ∨
      (TrapEntryStateOn SandboxPAddr Auth s0 s' ∧ s'.regs.get? Register.utidc = s.regs.get? Register.utidc) :=
  @try_step_supervisor_sandbox_trichotomy

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth),
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_exit,
          SupervisorSandboxInv Auth SandboxPAddr s0 s_prev ∧
          (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
           (TrapEntryStateOn SandboxPAddr Auth s0 s_exit ∧ s_exit.regs.get? Register.utidc = s_prev.regs.get? Register.utidc)) ∧
          TryStepTrace s_exit s' :=
  @try_step_supervisor_trace_until_exit

example :
    ∀ {R : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (hSvade : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed R)
      (hno_asr : AuthHasNoASR Auth)
      (hbare : ∀ p, (translationMode p).run s0 = .ok .Bare s0)
      (hva_bound : AuthBoundedToVAddr Auth R)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth R),
      SupervisorSandboxInv Auth R s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        SupervisorSandboxInv Auth R s0 s' ∨
        ∃ s_prev s_exit,
          SupervisorSandboxInv Auth R s0 s_prev ∧
          (SentryEntryStateOn R Auth s_prev s_exit ∨
           (TrapEntryStateOn R Auth s0 s_exit ∧ s_exit.regs.get? Register.utidc = s_prev.regs.get? Register.utidc)) ∧
          TryStepTrace s_exit s' :=
  @supervisor_sandbox_bare_trace_until_exit

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      (calleeRel trapRel : State → State → Prop),
      SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' :=
  @supervisor_sandbox_isolation_trace

example :
    ∀ {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
      {Auth : AuthoritySet} {s0 : State}
      (sctx : SharedSandboxCtx SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      SupervisorSandboxInv Auth SandboxPAddr s0 s →
      RamGlobalOn SharedPAddr s →
      (try_step step_no exit_wait).run s = .ok b s' →
      RamGlobalOn SharedPAddr s' :=
  @try_step_supervisor_preserves_ramGlobalOn

example :
    ∀ {SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop}
      {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
      (calleeRel trapRel : State → State → Prop),
      SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      (∀ s1 s2, RamGlobalOn SharedPAddr s1 → calleeRel s1 s2 → RamGlobalOn SharedPAddr s2) →
      (∀ s1 s2, RamGlobalOn SharedPAddr s1 → trapRel s1 s2 → RamGlobalOn SharedPAddr s2) →
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      RamGlobalOn SharedPAddr s0 →
      ∀ {s' : State},
        SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn SharedPAddr s' :=
  @supervisor_sandbox_local_non_leakage

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      (hnoSL : AuthHasNoSL Auth)
      (calleeRel trapRel : State → State → Prop),
      SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      (∀ s1 s2, RamGlobalOn (fun _ => True) s1 → calleeRel s1 s2 → RamGlobalOn (fun _ => True) s2) →
      (∀ s1 s2, RamGlobalOn (fun _ => True) s1 → trapRel s1 s2 → RamGlobalOn (fun _ => True) s2) →
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      RamGlobalOn (fun _ => True) s0 →
      ∀ {s' : State},
        SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' ∧ RamGlobalOn (fun _ => True) s' :=
  @supervisor_sandbox_no_SL_ram_global

example :
    ∀ (auth_val : Capability) (vaddr : virtaddr) (acc_type : CapAccessType),
      PreservesRegs (cap_mem_standard_errors auth_val vaddr acc_type)
        (fun res => res = none →
          CapMemAuthorised auth_val (bits_of_virtaddr vaddr) acc_type ∧
          is_aligned_vaddr vaddr Functions.cap_size.toNat = true) :=
  cheri_mem_access_authorised

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (s s' : State) (res : FetchResult),
      s.regs.get? Register.debug_mode_active = some false →
      ∀ (hrun : (fetch ()).run s = .ok res s'),
      match res with
      | .F_RVC _ =>
          CapRegsEq s s' ∧
          s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
          s'.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active ∧
          ∃ pc pcc,
            s.regs.get? Register.PC = some pc ∧
            s.regs.get? Register.PCC = some pcc ∧
            capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
            (canX pcc).run s = .ok true s ∧
            (inCapBounds pcc pc 2).run s = .ok true s
      | .F_Base _ =>
          CapRegsEq s s' ∧
          s'.regs.get? Register.PC = s.regs.get? Register.PC ∧
          s'.regs.get? Register.debug_mode_active = s.regs.get? Register.debug_mode_active ∧
          ∃ pc pcc,
            s.regs.get? Register.PC = some pc ∧
            s.regs.get? Register.PCC = some pcc ∧
            capTaggedAndNotMalformed pcc = true ∧ capIsSealed pcc = false ∧
            (canX pcc).run s = .ok true s ∧
            (inCapBounds pcc pc 2).run s = .ok true s ∧
            (inCapBounds pcc (Sail.BitVec.addInt pc 2) 2).run s = .ok true s
      | _ => True :=
  fetch_rvc_or_base_requires_pcc_bounds

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State) (rs1_cap rs2_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      ∃ t : Bool,
        (wY_bits rd { rs2_cap with tag := t }).run s = .ok () s' ∧
        (t = true ↔
          rs1_cap.tag = true ∧
          rs1_cap.sealed = false ∧
          (∃ b2 t2 b1 t1, capBounds rs2_cap = some (b2, t2) ∧ capBounds rs1_cap = some (b1, t1) ∧
            b1 ≤ b2 ∧ t2 ≤ t1) ∧
          (∃ p2 p1, (getArchPerms rs2_cap).run s = .ok (some p2) s ∧
            (getArchPerms rs1_cap).run s = .ok (some p1) s ∧
            archPermsSubset p2 p1) ∧
          (rs2_cap.g = 1#1 → rs1_cap.g = 1#1) ∧
          (rs2_cap.sd_perms &&& rs1_cap.sd_perms) = rs2_cap.sd_perms ∧
          rs2_cap.reserved_0 = 0#15 ∧ rs2_cap.reserved_1 = 0#7 ∧
          rs1_cap.reserved_0 = 0#15 ∧ rs1_cap.reserved_1 = 0#7) :=
  execute_YBLD_tag_iff

example :
    ∀ (c newCap : Capability) (newBase : BitVec 64) (len : CapLenBits)
      (exact : Bool) (s s' : State),
      CapCanonical c →
      capWellFormed c → c.tag = true →
      (inCapBoundsNoWrap c newBase (BitVec.toNatInt len)).run s = .ok true s' →
      setCapBounds c newBase ((zero_extend (m := 65) newBase) + len) = (exact, newCap) →
      capIsMalformed newCap = false →
      ∃ b1 t1 b2 t2,
        capBounds newCap = some (b1, t1) ∧
        capBounds c = some (b2, t2) ∧
        b2 ≤ b1 ∧ t1 ≤ t2 :=
  setCapBounds_monotonic_canonical

example :
    ∀ (p : Privilege) (isWrite : Bool) (s : State)
      (cheri_en s_en u_en has_asr : Bool),
      (cheri_registers_enabled ()).run s = .ok cheri_en s →
      (currentlyEnabled .Ext_S).run s = .ok s_en s →
      (currentlyEnabled .Ext_U).run s = .ok u_en s →
      (pcc_access_system_regs ()).run s = .ok has_asr s →
      (check_CSR 0x03F#12 p isWrite).run s = .ok cheri_en s ∧
      (check_CSR 0x37F#12 p isWrite).run s =
        .ok (cheri_en && check_CSR_priv 0x37F#12 p && (has_asr || !isWrite)) s ∧
      (check_CSR 0x17F#12 p isWrite).run s =
        .ok (cheri_en && s_en && check_CSR_priv 0x17F#12 p && (has_asr || !isWrite)) s ∧
      (check_CSR 0x07F#12 p isWrite).run s =
        .ok (cheri_en && u_en && (has_asr || !isWrite)) s :=
  check_CSR_cheri_iff

example :
    ∀ (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
      (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State),
      (csr = 0x03F#12 ∨ csr = 0x37F#12 ∨ csr = 0x17F#12 ∨ csr = 0x07F#12 ∨
       csr = 0x7BD#12 ∨ csr = 0x7BE#12 ∨ csr = 0x7BF#12) →
      (cheri_registers_enabled ()).run s = .ok false s →
      (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s' →
      res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_cheri_disabled_illegal

example :
    ∀ (cc : CapCheckType) (p : Privilege)
      (s : State) (old v : BitVec 64) (s_en : Bool),
      p ≠ .Machine →
      s.regs.get? Register.medeleg = some old →
      (currentlyEnabled .Ext_S).run s = .ok s_en s →
      let idx := num_of_ExceptionType (.E_Extension (.EXC_CHERI cc))
      let m' := legalize_medeleg old v
      let s1 := { s with regs := s.regs.insert Register.medeleg m' }
      (write_CSR 0x302#12 v).run s = .ok (.Ok m') s1 ∧
      (exception_delegatee (.E_Extension (.EXC_CHERI cc)) p).run s1 =
        .ok (if s_en && (BitVec.access v idx == 1#1) &&
                (BitVec.access (sys_medeleg_writable_bits ()) idx == 1#1)
             then .Supervisor else .Machine) s1 :=
  write_medeleg_delegates_cheri_exception

example :
    ∀ (w : Capability) (s s' : State) (c' : Capability),
      (read_ylen_csr 0x341#12 w).run s = .ok c' s' →
      s' = s ∧
      ∃ raw zca,
        s.regs.get? Register.mepc_y = some raw ∧
        (currentlyEnabled .Ext_Zca).run s = .ok zca s ∧
        (get_mepc ()).run s = .ok (alignedPcAddr zca raw.address) s ∧
        EpcReadResult raw c' zca :=
  read_ylen_csr_mepc_spec

example (raw c' : Capability) (zca : Bool) (h : EpcReadResult raw c' zca) :
    let al := if zca then BitVec.update raw.address 0 0#1
              else Sail.BitVec.updateSubrange raw.address 1 0 (zeros (n := 2))
    c'.address = al ∧
    BitVec.access c'.address 0 = 0#1 ∧
    (zca = false → Sail.BitVec.extractLsb c'.address 1 0 = 0#2) ∧
    (capWellFormed raw → capWellFormed c') ∧
    (capWellFormed raw → capLeq c' raw) ∧
    (raw.sealed = true → al ≠ raw.address → c'.tag = false) ∧
    (raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
      al = raw.address → c' = raw) :=
  ⟨h.addr_aligned, h.bit0_zero, h.ialign32_low_zero, h.wellFormed,
   h.authority_le, h.sealed_cleared, h.unchanged_identity⟩

example :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s ∧ ValidMstatusMpp s) (execute_MRET ()) :=
  execute_MRET_total

example :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s) (execute_SRET ()) :=
  execute_SRET_total

example (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isW isImm : Bool) (p : Privilege) :
    TotalHoare
      (fun s => (cur_privilege ()).run s = .ok p s ∧ (check_CSR csr p isW).run s = .ok false s)
      (doCSR csr rs1 rd op isW isImm)
      (fun res _ => res = .Illegal_Instruction ()) :=
  doCSR_denied_total csr rs1 rd op isW isImm p

example (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
    (isW isImm : Bool) (hylen : is_ylen_csr csr = true) :
    NoError (fun s => AllRegsPresent s ∧ AllCapsNonNegE s ∧ ValidTvecMode s ∧
                      s.regs.get? Register.debug_mode_active = some false)
      (doCSR csr rs1 rd op isW isImm) :=
  doCSR_ylen_total csr rs1 rd op isW isImm hylen

example (hSvade : Functions.plat_enable_dirty_update = false)
    (vAddr : virtaddr) (ac : AccessType ext_access_type) (hnc : ∀ c, ac ≠ .Cache c) :
    NoInternalError
      (fun s => AllRegsPresent s ∧ ValidMstatusMpp s ∧ ValidSatpForVmem s ∧
                ValidPmpConfig s ∧ TlbValidPbmt s)
      (translateAddr vAddr ac) :=
  translateAddr_svade_total hSvade vAddr ac hnc

example {SandboxPAddr : BitVec 64 → Prop}
    (htag : TagRamContract) (hplat : PlatformExterns)
    (paddr : physaddr) (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
    (pte : BitVec (pte_size * 8)) (hout : PteOutside SandboxPAddr s paddr pte_size)
    (res : Result Bool ExceptionType) (s' : State)
    (hrun : (write_pte paddr pte_size pte).run s = .ok res s') :
    CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧ TlbEq s s' ∧
    (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s) ∧
    (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
    (((match res with | .Ok _ => False | .Err _ => True) ∧ s'.mem = s.mem) ∨
      (∀ a : Nat, ¬ InByteRange paddr pte_size a → s'.mem[a]? = s.mem[a]?) ∧
      (∀ i : Fin pte_size,
        s'.mem[(bits_of_physaddr paddr).toNat + i.val]? =
          some ((pte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) :=
  write_pte_svadu_locality htag hplat paddr pte_size hpw pte hout res s' hrun

example {SandboxPAddr : BitVec 64 → Prop}
    (hSvadu : Functions.plat_enable_dirty_update = true)
    (htag : TagRamContract) (hplat : PlatformExterns)
    (vAddr : virtaddr) (ac : AccessType ext_access_type)
    (s : State) (res : Result (physaddr × PBMT × ext_ptw) (ExceptionType × ext_ptw)) (s' : State)
    (hpt : PtTreeProtected SandboxPAddr s)
    (htlb : TlbPteProtected SandboxPAddr s)
    (hrun : (translateAddr vAddr ac).run s = .ok res s') :
    CapRegsEq s s' ∧ ModeRegsEq s s' ∧ CtrlRegsEq s s' ∧
    (∀ a : BitVec 64, SandboxPAddr a → s'.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ ta : BitVec 64, (read_tag_bool ta).run s' = .ok true s' →
      (read_tag_bool ta).run s = .ok true s) ∧
    (∀ Auth, RamCapsBoundedOn SandboxPAddr Auth s → RamCapsBoundedOn SandboxPAddr Auth s') ∧
    TlbPteProtected SandboxPAddr s' ∧
    PtTreeProtected SandboxPAddr s' ∧
    (s'.mem = s.mem ∨
      ∃ (pte_size : Nat) (hpw : pte_size = 4 ∨ pte_size = 8)
        (pa : physaddr) (oldPte newPte : BitVec (pte_size * 8)),
        PteOutside SandboxPAddr s pa pte_size ∧
        (bits_of_physaddr pa).toNat % pte_size = 0 ∧
        pte_is_ptr (Mk_PTE_Flags (Sail.BitVec.extractLsb oldPte 7 0)) = false ∧
        PteAdYdOnlyUpdateW pte_size oldPte newPte ∧
        (∀ a : Nat, ¬ InByteRange pa pte_size a → s'.mem[a]? = s.mem[a]?) ∧
        (∀ i : Fin pte_size,
          s'.mem[(bits_of_physaddr pa).toNat + i.val]? =
            some ((newPte.cast (Nat.mul_comm pte_size 8)).extractLsb' (8 * i.val) 8))) :=
  translateAddr_svadu_pt_integrity hSvadu htag hplat vAddr ac s res s' hpt htlb hrun

example :
    ∀ (strictAuth : StrictAuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction),
      isSentryUnsealInstr instr = false →
      isZylgSealedGModifyInstr instr = false →
      PreservesInv (FullStrictCapInv strictAuth) (execute instr) :=
  execute_strict_sealed_immutability

example :
    ∀ (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction),
      isSentryUnsealInstr instr = false →
      PreservesInv (FullCapStateInv Auth) (execute instr) :=
  execute_zylg_sealed_immutability

example :
    ∀ (_hz : sys_cheri_zylg = false) (strictAuth : StrictAuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns) (instr : instruction),
      isSentryUnsealInstr instr = false →
      PreservesInv (FullStrictCapInv strictAuth) (execute instr) :=
  execute_no_zylg_strict_sealed_immutability

example :
    ∀ (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      FullCapStateInv Auth s →
      (execute instr).run s = .ok res s' →
      (isSentryUnsealInstr instr = false → FullCapStateInv Auth s') ∧
      (isSentryUnsealInstr instr = true → FullCapStateInvOrNextPccSentry Auth.holds s') :=
  execute_all_sealed_unseal_discipline

example :
    ∀ (_hz : sys_cheri_zylg = false) (strictAuth : StrictAuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      FullStrictCapInv strictAuth s →
      (execute instr).run s = .ok res s' →
      (isSentryUnsealInstr instr = false → FullStrictCapInv strictAuth s') ∧
      (isSentryUnsealInstr instr = true → FullCapStateInvOrNextPccSentry strictAuth.holds s') :=
  execute_no_zylg_all_sealed_unseal_discipline

example :
    ∀ (strictAuth : StrictAuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (del_priv : Privilege) (intr : Bool) (c : BitVec 8) (pc : BitVec 64) (info : Option (BitVec 64)),
      (intr = false ∨ (zero_extend (m := 63) c).toNat ≤ 13) →
      ∀ (s : State) (newPc : BitVec 64) (s' : State),
        FullStrictCapInv strictAuth s →
        (∀ pcc, s.regs.get? Register.PCC = some pcc → pcc.address = pc) →
        (trap_handler del_priv intr c pc info).run s = .ok newPc s' →
        FullStrictCapInv strictAuth s' :=
  trap_handler_strict_sealed_immutability

example :
    ∀ (Auth : AuthoritySet) (htag : TagRamContract) (hplat : PlatformExterns)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      FullCapStateInv Auth s →
      (try_step step_no exit_wait).run s = .ok b s' →
      FullCapStateInvOrPccSentry Auth.holds s' :=
  try_step_sealed_discipline

example :
    ∀ (_hz : sys_cheri_zylg = false) (strictAuth : StrictAuthoritySet)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      FullStrictCapInv strictAuth s →
      (try_step step_no exit_wait).run s = .ok b s' →
      FullCapStateInvOrPccSentry strictAuth.holds s' :=
  try_step_no_zylg_sealed_discipline

example :
    ∀ (S : Capability → Prop) (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      FullCapStateInv (derivableFrom S) s →
      (execute instr).run s = .ok res s' →
      ∀ (c_new : Capability), c_new.tag = true →
      ((∃ (r : Register) (v : RegisterType r), r ≠ Register.nextPCC ∧ s'.regs.get? r = some v ∧
          isCapReg r = true ∧ RegCapProp (· = c_new) (· = c_new) r v) ∨
        ∃ addr v o, Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
          (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
          (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
          c_new = bitsToCap true v) →
      (∀ u, S u → u.sealed = false → ¬ capLeq c_new u) →
      ∃ c_s, S c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧
        (c_new = c_s ∨ (sys_cheri_zylg = true ∧ c_s.g = 1#1 ∧ c_new = { c_s with g := 0#1 })) :=
  sealed_cap_no_unseal_or_modify_without_superset

example :
    ∀ (_hz : sys_cheri_zylg = false) (S : Capability → Prop) (htag : TagRamContract) (hplat : PlatformExterns)
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      FullStrictCapInv (derivableFromStrict S) s →
      (execute instr).run s = .ok res s' →
      ∀ (c_new : Capability), c_new.tag = true →
      ((∃ (r : Register) (v : RegisterType r), r ≠ Register.nextPCC ∧ s'.regs.get? r = some v ∧
          isCapReg r = true ∧ RegCapProp (· = c_new) (· = c_new) r v) ∨
        ∃ addr v o, Sail.BitVec.extractLsb addr 3 0 = 0#4 ∧
          (read_tag_bool (zero_extend (m := 64) (addr_to_tag_addr addr))).run s' = .ok true s' ∧
          (PreSail.readBytes 16 addr.toNat : SailM (BitVec 128 × Option Bool)).run s' = .ok (v, o) s' ∧
          c_new = bitsToCap true v) →
      (∀ u, S u → u.sealed = false → ¬ capLeqStrict c_new u) →
      ∃ c_s, S c_s ∧ c_s.tag = true ∧ c_s.sealed = true ∧ c_new = c_s :=
  sealed_cap_completely_immutable_without_superset

example (h : TagRamContract) :
    (∀ ta, StateEq (read_tag_bool ta)) ∧
    (∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' → s'.regs = s.regs ∧ s'.mem = s.mem) ∧
    (∀ ta t s u s', (write_tag_bool ta t).run s = .ok u s' → (read_tag_bool ta).run s' = .ok t s') ∧
    (∀ ta ta' t s u s', ta' ≠ ta → (write_tag_bool ta t).run s = .ok u s' →
      ∀ b, (read_tag_bool ta').run s' = .ok b s' ↔ (read_tag_bool ta').run s = .ok b s) ∧
    (∀ ta s regs mem b,
      (read_tag_bool ta).run { s with regs := regs, mem := mem } =
        .ok b { s with regs := regs, mem := mem } ↔
      (read_tag_bool ta).run s = .ok b s) :=
  ⟨h.read_stateEq, h.write_regs_mem, h.write_read_same, h.write_read_other, h.read_indep_regs_mem⟩

example (h : PlatformExterns) :
    (∀ addr, PreservesCapState (load_reservation addr)) ∧
    (∀ addr s a s', (load_reservation addr).run s = .ok a s' → TlbEq s s') ∧
    PreservesCapState (cancel_reservation ()) ∧
    (∀ s a s', (cancel_reservation ()).run s = .ok a s' → TlbEq s s') ∧
    (∀ (byte : BitVec 8), PreservesCapState (plat_term_write byte)) ∧
    (∀ (byte : BitVec 8) s a s', (plat_term_write byte).run s = .ok a s' → TlbEq s s') ∧
    PreservesCapState (get_16_random_bits ()) ∧
    (∀ s a s', (get_16_random_bits ()).run s = .ok a s' → TlbEq s s') :=
  ⟨h.load_reservation_capState, h.load_reservation_tlbEq,
   h.cancel_reservation_capState, h.cancel_reservation_tlbEq,
   h.plat_term_write_capState, h.plat_term_write_tlbEq,
   h.get_16_random_bits_capState, h.get_16_random_bits_tlbEq⟩

example (m m0 : BitVec 64) (h : MstatusControlFieldsEq m m0) :
    _get_Mstatus_MPRV m = _get_Mstatus_MPRV m0 ∧
    _get_Mstatus_MPP m = _get_Mstatus_MPP m0 ∧
    _get_Mstatus_MXR m = _get_Mstatus_MXR m0 ∧
    _get_Mstatus_SUM m = _get_Mstatus_SUM m0 ∧
    _get_Mstatus_SXL m = _get_Mstatus_SXL m0 ∧
    _get_Mstatus_YRGE m = _get_Mstatus_YRGE m0 ∧
    _get_Mstatus_UYRG m = _get_Mstatus_UYRG m0 ∧
    _get_Mstatus_SYRG m = _get_Mstatus_SYRG m0 :=
  ⟨h.mprv, h.mpp, h.mxr, h.sum, h.sxl, h.yrge, h.uyrg, h.syrg⟩

example (a b : BitVec 64) (h : Pte64StaticFieldsEq a b) :
    _get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_V (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_R (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_W (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Flags_X (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_X (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_U (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb a 7 0)) =
      _get_PTE_Flags_G (Mk_PTE_Flags (Sail.BitVec.extractLsb b 7 0)) ∧
    _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
      _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)) ∧
    _get_PTE_Ext_N (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
      _get_PTE_Ext_N (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)) ∧
    _get_PTE_Ext_res_hi (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
      _get_PTE_Ext_res_hi (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)) ∧
    _get_PTE_Ext_res_lo (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)) =
      _get_PTE_Ext_res_lo (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)) ∧
    _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
      _get_PTE_RVY_reserved (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)))) ∧
    _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
      _get_PTE_RVY_SVYRG_YR (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)))) ∧
    _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
      _get_PTE_RVY_SVYRG_YRG (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)))) ∧
    _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb a 63 54)))) =
      _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb b 63 54)))) :=
  ⟨h.v, h.r, h.w, h.x, h.u, h.g, h.pbmt, h.n, h.resHi, h.resLo,
   h.rvyReserved, h.rvyYr, h.rvyYrg, h.rvyYw⟩

-- `CapLoadStorePermissions` headline theorems
example :
    ∀ (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
      (auth_val : Capability) (vaddr : virtaddr) (s1 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
      (canC auth_val).run s1 = .ok false s1 →
      (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s' →
      ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false :=
  execute_LoadCapImm_no_C_no_tag

example :
    ∀ (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
      (auth_val : Capability) (vaddr : virtaddr) (s1 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
      (canLG auth_val).run s1 = .ok false s1 →
      (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s' →
      ∀ out s'', (rY_bits rd).run s' = .ok out s'' →
        (out.tag = true → out.g = 0#1) ∧
        (out.tag = true → capIsSealed out = false → ∀ s_q, (canLG out).run s_q = .ok false s_q) :=
  execute_LoadCapImm_no_LG

example :
    ∀ (rd rs1 : regidx) (imm : BitVec 12) (s s' : State)
      (auth_val : Capability) (vaddr : virtaddr) (s1 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
      (canLM auth_val).run s1 = .ok false s1 →
      (execute_LoadCapImm rd rs1 imm).run s = .ok RETIRE_SUCCESS s' →
      ∀ out s'', (rY_bits rd).run s' = .ok out s'' →
        out.tag = true → capIsSealed out = false →
          ∀ s_q, (canW out).run s_q = .ok false s_q ∧ (canLM out).run s_q = .ok false s_q ∧ (canSL out).run s_q = .ok false s_q :=
  execute_LoadCapImm_no_LM

example :
    ∀ (rs2 rs1 : regidx) (imm : BitVec 12) (s s' : State)
      (auth_val : Capability) (vaddr : virtaddr) (s1 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Write).run s1 = .ok none s1 →
      (canC auth_val).run s1 = .ok false s1 →
      (execute_StoreCapImm rs2 rs1 imm).run s = .ok RETIRE_SUCCESS s' →
      ∃ (rs2_cap : Capability) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s2 : State),
        rs2_cap.tag = false ∧
        (translateAddr vaddr (AccessType.Write ext_access_type.Data)).run s1 = .ok (.Ok (addr, pbmt, ptw)) s2 ∧
        (mem_write_cap addr pbmt rs2_cap false false false).run s2 = .ok (.Ok true) s' :=
  execute_StoreCapImm_no_C_no_tag

example :
    ∀ (rd rs2 rs1 : regidx) (aq rl : Bool) (s : State) (res : ExecutionResult) (s' : State)
      (vaddr : virtaddr) (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (v : Capability)
      (auth_val rs2_cap : Capability) (typ : AccessType ext_access_type)
      (s1 s2 s3 s4 s5 : State),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = EStateM.Result.ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 = EStateM.Result.ok none s2 →
      (do let c ← rY_bits rs2
          let c ← pure (clearTagIf c (Functions.not (← canC auth_val)))
          let c ← legalizeStoredPermissions c auth_val
          let t ← pure (AccessType.ReadWrite (← if ← canC auth_val then pure ext_access_type.Tagged else pure ext_access_type.Data,
                                              if c.tag then ext_access_type.Tagged else ext_access_type.Data))
          pure (c, t)).run s2 = EStateM.Result.ok (rs2_cap, typ) s3 →
      (translateAddr vaddr typ).run s3 = EStateM.Result.ok (.Ok (addr, pbmt, ptw)) s4 →
      (mem_read_cap typ addr pbmt aq (aq && rl) false).run s4 = EStateM.Result.ok (.Ok v) s5 →
      mem_write_ea_cap addr (aq && rl) rl false = .Ok () →
      cap_load_should_trap ptw v.tag = true →
      (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = EStateM.Result.ok res s' →
      res = ExecutionResult.Translate_Exception
              (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ptw) ∧
      s' = s5 :=
  execute_AMOSwapCap_trap_before_write

-- `VmemAndPte` headline theorems
example :
    ∀ (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
      (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
      (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State),
      s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 0#1 →
      (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
      let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy ext))
      let pte_u_ok := pteUOk ac priv do_sum pte
      (y = 0#1 →
        ptw'.cap_load_behaviour = (if isTaggedRead ac then .CapLoadClear else .CapLoadOk) ∧
        ptw'.cheri_page_fault = (if pte_u_ok && isTaggedWrite ac then some .CheriPage_St else none) ∧
        ((pte_u_ok && isTaggedWrite ac) = true → ok = false)) ∧
      (y = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk ∧ ptw'.cheri_page_fault = none) :=
  pte_permission_ok_YRGE0_spec

example :
    ∀ (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
      (pte : BitVec 8) (ext : BitVec 10) (ptw : ext_ptw)
      (s : State) (ms : BitVec 64) (ok : Bool) (ptw' : ext_ptw) (s' : State),
      s.regs.get? Register.mstatus = some ms → _get_Mstatus_YRGE ms = 1#1 →
      (pte_permission_ok ac priv mxr do_sum pte (some ext) ptw).run s = .ok (ok, ptw') s' →
      let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy ext)
      let yw := _get_PTE_RVY_SVYRG_YW rvy; let yr := _get_PTE_RVY_SVYRG_YR rvy; let yrg := _get_PTE_RVY_SVYRG_YRG rvy
      let xYRG := if _get_PTE_Flags_U pte == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
      let pte_u_ok := pteUOk ac priv do_sum pte
      ptw'.cheri_page_fault = (if (pte_u_ok && isTaggedWrite ac) && (yw == 0#1) then some .CheriPage_St else none) ∧
      (((pte_u_ok && isTaggedWrite ac) && (yw == 0#1)) = true → ok = false) ∧
      (isTaggedRead ac = false → ptw'.cap_load_behaviour = .CapLoadOk) ∧
      (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw'.cap_load_behaviour = .CapLoadClear) ∧
      (isTaggedRead ac = true → yr = 0#1 → yrg = 1#1 → ptw'.cap_load_behaviour = .CapLoadOk) ∧
      (isTaggedRead ac = true → yr = 1#1 → yrg = xYRG → ptw'.cap_load_behaviour = .CapLoadOk) ∧
      (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw'.cap_load_behaviour = .CapLoadTrap) :=
  pte_permission_ok_YRGE1_spec

example :
    ∀ (pteAddr : physaddr) (pte : BitVec 64)
      (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State) (ms : BitVec 64),
      s.regs.get? Register.mstatus = some ms →
      ac ≠ .Cache .CleanFlush ∧ ac ≠ .Cache .Inval →
      Functions.plat_enable_dirty_update = false →
      let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
      (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
        (update_pte 8 pteAddr pte ac ptw).run s =
          .ok (.Err (.PTW_PTE_Update ()), { ptw with cheri_page_fault := some .CheriPage_St }) s) ∧
      ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
        (∀ pte', (updated_pte_bits pte ac).run s = .ok (some pte') s →
          (update_pte 8 pteAddr pte ac ptw).run s =
            .ok (.Err (.PTW_PTE_Update ()), { ptw with cheri_page_fault := none }) s) ∧
        ((updated_pte_bits pte ac).run s = .ok none s →
          (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok none, ptw) s)) :=
  update_pte_svade_spec

example :
    ∀ (pteAddr : physaddr) (pte : BitVec 64)
      (ac : AccessType ext_access_type) (ptw : ext_ptw) (s : State) (ms : BitVec 64),
      s.regs.get? Register.mstatus = some ms →
      Functions.plat_enable_dirty_update = true →
      let yd := _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
      let pte_new := pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
      (isTaggedWrite ac = true → _get_Mstatus_YRGE ms = 1#1 → yd = 0#1 →
        (∀ b s', (write_pte pteAddr 8 pte_new).run s = .ok (.Ok b) s' →
          (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte_new), ptw) s') ∧
        (∀ e s', (write_pte pteAddr 8 pte_new).run s = .ok (.Err e) s' →
          (update_pte 8 pteAddr pte ac ptw).run s =
            .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := some .CheriPage_St }) s')) ∧
      ((isTaggedWrite ac = false ∨ _get_Mstatus_YRGE ms = 0#1 ∨ yd = 1#1) →
        (∀ pte1, (updated_pte_bits pte ac).run s = .ok (some pte1) s →
          (∀ b s', (write_pte pteAddr 8 pte1).run s = .ok (.Ok b) s' →
            (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok (some pte1), ptw) s') ∧
          (∀ e s', (write_pte pteAddr 8 pte1).run s = .ok (.Err e) s' →
            (update_pte 8 pteAddr pte ac ptw).run s =
              .ok (.Err (.PTW_Access ()), { ptw with cheri_page_fault := none }) s')) ∧
        ((updated_pte_bits pte ac).run s = .ok none s →
          (update_pte 8 pteAddr pte ac ptw).run s = .ok (.Ok none, ptw) s)) :=
  update_pte_svadu_spec

example :
    ∀ (sv_width : Nat), sv_width ≠ 32 →
    ∀ (asid : BitVec 16) (vpn : BitVec (sv_width - 12))
      (ac : AccessType ext_access_type) (priv : Privilege) (mxr do_sum : Bool)
      (ptw : ext_ptw) (idx : Nat) (ent : TLB_Entry)
      (s : State) (ms : BitVec 64),
      s.regs.get? Register.mstatus = some ms →
      _get_Mstatus_YRGE ms = 1#1 →
      isTaggedWrite ac = true →
      _get_PTE_Ext_PBMT (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)) ≠ 0b11#2 →
      (pte_rwxu_permission_ok ac priv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb ent.pte 7 0))).run s = .ok true s →
      _get_PTE_RVY_SVYRG_YW (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 1#1 →
      _get_PTE_RVY_SVYRG_YD (Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb ent.pte 63 54)))) = 0#1 →
      Functions.plat_enable_dirty_update = true →
      let pte_new := ent.pte ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 58)
      ∃ pbmt ptw1,
        ptw1.cheri_page_fault = none ∧
        (∀ b s1 s2,
          (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Ok b) s1 →
          (write_TLB idx (tlb_set_pte (k_n := 8) ent pte_new)).run s1 = .ok () s2 →
          (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
            .ok (.Ok (tlb_get_ppn sv_width ent vpn, pbmt, ptw1)) s2) ∧
        (∀ e s1,
          (write_pte ent.pteAddr 8 pte_new).run s = .ok (.Err e) s1 →
          (translate_TLB_hit sv_width asid vpn ac priv mxr do_sum ptw idx ent).run s =
            .ok (.Err (.PTW_Access (), { ptw1 with cheri_page_fault := some .CheriPage_St })) s1 ∧
          (translationException ac (.PTW_Access ()) { ptw1 with cheri_page_fault := some .CheriPage_St }).run s1 =
            .ok (.E_SAMO_Access_Fault ()) s1) :=
  translate_TLB_hit_svadu_yd0_updates_pte_and_tlb

-- `RvyGatingAndExactSpecs` headline theorems
example :
    ∀ (s : State) (misa_v : BitVec 64),
      s.regs.get? Register.misa = some misa_v →
      (currentlyEnabled .Ext_Y).run s =
        .ok (hartSupports .Ext_Y && (_get_Misa_Y misa_v == 1#1)) s :=
  currentlyEnabled_Y_spec

example :
    ∀ (s : State) (dbg : Bool)
      (priv : Privilege) (menv senv : BitVec 64) (y_en s_en : Bool),
      s.regs.get? Register.debug_mode_active = some dbg →
      ∀ (hpriv : s.regs.get? Register.true_cur_privilege = some priv),
        s.regs.get? Register.menvcfg = some menv →
        s.regs.get? Register.senvcfg = some senv →
        (currentlyEnabled .Ext_Y).run s = .ok y_en s →
        (currentlyEnabled .Ext_S).run s = .ok s_en s →
        (cheri_registers_enabled ()).run s =
          .ok (if dbg then true
               else match priv, hpriv with
               | .Machine, _ => y_en
               | .Supervisor, _ => y_en && (_get_MEnvcfg_Y menv == 1#1)
               | .User, _ => y_en && (_get_MEnvcfg_Y menv == 1#1) && (!s_en || (_get_SEnvcfg_Y senv == 1#1))) s :=
  cheri_registers_enabled_spec

example :
    ∀ (s s' : State),
      (ext_allow_disable_Y ()).run s = .ok true s' →
      s' = s ∧
      ∃ pcc ddc mepc mtvec sepc stvec,
        s.regs.get? Register.PCC = some pcc ∧
        s.regs.get? Register.ddc = some ddc ∧
        s.regs.get? Register.mepc_y = some mepc ∧
        s.regs.get? Register.mtvec_y = some mtvec ∧
        s.regs.get? Register.sepc_y = some sepc ∧
        s.regs.get? Register.stvec_y = some stvec ∧
        (is_root pcc).run s = .ok true s ∧
        (is_root ddc).run s = .ok true s ∧
        (is_root mepc).run s = .ok true s ∧
        (is_root mtvec).run s = .ok true s ∧
        (is_root sepc).run s = .ok true s ∧
        (is_root stvec).run s = .ok true s :=
  ext_allow_disable_Y_requires_all_six_root

example :
    ∀ (m v : BitVec 64) (s : State) (npc : BitVec 64),
      _get_Misa_Y m = 1#1 →
      _get_Misa_Y v = 0#1 →
      s.regs.get? Register.nextPC = some npc →
      (ext_allow_disable_Y ()).run s = .ok false s →
      (legalize_misa m v).run s = .ok m s :=
  legalize_misa_blocks_disable_Y

-- `AsrEnforcement`, `Compression`, `LocalCapNonLeakage`, `MemAndFetchSafety`, `TrapAndXret`
example :
    ∀ (csr : BitVec 12) (isWrite : Bool) (s : State) (hasAsr : Bool),
      (pcc_access_system_regs ()).run s = .ok hasAsr s →
      (check_CSR_ASR csr isWrite).run s = .ok (hasAsr || !(csrRequiresAsr csr isWrite)) s :=
  check_CSR_ASR_iff

example :
    ∀ (s : State) (res : ExecutionResult) (s' : State),
      (pcc_access_system_regs ()).run s = .ok false s →
      (execute_MRET ()).run s = .ok res s' →
      res = .Illegal_Instruction () ∧ s' = s :=
  execute_MRET_without_asr_illegal

example :
    ∀ (s : State) (res : ExecutionResult) (s' : State),
      (pcc_access_system_regs ()).run s = .ok false s →
      (execute_SRET ()).run s = .ok res s' →
      res = .Illegal_Instruction () ∧ s' = s :=
  execute_SRET_without_asr_illegal

example :
    ∀ (c : Capability), CapCanonical c →
      bitsToCap c.tag (capToMetadataBits c +++ c.address) = c :=
  bitsToCap_capToBits_roundtrip

example :
    ∀ (Auth : AuthoritySet) (s0 : State) (TransInv : State → Prop)
      (SharedVAddr SharedPAddr : BitVec 64 → Prop),
      TagRamContract → PlatformExterns →
      AuthHasNoASR Auth →
      (∀ c, Auth.holds c → Auth.holds (unsealCap c)) →
      AuthHasNoSLOn Auth SharedVAddr →
      SharedAddrTranslation TransInv SharedVAddr SharedPAddr →
      ∀ (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
        ReadableTidcBounded Auth s →
        FullUnprivInv Auth s0 s → PccTagged s →
        TransInv s →
        RamGlobalOn SharedPAddr s →
        (execute instr).run s = .ok res s' →
        FullUnprivInv Auth s0 s' ∧ RamGlobalOn SharedPAddr s' :=
  execute_all_local_cap_non_leakage

example :
    ∀ (base_reg : regidx) (offset : BitVec 64)
      (acc : AccessType ext_access_type) (width : Nat),
      isValidDataAccessType acc →
      ∀ (s : State) (res : Ext_DataAddr_Check ExtDataErr) (s' : State)
        (hrun : (ext_data_get_addr base_reg offset acc width).run s = .ok res s'),
        s' = s ∧
        ∃ auth_val newAddr,
          (get_cheri_mode_cap_addr base_reg offset).run s = .ok (auth_val, .Virtaddr newAddr) s ∧
          match res, hrun with
          | .Ext_DataAddr_OK (.Virtaddr a), _ =>
              a = newAddr ∧
              capTaggedAndNotMalformed auth_val = true ∧
              capIsSealed auth_val = false ∧
              dataAccessRequiredPerms acc auth_val s ∧
              dataAccessRequiredBounds acc auth_val newAddr width s
          | .Ext_DataAddr_Error err, _ =>
              err.cause = dataAccessFaultCause acc ∧
              err.addr = dataAccessFaultAddr acc newAddr offset :=
  ext_data_get_addr_valid_spec

example :
    ∀ (p : Privilege) (s s' : State) (ret_addr : BitVec 64) (raw : Capability),
      (currentlyEnabled .Ext_Zca).run s = .ok false s →
      (match p with
        | .Machine => s.regs.get? Register.mepc_y
        | .Supervisor => s.regs.get? Register.sepc_y
        | .User => none) = some raw →
      (prepare_xret_target p).run s = .ok ret_addr s' →
      p ≠ Privilege.User ∧
      Sail.BitVec.extractLsb ret_addr 1 0 = 0#2 ∧
      (raw.sealed = true → Sail.BitVec.extractLsb raw.address 1 0 ≠ 0#2 →
        (s'.regs.get? Register.nextPCC).map (·.tag) = some false) :=
  prepare_xret_target_ialign32

-- Pin all fields of `SentryEntryStateOn` (including `pcCoupled`)
example {SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 s' : State}
    (h : SentryEntryStateOn SandboxPAddr Auth s0 s') :
    (∀ (r : Register) (v : RegisterType r),
      s'.regs.get? r = some v →
      match r with
      | .PCC => (Auth.holds v ∨ UnsealedSentryFrom Auth v) ∧ PccNotSealed v
      | .nextPCC => Auth.holds v ∨ UnsealedSentryFrom Auth v
      | r => RegBoundedBy Auth r v) ∧
    (∀ v, s'.regs.get? Register.PCC = some v → s'.regs.get? Register.PC = some v.address) ∧
    StateCanonical s' ∧
    PrivCapCsrsEq s0 s' ∧
    ModeRegsEq s0 s' ∧
    RamCapsBoundedOn SandboxPAddr Auth s' ∧
    CtrlRegsEq s0 s' ∧
    TlbEq s0 s' ∧
    MemTagsEqOutside SandboxPAddr s0 s' ∧
    s'.regs.get? Register.utidc = s0.regs.get? Register.utidc :=
  ⟨h.regs, h.pcCoupled, h.canonical, h.privCsrs, h.mode,
   h.ram, h.ctrl, h.tlb, h.memOutside, h.utidc⟩

-- `IntPtrSandboxing` headline theorems and `IntPtrLockedExtra` fields
example :
    ∀ (base_reg : regidx) (offset : BitVec 64)
      (acc : AccessType ext_access_type) (width : Nat),
      isValidDataAccessType acc →
      ∀ (s : State) (a : BitVec 64) (s' : State),
        (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
        (ext_data_get_addr base_reg offset acc width).run s =
          .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr a)) s' →
        s' = s ∧
        ∃ d : Capability,
          s.regs.get? Register.ddc = some d ∧
          capTaggedAndNotMalformed d = true ∧
          capIsSealed d = false ∧
          dataAccessRequiredPerms acc d s ∧
          dataAccessRequiredBounds acc d a width s :=
  ext_data_get_addr_int_ptr_mode

example :
    ∀ (pcc0 ddc0 : Capability) (Sentries : Capability → Prop),
      (pcc0.tag = true → ∀ s b s', (canASR pcc0).run s = .ok b s' → b = false) →
      (ddc0.tag = true → ∀ s b s', (canASR ddc0).run s = .ok b s' → b = false) →
      (∀ c, Sentries c → c.tag = true →
        ∀ s b s', (canASR c).run s = .ok b s' → b = false) →
      AuthHasNoASR (intPtrSandboxAuth pcc0 ddc0 Sentries) :=
  intPtrSandboxAuth_hasNoASR

example :
    ∀ {SandboxVAddr : BitVec 64 → Prop}
      (pcc0 ddc0 : Capability) (Sentries : Capability → Prop),
      CapBoundsIn SandboxVAddr pcc0 →
      CapBoundsIn SandboxVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      AuthBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxVAddr :=
  @intPtrSandboxAuth_boundedToVAddr

example :
    ∀ {DataVAddr : BitVec 64 → Prop}
      (pcc0 ddc0 : Capability) (Sentries : Capability → Prop),
      (pcc0.tag = true → (canW pcc0).run default = .ok false default) →
      CapBoundsIn DataVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      AuthWriteBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) DataVAddr :=
  @intPtrSandboxAuth_writeBoundedToVAddr

example :
    ∀ {SandboxVAddr : BitVec 64 → Prop}
      (pcc0 ddc0 : Capability) (Sentries : Capability → Prop),
      CapBoundsIn SandboxVAddr pcc0 →
      CapBoundsIn SandboxVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      AuthWriteBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxVAddr :=
  @intPtrSandboxAuth_writeBoundedToVAddr_rw

example :
    ∀ {DataVAddr : BitVec 64 → Prop}
      (pcc0 ddc0 : Capability) (Sentries : Capability → Prop),
      (pcc0.tag = true → (canR pcc0).run default = .ok false default) →
      (pcc0.tag = true → (canW pcc0).run default = .ok false default) →
      CapBoundsIn DataVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      AuthBoundedToVAddr (intPtrSandboxAuth pcc0 ddc0 Sentries) DataVAddr :=
  @intPtrSandboxAuth_boundedToVAddr_xo

example :
    ∀ (bv : BitVec 32) (s : State) (inst : instruction) (s' : State),
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
      (ext_decode bv).run s = .ok inst s' →
      isSentryJumpInstr inst = false :=
  ext_decode_int_ptr_mode_no_sentry

example :
    ∀ (bv : BitVec 16) (s : State) (inst : instruction) (s' : State),
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
      (ext_decode_compressed bv).run s = .ok inst s' →
      isSentryJumpInstr inst = false :=
  ext_decode_compressed_int_ptr_mode_no_sentry

example :
    ∀ (bv : BitVec 32) (s : State) (inst : instruction) (s' : State),
      (cheri_registers_enabled ()).run s = .ok false s →
      (ext_decode bv).run s = .ok inst s' →
      isAnyCheriInstr inst = false ∧ s' = s :=
  ext_decode_cre_false_no_cheri

example :
    ∀ (bv : BitVec 16) (s : State) (inst : instruction) (s' : State),
      (cheri_registers_enabled ()).run s = .ok false s →
      (ext_decode_compressed bv).run s = .ok inst s' →
      isAnyCheriInstr inst = false ∧ s' = s :=
  ext_decode_compressed_cre_false_no_cheri

example :
    ∀ (mode : PointerMode) (s : State) (res : ExecutionResult) (s' : State),
      (execute_YMODESW mode).run s = .ok res s' →
      res = .Retire_Success () ∧
      ∃ pcc curMode,
        s.regs.get? Register.PCC = some pcc ∧
        (getCapMode pcc).run s = .ok curMode s ∧
        ((curMode = mode ∧ s' = s) ∨
         (curMode ≠ mode ∧
          ∃ c1 c2,
            (setCapMode pcc mode).run s = .ok c1 s ∧
            (convertInvalidAddrCap c1).run s = .ok c2 s ∧
            s' = { s with regs := s.regs.insert Register.nextPCC c2 })) :=
  execute_YMODESW_exact

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
      (try_step step_no exit_wait).run s = .ok b s' →
      UserSandboxInv Auth SandboxPAddr s0 s' ∨ TrapEntryStateOn SandboxPAddr Auth s0 s' :=
  @try_step_user_int_ptr_no_direct_sentry

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      AuthHasNoASR Auth →
      ∀ (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
        SupervisorSandboxInv Auth SandboxPAddr s0 s →
        (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
        (try_step step_no exit_wait).run s = .ok b s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
        (TrapEntryStateOn SandboxPAddr Auth s0 s' ∧
         s'.regs.get? Register.utidc = s.regs.get? Register.utidc) :=
  @try_step_supervisor_int_ptr_no_direct_sentry

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
      {pcc0 ddc0 : Capability} {Sentries : Capability → Prop} {s0 : State},
      Functions.plat_enable_dirty_update = false →
      TagRamContract → PlatformExterns →
      GranuleClosed SandboxPAddr →
      InitialVmemSafe SandboxVAddr SandboxPAddr s0 →
      CapBoundsIn SandboxVAddr pcc0 →
      CapBoundsIn SandboxVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      ∀ (calleeRel trapRel : State → State → Prop),
        UserSentryCalleeContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel →
        UserTrapHandlerContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 trapRel →
        UserSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s0 →
        ∀ {s' : State},
          UserSandboxTrace (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel trapRel s0 s' →
          UserSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s' :=
  @int_ptr_user_sandbox_trace

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
      {pcc0 ddc0 : Capability} {Sentries : Capability → Prop} {s0 : State},
      Functions.plat_enable_dirty_update = false →
      TagRamContract → PlatformExterns →
      GranuleClosed SandboxPAddr →
      InitialVmemSafe SandboxVAddr SandboxPAddr s0 →
      CapBoundsIn SandboxVAddr pcc0 →
      (pcc0.tag = true → (canW pcc0).run default = .ok false default) →
      CapBoundsIn SandboxVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      ∀ (calleeRel trapRel : State → State → Prop),
        UserSentryCalleeContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel →
        UserTrapHandlerContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 trapRel →
        UserSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s0 →
        ∀ {s' : State},
          UserSandboxTrace (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel trapRel s0 s' →
          UserSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s' :=
  @int_ptr_user_wx_sandbox_trace

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop}
      {pcc0 ddc0 : Capability} {Sentries : Capability → Prop} {s0 : State},
      Functions.plat_enable_dirty_update = false →
      TagRamContract → PlatformExterns →
      GranuleClosed SandboxPAddr →
      InitialVmemSafe SandboxVAddr SandboxPAddr s0 →
      (pcc0.tag = true → ∀ s b s', (canASR pcc0).run s = .ok b s' → b = false) →
      (ddc0.tag = true → ∀ s b s', (canASR ddc0).run s = .ok b s' → b = false) →
      (∀ c, Sentries c → c.tag = true →
        ∀ s b s', (canASR c).run s = .ok b s' → b = false) →
      CapBoundsIn SandboxVAddr pcc0 →
      CapBoundsIn SandboxVAddr ddc0 →
      (∀ c, Sentries c → c.sealed = true) →
      ∀ (calleeRel trapRel : State → State → Prop),
        SupervisorSentryCalleeContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel →
        SupervisorTrapHandlerContract (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 trapRel →
        SupervisorSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s0 →
        ∀ {s' : State},
          SupervisorSandboxTrace (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 calleeRel trapRel s0 s' →
          SupervisorSandboxInv (intPtrSandboxAuth pcc0 ddc0 Sentries) SandboxPAddr s0 s' :=
  @int_ptr_supervisor_sandbox_trace

example {s0 s : State} (h : IntPtrLockedExtra s0 s) :
    (cheri_registers_enabled ()).run s = .ok false s ∧
    s.regs.get? Register.ddc = s0.regs.get? Register.ddc ∧
    s.regs.get? Register.nextPCC = s0.regs.get? Register.nextPCC ∧
    PccMetaEq s0 s ∧
    AllGprsUntagged s ∧
    RamTagsSubset s0 s :=
  ⟨h.creDisabled, h.ddcEq, h.nextPccEq, h.pccMetaEq, h.gprsUntagged, h.ramTagsSubset⟩

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      IntPtrLockedUserInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      IntPtrLockedUserInv Auth SandboxPAddr s0 s' ∨ TrapEntryStateOn SandboxPAddr Auth s0 s' :=
  @try_step_user_int_ptr_locked_dichotomy

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      AuthHasNoASR Auth →
      ∀ (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
        IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s →
        (try_step step_no exit_wait).run s = .ok b s' →
        IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s' ∨ TrapEntryStateOn SandboxPAddr Auth s0 s' :=
  @try_step_supervisor_int_ptr_locked_dichotomy

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0)
      (trapRel : State → State → Prop),
      IntPtrLockedUserTrapContract Auth SandboxPAddr s0 trapRel →
      IntPtrLockedUserInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        IntPtrLockedUserTrace Auth SandboxPAddr s0 trapRel s0 s' →
        IntPtrLockedUserInv Auth SandboxPAddr s0 s' :=
  @int_ptr_locked_user_sandbox_trace

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      AuthHasNoASR Auth →
      ∀ (trapRel : State → State → Prop),
        IntPtrLockedSupervisorTrapContract Auth SandboxPAddr s0 trapRel →
        IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s0 →
        ∀ {s' : State},
          IntPtrLockedSupervisorTrace Auth SandboxPAddr s0 trapRel s0 s' →
          IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s' :=
  @int_ptr_locked_supervisor_sandbox_trace

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      IntPtrLockedUserInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        IntPtrLockedUserInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_trap,
          IntPtrLockedUserInv Auth SandboxPAddr s0 s_prev ∧
          TrapEntryStateOn SandboxPAddr Auth s0 s_trap ∧
          TryStepTrace s_trap s' :=
  @int_ptr_locked_user_trace_until_exit

example :
    ∀ {SandboxVAddr SandboxPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : SandboxCtx SandboxVAddr SandboxPAddr Auth s0),
      AuthHasNoASR Auth →
      IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_trap,
          IntPtrLockedSupervisorInv Auth SandboxPAddr s0 s_prev ∧
          TrapEntryStateOn SandboxPAddr Auth s0 s_trap ∧
          TryStepTrace s_trap s' :=
  @int_ptr_locked_supervisor_trace_until_exit

example :
    ∀ (s s' : State),
      (ext_reset_cheri ()).run s = .ok () s' →
      ExtResetCheriPost s s' :=
  ext_reset_cheri_establishes_wf

example :
    ∀ {s s' : State},
      ExtResetCheriPost s s' →
      (ext_allow_disable_Y ()).run s' = .ok true s' :=
  @ext_reset_cheri_allow_disable_Y

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
        s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
      (s s' : State), (reset ()).run s = .ok () s' →
      s'.mem = s.mem ∧
      (∀ ta b, (read_tag_bool ta).run s' = .ok b s' ↔ (read_tag_bool ta).run s = .ok b s) ∧
      StateWellFormed s' ∧ PccUnsealed s' ∧
      RegPredInv (RegCapProp (derivableFrom (fun c => c = root_cap)).holds
                             (derivableFrom (fun c => c = root_cap)).holds) s' ∧
      (ext_allow_disable_Y ()).run s' = .ok true s' ∧
      s'.regs.get? .true_cur_privilege = some Privilege.Machine ∧
      s'.regs.get? .debug_mode_active = s.regs.get? .debug_mode_active ∧
      s'.regs.get? .hart_state = s.regs.get? .hart_state ∧
      ((∀ c, s.regs.get? .sscratch_y = some c → CapCanonical c) →
       (∀ c, s.regs.get? .mscratch_y = some c → CapCanonical c) →
       (∀ c, s.regs.get? .mtidc = some c → CapCanonical c) →
       (∀ c, s.regs.get? .stidc = some c → CapCanonical c) →
       (∀ c, s.regs.get? .utidc = some c → CapCanonical c) →
       StateCanonical s') ∧
      (ValidTvec s' ↔
        (∃ am ast, s.regs.get? .mtvec = some am ∧ s.regs.get? .stvec = some ast ∧
          (_get_Mtvec_Mode (Mk_Mtvec am) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec am) = 0b01#2) ∧
          (_get_Mtvec_Mode (Mk_Mtvec ast) = 0b00#2 ∨ _get_Mtvec_Mode (Mk_Mtvec ast) = 0b01#2))) ∧
      (PcPccCoupled s' ↔ (∀ pc, s.regs.get? .PC = some pc → pc = 0#64)) :=
  reset_establishes_wf

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
        s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
      (s0 s_boot : State),
      (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot →
      s_boot.mem = s0.mem ∧
      (∀ ta b, (read_tag_bool ta).run s_boot = .ok b s_boot ↔ (read_tag_bool ta).run s0 = .ok b s0) ∧
      StateWellFormed s_boot ∧ StateCanonical s_boot ∧ ValidTvec s_boot ∧
      PcPccCoupled s_boot ∧ PccUnsealed s_boot ∧
      (ext_allow_disable_Y ()).run s_boot = .ok true s_boot ∧
      s_boot.regs.get? .debug_mode_active = some false ∧
      s_boot.regs.get? .true_cur_privilege = some Privilege.Machine ∧
      s_boot.regs.get? .hart_state = some (HartState.HART_ACTIVE ()) ∧
      (RamCapsWellFormed s0 → FullWellFormed s_boot) ∧
      (RamCapsPredOn (fun _ => True) (derivableFrom (fun c => c = root_cap)).holds s0 →
        FullCapStateInv (derivableFrom (fun c => c = root_cap)) s_boot) :=
  cold_boot_establishes_invariants

example :
    ∀ (htag : TagRamContract) (hplat : PlatformExterns)
      (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
        s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
      {s0 s_boot s' : State},
      (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot →
      RamCapsWellFormed s0 →
      TryStepTrace s_boot s' →
      FullWellFormed s' :=
  @try_step_trace_full_wf_from_cold_boot

example :
    ∀ (Auth : AuthoritySet),
      Auth.holds root_cap →
      (∀ c, Auth.holds c → Auth.holds (unsealCap c)) →
      ∀ (htag : TagRamContract) (hplat : PlatformExterns)
        (htvec : ∀ s s', (cancel_reservation ()).run s = .ok () s' →
          s'.regs.get? .mtvec = s.regs.get? .mtvec ∧ s'.regs.get? .stvec = s.regs.get? .stvec)
        {s0 s_boot s' : State},
        (sail_model_init () >>= fun _ => init_model "").run s0 = .ok () s_boot →
        RamCapsPredOn (fun _ => True) Auth.holds s0 →
        TryStepTrace s_boot s' →
        FullCapStateInv Auth s' :=
  @try_step_trace_monotonicity_from_cold_boot

example :
    ∀ (csr : BitVec 12) (s s1 : State) (b : Bool),
      isDebugCheriCsr csr →
      s.regs.get? Register.debug_mode_active = some false →
      (is_CSR_defined csr).run s = .ok b s1 →
      b = false ∧ s1 = s :=
  is_CSR_defined_debug_cheri_false

example :
    ∀ (csr : BitVec 12) (rs1 rd : regidx) (op : csrop)
      (isWrite isImm : Bool) (s : State) (res : ExecutionResult) (s' : State),
      isDebugCheriCsr csr →
      s.regs.get? Register.debug_mode_active = some false →
      (doCSR csr rs1 rd op isWrite isImm).run s = .ok res s' →
      res = .Illegal_Instruction () ∧ s' = s :=
  doCSR_debug_cheri_illegal

example :
    ∀ (s : State),
      ((∃ c, s.regs.get? Register.PCC = some c ∧ (is_root c).run s = .ok false s) ∨
       (∃ c, s.regs.get? Register.ddc = some c ∧ (is_root c).run s = .ok false s) ∨
       (∃ c, s.regs.get? Register.mepc_y = some c ∧ (is_root c).run s = .ok false s) ∨
       (∃ c, s.regs.get? Register.mtvec_y = some c ∧ (is_root c).run s = .ok false s) ∨
       (∃ c, s.regs.get? Register.sepc_y = some c ∧ (is_root c).run s = .ok false s) ∨
       (∃ c, s.regs.get? Register.stvec_y = some c ∧ (is_root c).run s = .ok false s)) →
      ∀ (b : Bool) (s' : State),
        (ext_allow_disable_Y ()).run s = .ok b s' →
        b = false ∧ s' = s :=
  ext_allow_disable_Y_false_of_non_root

example :
    ∀ (m v npc : BitVec 64) (s : State),
      s.regs.get? Register.misa = some m →
      _get_Misa_Y m = 1#1 →
      _get_Misa_Y v = 0#1 →
      s.regs.get? Register.nextPC = some npc →
      (ext_allow_disable_Y ()).run s = .ok false s →
      (write_CSR 0x301#12 v).run s = .ok (.Ok m) (setReg s Register.misa m) :=
  write_CSR_misa_blocks_disable_Y

example :
    ∀ (rs1 rd : regidx) (op : csrop) (isWrite isImm : Bool)
      (m npc : BitVec 64) (s s' : State) (res : ExecutionResult),
      s.regs.get? Register.misa = some m →
      _get_Misa_Y m = 1#1 →
      s.regs.get? Register.nextPC = some npc →
      (ext_allow_disable_Y ()).run s = .ok false s →
      (doCSR 0x301#12 rs1 rd op isWrite isImm).run s = .ok res s' →
      ∃ m', s'.regs.get? Register.misa = some m' ∧ _get_Misa_Y m' = 1#1 :=
  doCSR_misa_preserves_Y_when_non_root

example :
    ∀ (base_reg : regidx) (offset : BitVec 64) (acc : AccessType ext_access_type)
      (width : Nat) (base_val : BitVec 64) (s : State),
      isValidDataAccessType acc →
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s →
      s.regs.get? Register.ddc = some root_cap →
      (rX_bits base_reg).run s = .ok base_val s →
      0 < width →
      (ext_data_get_addr base_reg offset acc width).run s =
        .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr (base_val + offset))) s :=
  ext_data_get_addr_cre_false_root_ddc_ok

example :
    ∀ (start_addr addr : BitVec 64) (len : Nat) (s : State),
      (∃ d, s.regs.get? Register.debug_mode_active = some d) →
      (cheri_fetch_addr_check start_addr addr root_cap len).run s =
        .ok (.Ext_FetchAddr_OK (virtaddr.Virtaddr addr)) s :=
  cheri_fetch_addr_check_root_pcc_ok

example :
    ∀ (s : State),
      (cheri_registers_enabled ()).run s = .ok false s →
      s.regs.get? Register.ddc = some root_cap →
      (∃ d, s.regs.get? Register.debug_mode_active = some d) →
      (effective_cheri_mode ()).run s = .ok .IntPtrMode s ∧
      (∀ (base_reg : regidx) (offset base_val : BitVec 64)
         (acc : AccessType ext_access_type) (width : Nat),
        isValidDataAccessType acc →
        (rX_bits base_reg).run s = .ok base_val s →
        0 < width →
        (ext_data_get_addr base_reg offset acc width).run s =
          .ok (.Ext_DataAddr_OK (virtaddr.Virtaddr (base_val + offset))) s) ∧
      (∀ (start_addr addr : BitVec 64) (len : Nat),
        (cheri_fetch_addr_check start_addr addr root_cap len).run s =
          .ok (.Ext_FetchAddr_OK (virtaddr.Virtaddr addr)) s) :=
  cre_false_baseline_rv64_compatible

example :
    ∀ (uimm9 : BitVec 9) (s : State),
      (encdec_ybndsw_imm_forwards uimm9).run s = .ok (ybndswImmVal uimm9) s ∧
      1 ≤ (ybndswImmVal uimm9).toNat ∧ (ybndswImmVal uimm9).toNat ≤ 4096 :=
  encdec_ybndsw_imm_forwards_exact

example :
    ∀ (rd rs1 : regidx) (uimm9 : BitVec 9) (s s' : State)
      (rs1_cap : Capability) (inBounds : Bool),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (inCapBoundsNoWrap rs1_cap rs1_cap.address
        (Sail.BitVec.toNatInt (zero_extend (m := 65) (ybndswImmVal uimm9)))).run s = .ok inBounds s →
      (execute_YBNDSWI rd rs1 uimm9).run s = .ok RETIRE_SUCCESS s' →
      let length : CapLenBits := zero_extend (m := 65) (ybndswImmVal uimm9)
      let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + length
      let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
      let outCap := clearTagIf newCap (!inBounds || (!exact || (capBoundsCheckMalformed newCap || newCap.sealed)))
      (wY_bits rd outCap).run s = .ok () s' ∧
      (outCap.tag = true ↔
        newCap.tag = true ∧ inBounds = true ∧ exact = true ∧
        capBoundsCheckMalformed newCap = false ∧ newCap.sealed = false) :=
  execute_YBNDSWI_spec

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State)
      (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool),
      capWellFormed rs1_cap →
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rX_bits rs2).run s = .ok len s →
      (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s →
      (execute_YBNDSW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
      let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
      let outCap := clearTagIf newCap (!(inBounds && exact) || (capBoundsCheckMalformed newCap || newCap.sealed))
      (wY_bits rd outCap).run s = .ok () s' ∧
      (outCap.tag = true →
        capIsMalformed outCap = false ∧
        capBounds outCap = some (rs1_cap.address.toNat, rs1_cap.address.toNat + len.toNat)) :=
  execute_YBNDSW_exact_bounds

example :
    ∀ (rd rs1 : regidx) (uimm9 : BitVec 9) (s s' : State)
      (rs1_cap : Capability) (inBounds : Bool),
      capWellFormed rs1_cap →
      (rY_bits rs1).run s = .ok rs1_cap s →
      (inCapBoundsNoWrap rs1_cap rs1_cap.address
        (Sail.BitVec.toNatInt (zero_extend (m := 65) (ybndswImmVal uimm9)))).run s = .ok inBounds s →
      (execute_YBNDSWI rd rs1 uimm9).run s = .ok RETIRE_SUCCESS s' →
      let length : CapLenBits := zero_extend (m := 65) (ybndswImmVal uimm9)
      let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + length
      let (exact, newCap) := setCapBounds rs1_cap rs1_cap.address newTop
      let outCap := clearTagIf newCap (!inBounds || (!exact || (capBoundsCheckMalformed newCap || newCap.sealed)))
      (wY_bits rd outCap).run s = .ok () s' ∧
      (outCap.tag = true →
        capIsMalformed outCap = false ∧
        capBounds outCap = some (rs1_cap.address.toNat, rs1_cap.address.toNat + (ybndswImmVal uimm9).toNat)) :=
  execute_YBNDSWI_exact_bounds

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State)
      (rs1_cap : Capability) (len : BitVec 64) (inBounds : Bool),
      CapCanonical rs1_cap → capWellFormed rs1_cap →
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rX_bits rs2).run s = .ok len s →
      (inCapBoundsNoWrap rs1_cap rs1_cap.address (Sail.BitVec.toNatInt len)).run s = .ok inBounds s →
      (execute_YBNDSRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      let newTop : CapLenBits := zero_extend (m := 65) rs1_cap.address + zero_extend (m := 65) len
      let newCap := (setCapBounds rs1_cap rs1_cap.address newTop).2
      let outCap := clearTagIf newCap (!inBounds || (capBoundsCheckMalformed newCap || newCap.sealed))
      (wY_bits rd outCap).run s = .ok () s' ∧
      (outCap.tag = true →
        capIsMalformed outCap = false ∧
        ∃ b' t' b1 t1,
          capBounds outCap = some (b', t') ∧
          capBounds rs1_cap = some (b1, t1) ∧
          b' ≤ rs1_cap.address.toNat ∧
          rs1_cap.address.toNat + len.toNat ≤ t' ∧
          b1 ≤ b' ∧ t' ≤ t1) :=
  execute_YBNDSRW_enclosing_bounds

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State)
      (rs1_cap : Capability) (rs2_val : BitVec 64),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rX_bits rs2).run s = .ok rs2_val s →
      (execute_YADDRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      ∃ (rep : Bool) (outCap : Capability),
        (capBoundsEqual rs1_cap { rs1_cap with address := rs2_val }).run s = .ok rep s ∧
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = rs2_val ∧
        (outCap.tag = true ↔
          rs1_cap.tag = true ∧ rep = true ∧
          rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) :=
  execute_YADDRW_spec

example :
    ∀ (rd rs1 : regidx) (imm : BitVec 12) (s s' : State) (rs1_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (execute_YADDI rd rs1 imm).run s = .ok RETIRE_SUCCESS s' →
      let target := rs1_cap.address + sign_extend (m := 64) imm
      ∃ (rep : Bool) (outCap : Capability),
        (capBoundsEqual rs1_cap { rs1_cap with address := target }).run s = .ok rep s ∧
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = target ∧
        (outCap.tag = true ↔
          rs1_cap.tag = true ∧ rep = true ∧
          rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) :=
  execute_YADDI_spec

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State)
      (rs1_cap : Capability) (rs2_val : BitVec 64),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rX_bits rs2).run s = .ok rs2_val s →
      (execute_YADD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      let target := rs1_cap.address + rs2_val
      ∃ (rep : Bool) (outCap : Capability),
        (capBoundsEqual rs1_cap { rs1_cap with address := target }).run s = .ok rep s ∧
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = target ∧
        (outCap.tag = true ↔
          rs1_cap.tag = true ∧ rep = true ∧
          rs1_cap.sealed = false ∧ capBoundsCheckMalformed rs1_cap = false) :=
  execute_YADD_spec

example :
    ∀ (rs2 rs1 rd : regidx) (op : brop_zba_y) (s s' : State)
      (rs1_val : BitVec 64) (rs2_cap : Capability),
      (rX_bits rs1).run s = .ok rs1_val s →
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_ZBA_Y_RTYPE rs2 rs1 rd op).run s = .ok RETIRE_SUCCESS s' →
      let target := rs2_cap.address + shiftl rs1_val (zbaYShift op)
      ∃ (rep : Bool) (outCap : Capability),
        (capBoundsEqual rs2_cap { rs2_cap with address := target }).run s = .ok rep s ∧
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = target ∧
        (outCap.tag = true ↔
          rs2_cap.tag = true ∧ rep = true ∧
          rs2_cap.sealed = false ∧ capBoundsCheckMalformed rs2_cap = false) :=
  execute_ZBA_Y_RTYPE_spec

example :
    ∀ (rs2 rs1 rd : regidx) (op : bropw_zba_y) (s s' : State)
      (rs1_val : BitVec 64) (rs2_cap : Capability),
      (rX_bits rs1).run s = .ok rs1_val s →
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_ZBA_Y_RTYPEUW rs2 rs1 rd op).run s = .ok RETIRE_SUCCESS s' →
      let target := rs2_cap.address +
        shiftl (zero_extend (m := 64) (Sail.BitVec.extractLsb rs1_val 31 0)) (zbaYWShift op)
      ∃ (rep : Bool) (outCap : Capability),
        (capBoundsEqual rs2_cap { rs2_cap with address := target }).run s = .ok rep s ∧
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = target ∧
        (outCap.tag = true ↔
          rs2_cap.tag = true ∧ rep = true ∧
          rs2_cap.sealed = false ∧ capBoundsCheckMalformed rs2_cap = false) :=
  execute_ZBA_Y_RTYPEUW_spec

example :
    ∀ (imm : BitVec 20) (rd : regidx) (s s' : State)
      (pcc : Capability) (pc : BitVec 64),
      s.regs.get? Register.PCC = some pcc →
      s.regs.get? Register.PC = some pc →
      (execute_AUIPC_capmode imm rd).run s = .ok RETIRE_SUCCESS s' →
      let target := pc + sign_extend (m := 64) (imm +++ 0x000#12)
      ∃ (rep : Bool),
        (capBoundsEqual pcc { pcc with address := target }).run s = .ok rep s ∧
        let outCap := clearTagIf { pcc with address := target } (!rep)
        (wY_bits rd outCap).run s = .ok () s' ∧
        outCap.address = target ∧
        (outCap.tag = true ↔ pcc.tag = true ∧ rep = true) :=
  execute_AUIPC_capmode_spec

example :
    ∀ (c0 c1 : Capability) (s : State),
      (capIsSubset c0 c1).run s = .ok true s ↔
        capIsMalformed c0 = false ∧ capIsMalformed c1 = false ∧
        (∃ b0 t0 b1 t1, capBounds c0 = some (b0, t0) ∧ capBounds c1 = some (b1, t1) ∧ b1 ≤ b0 ∧ t0 ≤ t1) ∧
        (∃ p0 p1, capPackedPerms c0 = some p0 ∧ capPackedPerms c1 = some p1 ∧ permsLeq p0 p1) ∧
        c0.g.toNat ≤ c1.g.toNat :=
  capIsSubset_true_iff

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State)
      (rs1_cap rs2_cap : Capability) (sub : Bool),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rY_bits rs2).run s = .ok rs2_cap s →
      (capIsSubset rs2_cap rs1_cap).run s = .ok sub s →
      (if (rs1_cap.tag == rs2_cap.tag) && sub then 1#64 else 0#64) = 1#64 →
      (wX_bits rd 1#64).run s = .ok () s' →
      rs1_cap.tag = true → rs1_cap.sealed = false →
      (execute_YSS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧
      rs2_cap.tag = true ∧ capWellFormed rs2_cap ∧ capLeq rs2_cap rs1_cap :=
  execute_YSS_true_implies_capLeq

-- `CheriExceptions` headline theorems
example :
    ∀ (auth_val : Capability) (vaddr : virtaddr)
      (acc_type : CapAccessType) (auth : Bool) (s : State),
      (cap_mem_access_authorised auth_val vaddr acc_type).run s = .ok auth s →
      (cap_mem_standard_errors auth_val vaddr acc_type).run s =
        .ok (if !auth then
               some (ExecutionResult.CHERI_Exception (expectedCapMemCause acc_type, vaddr))
             else if !is_aligned_vaddr vaddr Functions.cap_size.toNat then
               some (ExecutionResult.Memory_Exception (vaddr, expectedCapAlignFault acc_type))
             else none) s :=
  cap_mem_standard_errors_priority

example :
    ∀ (base_reg : regidx) (offset : BitVec 64)
      (acc : AccessType ext_access_type) (width : Nat)
      (auth_val : Capability) (base : BitVec 64) (err : ExtDataErr) (s s' : State),
      isValidDataAccessType acc →
      (get_cheri_mode_cap_addr base_reg offset).run s = .ok (auth_val, .Virtaddr (base + offset)) s →
      (ext_data_get_addr base_reg offset acc width).run s = .ok (.Ext_DataAddr_Error err) s' →
      s' = s ∧ err = expectedDataErr acc base offset :=
  ext_data_get_addr_error_exact

example :
    ∀ (cc : CapCheckType) (addr pc : BitVec 64)
      (cur_priv del_priv : Privilege) (s s' : State),
      (cur_privilege ()).run s = .ok cur_priv s →
      s.regs.get? Register.PC = some pc →
      (exception_delegatee (.E_Extension (.EXC_CHERI cc)) cur_priv).run s = .ok del_priv s →
      (handle_cheri_exception cc (.Virtaddr addr)).run s = .ok () s' →
      (del_priv = .Machine →
        (∃ c, s'.regs.get? Register.mcause = some c ∧
          Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
          Sail.BitVec.extractLsb c 62 0 =
            zero_extend (m := 63) (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))) ∧
        s'.regs.get? Register.mtval = some (convertInvalidAddrBits addr)) ∧
      (del_priv = .Supervisor →
        (∃ c, s'.regs.get? Register.scause = some c ∧
          Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
          Sail.BitVec.extractLsb c 62 0 =
            zero_extend (m := 63) (to_bits (l := 8) (num_of_ext_exc_type (.EXC_CHERI cc)))) ∧
        s'.regs.get? Register.stval = some (convertInvalidAddrBits addr)) ∧
      (∀ r, isGprOrDdc r → s'.regs.get? r = s.regs.get? r) :=
  handle_cheri_exception_exact

example :
    ∀ (pc : BitVec 64) (cur_priv del_priv : Privilege) (s s' : State),
      (cur_privilege ()).run s = .ok cur_priv s →
      s.regs.get? Register.PC = some pc →
      (exception_delegatee (.E_Extension (.EXC_CHERI (.CapCheckType_Inst ()))) cur_priv).run s = .ok del_priv s →
      (ext_handle_fetch_check_error ()).run s = .ok () s' →
      (del_priv = .Machine →
        (∃ c, s'.regs.get? Register.mcause = some c ∧
          Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
          Sail.BitVec.extractLsb c 62 0 = zero_extend (m := 63) (to_bits (l := 8) 32)) ∧
        s'.regs.get? Register.mtval = some 0#64) ∧
      (del_priv = .Supervisor →
        (∃ c, s'.regs.get? Register.scause = some c ∧
          Sail.BitVec.extractLsb c 63 63 = 0#1 ∧
          Sail.BitVec.extractLsb c 62 0 = zero_extend (m := 63) (to_bits (l := 8) 32)) ∧
        s'.regs.get? Register.stval = some 0#64) ∧
      (∀ r, isGprOrDdc r → s'.regs.get? r = s.regs.get? r) :=
  ext_handle_fetch_check_error_exact

-- `VmemCapLoadStorePmp` headline theorems
example :
    ∀ (pte_width : Nat) (pteAddr : physaddr)
      (pte : BitVec (pte_width * 8)) (ac : AccessType ext_access_type)
      (ptw : ext_ptw) (res : Result (Option (BitVec (pte_width * 8))) PTW_Error) (ptw' : ext_ptw)
      (s s' : State),
      (update_pte pte_width pteAddr pte ac ptw).run s = .ok (res, ptw') s' →
      ptw'.cap_load_behaviour = ptw.cap_load_behaviour ∧
      (∀ u, res = .Ok u → ptw' = ptw) :=
  update_pte_preserves_cap_load_behaviour

example :
    ∀ (vAddr : virtaddr) (ac : AccessType ext_access_type)
      (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
      (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw),
      s.regs.get? Register.mstatus = some ms →
      (cur_privilege ()).run s = .ok cp s →
      (effectivePrivilege ac ms cp).run s = .ok effPriv s →
      (translationMode effPriv).run s = .ok mode s →
      (mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57) →
      (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s' →
      ∃ (pte : BitVec 64),
        let mxr := (_get_Mstatus_MXR ms == 1#1)
        let do_sum := (_get_Mstatus_SUM ms == 1#1)
        (pte_permission_ok ac effPriv mxr do_sum (Mk_PTE_Flags (Sail.BitVec.extractLsb pte 7 0))
          (some (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))) init_ext_ptw).run s =
          .ok (true, ptw) s :=
  translateAddr_ok_ptw_spec

example :
    ∀ (vAddr : virtaddr) (ac : AccessType ext_access_type)
      (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
      (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw),
      s.regs.get? Register.mstatus = some ms →
      _get_Mstatus_YRGE ms = 0#1 →
      (cur_privilege ()).run s = .ok cp s →
      (effectivePrivilege ac ms cp).run s = .ok effPriv s →
      (translationMode effPriv).run s = .ok mode s →
      (mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57) →
      (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s' →
      ∃ pte : BitVec 64,
        let flags := Sail.BitVec.extractLsb pte 7 0
        let y := _get_PTE_RVY_Y (Mk_PTE_RVY (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54))))
        (y = 0#1 →
          ptw.cap_load_behaviour = (if isTaggedRead ac then CapLoadBehaviour.CapLoadClear else CapLoadBehaviour.CapLoadOk) ∧
          (pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) flags && isTaggedWrite ac) = false) ∧
        (y = 1#1 → ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadOk) :=
  translateAddr_ok_YRGE0_cor

example :
    ∀ (vAddr : virtaddr) (ac : AccessType ext_access_type)
      (s s' : State) (cp effPriv : Privilege) (mode : SATPMode) (ms : BitVec 64)
      (paddr : physaddr) (pbmt : PBMT) (ptw : ext_ptw),
      s.regs.get? Register.mstatus = some ms →
      _get_Mstatus_YRGE ms = 1#1 →
      (cur_privilege ()).run s = .ok cp s →
      (effectivePrivilege ac ms cp).run s = .ok effPriv s →
      (translationMode effPriv).run s = .ok mode s →
      (mode = .Sv39 ∨ mode = .Sv48 ∨ mode = .Sv57) →
      (translateAddr vAddr ac).run s = .ok (.Ok (paddr, pbmt, ptw)) s' →
      ∃ pte : BitVec 64,
        let flags := Sail.BitVec.extractLsb pte 7 0
        let rvy := Mk_PTE_RVY_SVYRG (_get_PTE_Ext_rvy (Mk_PTE_Ext (Sail.BitVec.extractLsb pte 63 54)))
        let yw := _get_PTE_RVY_SVYRG_YW rvy
        let yr := _get_PTE_RVY_SVYRG_YR rvy
        let yrg := _get_PTE_RVY_SVYRG_YRG rvy
        let xYRG := if _get_PTE_Flags_U flags == 1#1 then _get_Mstatus_UYRG ms else _get_Mstatus_SYRG ms
        ((pteUOk ac effPriv (_get_Mstatus_SUM ms == 1#1) flags && isTaggedWrite ac) && (yw == 0#1)) = false ∧
        (isTaggedRead ac = true → yr = 0#1 → yrg = 0#1 → ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadClear) ∧
        (isTaggedRead ac = true → yr = 1#1 → yrg ≠ xYRG → ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap) :=
  translateAddr_ok_YRGE1_cor

example :
    ∀ (rd rs1 : regidx) (aq rl : Bool) (s s' : State)
      (auth_val : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
      (ptw : ext_ptw) (s1 s2 s3 : State),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 →
      (canC auth_val).run s2 = .ok bC s2 →
      (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
        .ok (.Ok (addr, pbmt, ptw)) s3 →
      ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadClear →
      (execute_LoadResCap rd rs1 aq rl).run s = .ok RETIRE_SUCCESS s' →
      ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false :=
  execute_LoadResCap_CapLoadClear_no_tag

example :
    ∀ (rd rs2 rs1 : regidx) (aq rl : Bool) (s s' : State)
      (auth_val rs2_cap : Capability) (vaddr : virtaddr) (typ : AccessType ext_access_type)
      (addr : physaddr) (pbmt : PBMT) (ptw : ext_ptw) (s1 s2 s3 s4 : State),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_ReadWrite).run s1 = .ok none s2 →
      (do let c ← rY_bits rs2
          let c ← pure (clearTagIf c (Functions.not (← canC auth_val)))
          let c ← legalizeStoredPermissions c auth_val
          let t ← pure (AccessType.ReadWrite (← if ← canC auth_val then pure ext_access_type.Tagged else pure ext_access_type.Data,
                                              if c.tag then ext_access_type.Tagged else ext_access_type.Data))
          pure (c, t)).run s2 = .ok (rs2_cap, typ) s3 →
      (translateAddr vaddr typ).run s3 = .ok (.Ok (addr, pbmt, ptw)) s4 →
      ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadClear →
      (execute_AMOSwapCap rd rs2 rs1 aq rl).run s = .ok RETIRE_SUCCESS s' →
      ∀ out s'', (rY_bits rd).run s' = .ok out s'' → out.tag = false :=
  execute_AMOSwapCap_CapLoadClear_no_tag

example :
    ∀ (rd rs1 : regidx) (imm : BitVec 12)
      (s : State) (res : ExecutionResult) (s' : State)
      (auth_val v : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
      (ptw : ext_ptw) (s1 s2 s3 s4 : State),
      (get_cheri_mode_cap_addr rs1 (sign_extend (m := 64) imm)).run s = .ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 →
      (canC auth_val).run s2 = .ok bC s2 →
      (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
        .ok (.Ok (addr, pbmt, ptw)) s3 →
      (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt false false false).run s3 =
        .ok (.Ok v) s4 →
      ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap →
      v.tag = true →
      (execute_LoadCapImm rd rs1 imm).run s = .ok res s' →
      res = ExecutionResult.Translate_Exception (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ptw) ∧
      s' = s4 :=
  execute_LoadCapImm_CapLoadTrap_rejects_tagged

example :
    ∀ (rd rs1 : regidx) (aq rl : Bool)
      (s : State) (res : ExecutionResult) (s' : State)
      (auth_val v : Capability) (vaddr : virtaddr) (bC : Bool) (addr : physaddr) (pbmt : PBMT)
      (ptw : ext_ptw) (s1 s2 s3 s4 : State),
      (get_cheri_mode_cap_addr rs1 (zeros (n := 64))).run s = .ok (auth_val, vaddr) s1 →
      (cap_mem_standard_errors auth_val vaddr CapAccessType.Cap_Read).run s1 = .ok none s2 →
      (canC auth_val).run s2 = .ok bC s2 →
      (translateAddr vaddr (AccessType.Read (if bC then ext_access_type.Tagged else ext_access_type.Data))).run s2 =
        .ok (.Ok (addr, pbmt, ptw)) s3 →
      (mem_read_cap (AccessType.Read ext_access_type.Data) addr pbmt aq (aq && rl) true).run s3 =
        .ok (.Ok v) s4 →
      ptw.cap_load_behaviour = CapLoadBehaviour.CapLoadTrap →
      v.tag = true →
      (execute_LoadResCap rd rs1 aq rl).run s = .ok res s' →
      res = ExecutionResult.Translate_Exception (vaddr, ExceptionType.E_Extension (ext_exc_type.EXC_CHERI (CapCheckType.CapCheckType_Pte CheriPageAccess.CheriPage_Ld)), ptw) ∧
      s' = s4 :=
  execute_LoadResCap_CapLoadTrap_rejects_tagged

example :
    ∀ (acc : AccessType ext_access_type) (attrs : LeanRV64D.PMA),
      ext_pma_check acc attrs = false ↔
        attrs.taggable = false ∧ attrs.taggableAccessFaults = true ∧ isTaggedWrite acc = true :=
  ext_pma_check_spec

example :
    ∀ (addr : physaddr) (width : Nat)
      (acc : AccessType ext_access_type) (priv : Privilege)
      (s : State) (res : Option ExceptionType) (s' : State),
      (pmpCheck addr width acc priv).run s = .ok res s' →
      s' = s ∧
      ((∃ i, i < 64 ∧ (∀ j, j < i → pmpEntryMatches addr width acc priv j s none) ∧
          pmpEntryMatches addr width acc priv i s (some res)) ∨
       ((∀ j, j < 64 → pmpEntryMatches addr width acc priv j s none) ∧
          ((priv = Privilege.Machine ∧ res = none) ∨
           (priv ≠ Privilege.Machine ∧ ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some f)))) :=
  pmpCheck_first_match_sound

example :
    ∀ (addr : physaddr) (width : Nat)
      (acc : AccessType ext_access_type) (priv : Privilege)
      (s : State) (res : Option ExceptionType) (s' : State),
      priv ≠ Privilege.Machine →
      (∀ j, j < 64 → pmpEntryMatches addr width acc priv j s none) →
      (pmpCheck addr width acc priv).run s = .ok res s' →
      s' = s ∧ ∃ f, (accessToFault acc).run s = .ok f s ∧ res = some f :=
  pmpCheck_no_match_denies_non_machine

example :
    ∀ (pbmt : PBMT) (paddr : physaddr) (width : Nat)
      (accTy : AccessType ext_access_type) (res_or_con : Bool)
      (pmas : List PMA_Region) (s : State) (res : Option ExceptionType) (s' : State),
      s.regs.get? Register.pma_regions = some pmas →
      (pmaCheck pbmt paddr width accTy res_or_con).run s = .ok res s' →
      s' = s ∧
      (matching_pma pmas paddr width = none → res = some (accessFaultFromAccessType accTy)) ∧
      (∀ reg, matching_pma pmas paddr width = some reg →
        ext_pma_check accTy (resolve_pma_pbmt reg.attributes pbmt) = false →
        res = some (accessFaultFromAccessType accTy) ∨
        res = some (alignmentFaultFromAccessType accTy)) :=
  pmaCheck_rejects_untaggable_or_unmapped

example :
    ∀ (typ : AccessType ext_access_type) (priv : Privilege)
      (pbmt : PBMT) (paddr : physaddr) (width : Nat) (res_or_con : Bool)
      (s : State) (res : Option ExceptionType) (s' : State),
      (phys_access_check typ priv pbmt paddr width res_or_con).run s = .ok res s' →
      s' = s ∧
      ((Functions.sys_pmp_count ≠ 0 ∧ ∃ e, (pmpCheck paddr width typ priv).run s = .ok (some e) s) ∨
       (∃ e, (pmaCheck pbmt paddr width typ res_or_con).run s = .ok (some e) s) →
       ∃ e, res = some e) :=
  phys_access_check_propagates_fault

example :
    ∀ (typ : AccessType ext_access_type) (addr : physaddr)
      (pbmt : PBMT) (aq rl res : Bool) (ms : BitVec 64) (cp priv : Privilege)
      (s s' : State) (e : ExceptionType) (r : Result Capability ExceptionType),
      s.regs.get? Register.mstatus = some ms →
      (cur_privilege ()).run s = .ok cp s →
      (effectivePrivilege typ ms cp).run s = .ok priv s →
      (phys_access_check typ priv pbmt addr Functions.cap_size.toNat res).run s = .ok (some e) s →
      (mem_read_cap typ addr pbmt aq rl res).run s = .ok r s' →
      ∃ e', r = .Err e' :=
  mem_read_cap_err_of_phys_access_fault

example :
    ∀ (addr : physaddr) (pbmt : PBMT) (cap : Capability)
      (aq rl con : Bool) (ms : BitVec 64) (cp priv : Privilege)
      (s s' : State) (e : ExceptionType) (r : Result Bool ExceptionType),
      s.regs.get? Register.mstatus = some ms →
      (cur_privilege ()).run s = .ok cp s →
      (effectivePrivilege (AccessType.Write (if cap.tag then ext_access_type.Tagged else ext_access_type.Data)) ms cp).run s = .ok priv s →
      (phys_access_check (AccessType.Write (if cap.tag then ext_access_type.Tagged else ext_access_type.Data))
        priv pbmt addr Functions.cap_size.toNat con).run s = .ok (some e) s →
      (mem_write_cap addr pbmt cap aq rl con).run s = .ok r s' →
      ∃ e', r = .Err e' :=
  mem_write_cap_err_of_phys_access_fault

-- `CheriExactSpecsAndTotality` headline theorems

example :
    ∀ (rd rs1 : regidx) (s s' : State)
      (rs1_cap : Capability) (bopt : Option (BitVec 64 × BitVec 65)),
      (rY_bits rs1).run s = .ok rs1_cap s →
      ∀ (hb : (getCapBoundsBits rs1_cap).run s = .ok bopt s),
        (execute_YBASER rd rs1).run s = .ok RETIRE_SUCCESS s' →
        (wX_bits rd (match bopt, hb with | none, _ => 0#64 | some (base, _), _ => base)).run s = .ok () s' :=
  execute_YBASER_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State)
      (rs1_cap : Capability) (bopt : Option (Nat × Nat)),
      (rY_bits rs1).run s = .ok rs1_cap s →
      ∀ (hb : (getCapBounds rs1_cap).run s = .ok bopt s),
        (execute_YTOPR rd rs1).run s = .ok RETIRE_SUCCESS s' →
        let top := match bopt, hb with | none, _ => 0 | some (_, t), _ => t
        (wX_bits rd (to_bits (l := Functions.xlen) (if top >b cap_max_addr.toNat then cap_max_addr.toNat else top))).run s =
          .ok () s' :=
  execute_YTOPR_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State)
      (rs1_cap : Capability) (len : Nat),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (getCapLength rs1_cap).run s = .ok len s →
      (execute_YLENR rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (to_bits (l := Functions.xlen) (if len >b cap_max_addr then cap_max_addr else len))).run s =
        .ok () s' :=
  execute_YLENR_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (execute_YTAGR rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (if rs1_cap.tag then 1#64 else 0#64)).run s = .ok () s' :=
  execute_YTAGR_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (execute_YTYPER rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (if rs1_cap.sealed then 1#64 else 0#64)).run s = .ok () s' :=
  execute_YTYPER_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State)
      (rs1_cap : Capability) (perms : BitVec 64),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (getCapPermsLegalized rs1_cap).run s = .ok perms s →
      (execute_YPERMR rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd perms).run s = .ok () s' :=
  execute_YPERMR_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State)
      (rs1_cap : Capability) (m : PointerMode),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (getCapMode rs1_cap).run s = .ok m s →
      (execute_YMODER rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (zero_extend (m := 64) (pointer_mode_encdec_forwards m))).run s = .ok () s' :=
  execute_YMODER_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (execute_YHIR rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (capToMetadataBits rs1_cap)).run s = .ok () s' :=
  execute_YHIR_spec

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State) (rs1_cap rs2_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_YEQ rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      (wX_bits rd (if (rs1_cap == rs2_cap) then 1#64 else 0#64)).run s = .ok () s' :=
  execute_YEQ_spec

example :
    ∀ (rd rs1 : regidx) (s s' : State) (rs1_cap : Capability),
      (rY_bits rs1).run s = .ok rs1_cap s →
      (execute_YMV rd rs1).run s = .ok RETIRE_SUCCESS s' →
      (wY_bits rd rs1_cap).run s = .ok () s' ∧
      (rd ≠ .Regidx 0#5 → (rY_bits rd).run s' = .ok rs1_cap s') :=
  execute_YMV_spec

example :
    ∀ (rd rs2 : regidx) (s s' : State) (rs2_cap : Capability),
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_C_YMV rd rs2).run s = .ok RETIRE_SUCCESS s' →
      (wY_bits rd rs2_cap).run s = .ok () s' ∧
      (rd ≠ .Regidx 0#5 → (rY_bits rd).run s' = .ok rs2_cap s') :=
  execute_C_YMV_spec

example :
    ∀ (rd rs2 : regidx) (s s' : State) (rs2_cap : Capability),
      (rY_bits rs2).run s = .ok rs2_cap s →
      (execute_YSEALE rd rs2).run s = .ok RETIRE_SUCCESS s' →
      let cond := capIsSealed rs2_cap || (Functions.not sys_cheri_minimal_integrity_checks && capIsMalformed rs2_cap)
      let out := sealCap (clearTagIf rs2_cap cond)
      (wY_bits rd out).run s = .ok () s' ∧
      out.sealed = true ∧
      (out.tag = true ↔
        rs2_cap.tag = true ∧ capIsSealed rs2_cap = false ∧
        (sys_cheri_minimal_integrity_checks = true ∨ capIsMalformed rs2_cap = false)) :=
  execute_YSEALE_spec

example :
    ∀ (rd rs1 rs2 : regidx) (s s' : State) (lo hi : BitVec 64),
      (rX_bits rs1).run s = .ok lo s →
      (rX_bits rs2).run s = .ok hi s →
      (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' →
      let out := bitsToCap false (hi +++ lo)
      (wY_bits rd out).run s = .ok () s' ∧ out.tag = false :=
  execute_YHIW_untagged_spec

example :
    ∀ (mode : PointerMode) (s s' : State)
      (pcc pcc' : Capability) (curMode : PointerMode),
      s.regs.get? Register.PCC = some pcc →
      (getCapMode pcc).run s = .ok curMode s →
      (setCapMode pcc mode).run s = .ok pcc' s →
      (execute_YMODESW mode).run s = .ok RETIRE_SUCCESS s' →
      (curMode ≠ mode → (set_next_pcc pcc').run s = .ok () s') ∧
      (curMode = mode → s' = s) :=
  execute_YMODESW_spec

example :
    ∀ (s : State),
      AllRegsPresent s → StateCanonical s →
      (∀ rd rs1, ∃ s', (execute_YTYPER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YTOPR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YTAGR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YSS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs2, ∃ s', (execute_YSEALE rd rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YPERMR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YPERMC rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YMV rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs2, ∃ s', (execute_C_YMV rd rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YMODEW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ mode, ∃ s', (execute_YMODESW mode).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YMODER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YLENR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YHIW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YHIR rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YEQ rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 imm, ∃ s', (execute_YBNDSWI rd rs1 imm).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YBNDSW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YBNDSRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YBLD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YBASER rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1, ∃ s', (execute_YAMASK rd rs1).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YADDRW rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 imm, ∃ s', (execute_YADDI rd rs1 imm).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YADD rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') ∧
      (∀ rd rs1 rs2, ∃ s', (execute_YUNSEALS rd rs1 rs2).run s = .ok RETIRE_SUCCESS s' ∧ AllRegsPresent s' ∧ StateCanonical s') :=
  cheri_reg_insts_total

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      (s1 s2 : State) (fr : FetchResult) (s1' : State),
      CoreSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      (fetch ()).run s1 = .ok fr s1' →
      s1' = s1 ∧ (fetch ()).run s2 = .ok fr s2 :=
  fetch_nonInterf

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      (inst : instruction)
      (hvalid : ValidMemWidthInstr inst)
      (hload : ValidLoadWidthInstr inst),
      SafeNonInterf (CoreSandboxInv Auth SandboxPAddr s0) SecretPAddr (execute inst) :=
  execute_all_nonInterf

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      (step_no : Nat) (exit_wait : Bool) (s1 s2 : State) (b : Bool) (s1' : State),
      CoreSandboxInv Auth SandboxPAddr s0 s1 →
      LowEq SecretPAddr s1 s2 →
      (try_step step_no exit_wait).run s1 = .ok b s1' →
      ∃ s2', (try_step step_no exit_wait).run s2 = .ok b s2' ∧ LowEq SecretPAddr s1' s2' :=
  try_step_sandbox_confidentiality

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State},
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
        TryStepRun sched2 s1_exit s1' :=
  user_sandbox_confidentiality_until_exit

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      (hno_asr : AuthHasNoASR Auth)
      {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State},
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
        TryStepRun sched2 s1_exit s1' :=
  supervisor_sandbox_confidentiality_until_exit

example :
    ∀ {SandboxVAddr SandboxPAddr SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State}
      (ctx : ConfCtx SandboxVAddr SandboxPAddr SecretPAddr Auth s0)
      (calleeRel trapRel : State → State → Prop),
      UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      UserTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      LowEqRelProp SecretPAddr calleeRel →
      LowEqRelProp SecretPAddr trapRel →
      ∀ {evs : List HandlerEvent} {s1 s2 s1' : State},
        UserSandboxInv Auth SandboxPAddr s0 s1 →
        LowEq SecretPAddr s1 s2 →
        HandlerTrace Auth SandboxPAddr s0 calleeRel trapRel evs s1 s1' →
        UserSandboxInv Auth SandboxPAddr s0 s1' ∧
        ∃ s2', HandlerRun calleeRel trapRel evs s2 s2' ∧ LowEq SecretPAddr s1' s2' :=
  user_sandbox_confidentiality_with_handlers

example :
    ∀ {R SecretPAddr : BitVec 64 → Prop} {Auth : AuthoritySet} {s0 : State},
      Functions.plat_enable_dirty_update = false →
      TagRamContract → PlatformExterns →
      GranuleClosed R →
      (∀ p, (translationMode p).run s0 = .ok .Bare s0) →
      AuthBoundedToVAddr Auth R →
      AuthWriteBoundedToVAddr Auth R →
      AuthReadFetchBoundedToVAddr Auth R →
      DisjointPAddr R SecretPAddr →
      ExternNonInterf SecretPAddr →
      ∀ {sched : List (Nat × Bool × Bool)} {s1 s2 s1' : State},
        UserSandboxInv Auth R s0 s1 →
        LowEq SecretPAddr s1 s2 →
        TryStepRun sched s1 s1' →
        (UserSandboxInv Auth R s0 s1' ∧
          ∃ s2', TryStepRun sched s2 s2' ∧ LowEq SecretPAddr s1' s2') ∨
        ∃ sched1 sched2 s1_prev s1_exit s2_exit,
          sched = sched1 ++ sched2 ∧
          UserSandboxInv Auth R s0 s1_prev ∧
          (SentryEntryStateOn R Auth s1_prev s1_exit ∨
           TrapEntryStateOn R Auth s0 s1_exit) ∧
          TryStepRun sched1 s1 s1_exit ∧
          TryStepRun sched1 s2 s2_exit ∧
          LowEq SecretPAddr s1_exit s2_exit ∧
          TryStepRun sched2 s1_exit s1' :=
  user_sandbox_bare_confidentiality

example :
    ∀ {sys : TwoCompSystem} {s0 s s' : State} {cid : CompId}
      (ctx : MutualDistrustCtx sys s0),
      s0.regs.get? Register.debug_mode_active = some false →
      s0.regs.get? Register.true_cur_privilege = some .User →
      CtrlRegsEq s0 s → TlbSubset s0 s → MemTagsEqOutside sys.unionPAddr s0 s →
      TwoCompInv sys cid s →
      ∀ (step_no : Nat) (exit_wait b : Bool),
        (try_step step_no exit_wait).run s = .ok b s' →
        (TwoCompInv sys cid s' ∨
         SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s' ∨
         TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s s') ∧
        MemTagsEqOn (sys.comp cid.other).paddr s s' ∧
        RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s' ∧
        MemTagsEqOutside sys.unionPAddr s s' ∧
        TlbSubset s0 s' :=
  two_comp_step_isolation

example :
    ∀ {sys : TwoCompSystem} {s0 s1 s2 s1' : State} {cid : CompId}
      (ctx : MutualDistrustCtx sys s0),
      s0.regs.get? Register.debug_mode_active = some false →
      s0.regs.get? Register.true_cur_privilege = some .User →
      CtrlRegsEq s0 s1 → TlbSubset s0 s1 → MemTagsEqOutside sys.unionPAddr s0 s1 →
      TwoCompInv sys cid s1 →
      LowEq (sys.comp cid.other).paddr s1 s2 →
      ∀ (step_no : Nat) (exit_wait b : Bool),
        (try_step step_no exit_wait).run s1 = .ok b s1' →
        ∃ s2', (try_step step_no exit_wait).run s2 = .ok b s2' ∧
          LowEq (sys.comp cid.other).paddr s1' s2' :=
  two_comp_step_confidentiality

example :
    ∀ {sys : TwoCompSystem} {s0 s1 s2 s1' : State} {cid : CompId}
      {sched : List (Nat × Bool × Bool)}
      (ctx : MutualDistrustCtx sys s0),
      s0.regs.get? Register.debug_mode_active = some false →
      s0.regs.get? Register.true_cur_privilege = some .User →
      CtrlRegsEq s0 s1 → TlbSubset s0 s1 → MemTagsEqOutside sys.unionPAddr s0 s1 →
      TwoCompInv sys cid s1 →
      LowEq (sys.comp cid.other).paddr s1 s2 →
      TryStepRun sched s1 s1' →
      (TwoCompInv sys cid s1' ∧
       CtrlRegsEq s0 s1' ∧ TlbSubset s0 s1' ∧
       MemTagsEqOutside sys.unionPAddr s0 s1' ∧
       MemTagsEqOn (sys.comp cid.other).paddr s1 s1' ∧
       ∃ s2', TryStepRun sched s2 s2' ∧ LowEq (sys.comp cid.other).paddr s1' s2') ∨
      ∃ sched1 sched2 s1_prev s1_exit s2_exit,
        sched = sched1 ++ sched2 ∧
        CtrlRegsEq s0 s1_prev ∧ TlbSubset s0 s1_prev ∧
        MemTagsEqOutside sys.unionPAddr s0 s1_prev ∧
        TwoCompInv sys cid s1_prev ∧
        (SentryEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s1_prev s1_exit ∨
         TrapEntryStateOn (sys.comp cid).paddr (sys.comp cid).auth s1_prev s1_exit) ∧
        TryStepRun sched1 s1 s1_exit ∧
        TryStepRun sched1 s2 s2_exit ∧
        LowEq (sys.comp cid.other).paddr s1_exit s2_exit ∧
        MemTagsEqOn (sys.comp cid.other).paddr s1 s1_exit ∧
        RamCapsBoundedOn (sys.comp cid.other).paddr (sys.comp cid.other).auth s1_exit ∧
        MemTagsEqOutside sys.unionPAddr s0 s1_exit ∧
        TlbSubset s0 s1_exit ∧
        TryStepRun sched2 s1_exit s1' :=
  two_comp_phase_isolation_and_confidentiality

example :
    ∀ {sys : TwoCompSystem} {s0 s_a s_a_entry s_b_entry s_b_exit s_a_after : State}
      {schedA schedB : List (Nat × Bool × Bool)}
      (ctx : MutualDistrustCtx sys s0)
      (callRel retRel : State → State → Prop),
      SwitcherContract sys s0 .A .B callRel →
      SwitcherContract sys s0 .B .A retRel →
      s0.regs.get? Register.debug_mode_active = some false →
      s0.regs.get? Register.true_cur_privilege = some .User →
      CtrlRegsEq s0 s_a → TlbSubset s0 s_a → MemTagsEqOutside sys.unionPAddr s0 s_a →
      TwoCompInv sys .A s_a →
      PhaseToSentryExit sys .A schedA s_a s_a_entry →
      callRel s_a_entry s_b_entry →
      PhaseToSentryExit sys .B schedB s_b_entry s_b_exit →
      retRel s_b_exit s_a_after →
      TwoCompInv sys .A s_a_after ∧
      MemTagsEqOn sys.compA.paddr s_a_entry s_a_after ∧
      MemTagsEqOn sys.compB.paddr s_a s_a_entry ∧
      RamCapsBoundedOn sys.compA.paddr sys.compA.auth s_a_after ∧
      RamCapsBoundedOn sys.compB.paddr sys.compB.auth s_a_after ∧
      (∀ s_b_alt, LowEq sys.compA.paddr s_b_entry s_b_alt →
        ∃ s_b_exit_alt, TryStepRun schedB s_b_alt s_b_exit_alt ∧
          LowEq sys.compA.paddr s_b_exit s_b_exit_alt) :=
  two_comp_call_return_roundtrip

example :
    ∀ {sys : TwoCompSystem} {s0 s_a s_a_entry s_b_entry s_b_exit s_a_after : State}
      {schedA schedB : List (Nat × Bool × Bool)},
      Functions.plat_enable_dirty_update = false →
      TagRamContract → PlatformExterns →
      GranuleClosed sys.compA.paddr → GranuleClosed sys.compB.paddr →
      sys.compA.vaddr = sys.compA.paddr → sys.compB.vaddr = sys.compB.paddr →
      (∀ p, (translationMode p).run s0 = .ok .Bare s0) →
      AuthBoundedToVAddr sys.compA.auth sys.compA.vaddr →
      AuthWriteBoundedToVAddr sys.compA.auth sys.compA.vaddr →
      AuthReadFetchBoundedToVAddr sys.compA.auth sys.compA.vaddr →
      AuthBoundedToVAddr sys.compB.auth sys.compB.vaddr →
      AuthWriteBoundedToVAddr sys.compB.auth sys.compB.vaddr →
      AuthReadFetchBoundedToVAddr sys.compB.auth sys.compB.vaddr →
      ExternNonInterf sys.compA.paddr → ExternNonInterf sys.compB.paddr →
      ∀ (callRel retRel : State → State → Prop),
        SwitcherContract sys s0 .A .B callRel →
        SwitcherContract sys s0 .B .A retRel →
        s0.regs.get? Register.debug_mode_active = some false →
        s0.regs.get? Register.true_cur_privilege = some .User →
        CtrlRegsEq s0 s_a → TlbSubset s0 s_a → MemTagsEqOutside sys.unionPAddr s0 s_a →
        TwoCompInv sys .A s_a →
        PhaseToSentryExit sys .A schedA s_a s_a_entry →
        callRel s_a_entry s_b_entry →
        PhaseToSentryExit sys .B schedB s_b_entry s_b_exit →
        retRel s_b_exit s_a_after →
        TwoCompInv sys .A s_a_after ∧
        MemTagsEqOn sys.compA.paddr s_a_entry s_a_after ∧
        MemTagsEqOn sys.compB.paddr s_a s_a_entry ∧
        RamCapsBoundedOn sys.compA.paddr sys.compA.auth s_a_after ∧
        RamCapsBoundedOn sys.compB.paddr sys.compB.auth s_a_after ∧
        (∀ s_b_alt, LowEq sys.compA.paddr s_b_entry s_b_alt →
          ∃ s_b_exit_alt, TryStepRun schedB s_b_alt s_b_exit_alt ∧
            LowEq sys.compA.paddr s_b_exit s_b_exit_alt) :=
  two_comp_bare_call_return_roundtrip

example :
    ∀ {sys : TwoCompSystem} {s0 s s' : State} {cid cid_end : CompId}
      {evs : List MutualEvent}
      (ctx : MutualDistrustCtx sys s0)
      (callRel : CompId → CompId → State → State → Prop)
      (trapRel : CompId → State → State → Prop),
      (∀ c, SwitcherContract sys s0 c c.other (callRel c c.other)) →
      (∀ c, MutualTrapContract sys s0 c (trapRel c)) →
      s0.regs.get? Register.debug_mode_active = some false →
      s0.regs.get? Register.true_cur_privilege = some .User →
      CtrlRegsEq s0 s → TlbSubset s0 s → MemTagsEqOutside sys.unionPAddr s0 s →
      TwoCompInv sys cid s →
      MutualDistrustTrace sys callRel trapRel cid cid_end evs s s' →
      TwoCompInv sys cid_end s' ∧
      CtrlRegsEq s0 s' ∧ TlbSubset s0 s' ∧
      MemTagsEqOutside sys.unionPAddr s0 s' ∧
      RamCapsBoundedOn sys.compA.paddr sys.compA.auth s' ∧
      RamCapsBoundedOn sys.compB.paddr sys.compB.auth s' :=
  two_comp_mutual_integrity_trace

example :
    ∀ {sys : TwoCompSystem} {SecretPAddr : BitVec 64 → Prop}
      {s0 s1 s2 s1' : State} {cid cid_end : CompId} {evs : List MutualEvent}
      (ctx : MutualDistrustCtx sys s0),
      DisjointPAddr sys.compA.paddr SecretPAddr →
      DisjointPAddr sys.compB.paddr SecretPAddr →
      PtTreeProtected SecretPAddr s0 →
      ExternNonInterf SecretPAddr →
      ∀ (callRel : CompId → CompId → State → State → Prop)
        (trapRel : CompId → State → State → Prop),
        (∀ c, SwitcherContract sys s0 c c.other (callRel c c.other)) →
        (∀ c, MutualTrapContract sys s0 c (trapRel c)) →
        (∀ c, LowEqRelProp SecretPAddr (callRel c c.other)) →
        (∀ c, LowEqRelProp SecretPAddr (trapRel c)) →
        s0.regs.get? Register.debug_mode_active = some false →
        s0.regs.get? Register.true_cur_privilege = some .User →
        CtrlRegsEq s0 s1 → TlbSubset s0 s1 → MemTagsEqOutside sys.unionPAddr s0 s1 →
        TwoCompInv sys cid s1 →
        LowEq SecretPAddr s1 s2 →
        MutualDistrustTrace sys callRel trapRel cid cid_end evs s1 s1' →
        TwoCompInv sys cid_end s1' ∧
        ∃ s2', MutualDistrustRun callRel trapRel cid evs s2 s2' ∧
          LowEq SecretPAddr s1' s2' :=
  two_comp_multi_round_confidentiality

example :
    ∀ {sys : TwoCompSystem} {s0 : State} {src dst : CompId},
      TagRamContract →
      GranuleClosed (sys.comp src.other).paddr →
      SwitcherContract sys s0 src dst (RegClearingSwitch sys dst) :=
  regClearingSwitch_satisfies_contract

example :
    ∀ (SecretPAddr : BitVec 64 → Prop),
      TagRamContract →
      ∀ (clearFn : ∀ r : Register, RegisterType r → RegisterType r),
        LowEqRelProp SecretPAddr (DetRegClearingSwitch clearFn) :=
  detRegClearingSwitch_lowEq

end StatementPinning

end CheriProofs.Tests.AxiomsAndStatements
