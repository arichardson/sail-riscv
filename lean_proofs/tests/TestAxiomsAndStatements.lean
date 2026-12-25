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
  ``execute_all_user_step_monotonicity,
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
  ``read_ylen_csr_mepc_spec
]

private def forbiddenSailExterns : List Name := [
  `sys_pmp_count_ok,
  `sys_pmp_grain_ok,
  `LeanRV64D.Functions.sys_pmp_count_ok,
  `LeanRV64D.Functions.sys_pmp_grain_ok
]

private def isBvDecideAxiom (n : Name) : Bool :=
  match n with
  | .str (.str (.str _ "_native") "bv_decide") s =>
    s.startsWith "ax_" && (s.drop 3).all (fun c => c.isDigit || c == '_')
  | _ => false

private def isAllowedDependency (env : Environment) (n : Name) : MetaM (Except String Unit) := do
  if n == ``propext || n == ``Classical.choice || n == ``Quot.sound then
    return .ok ()
  if isBvDecideAxiom n then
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
  for thm in headlineTheorems do
    let deps ← liftCoreM (Lean.collectAxioms thm)
    let mut bad : Array String := #[]
    for dep in deps do
      let res ← liftTermElabM <| MetaM.run' <| isAllowedDependency env dep
      match res with
      | .ok () => pure ()
      | .error msg => bad := bad.push msg
    if !bad.isEmpty then
      throwError "Trust-boundary check failed for `{thm}`:\n  {String.intercalate "\n  " bad.toList}"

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
        permsMalformed c = false ∧ boundsMalformed c = false) :=
  cheri_no_tagged_malformed_or_reserved_without_mem_fault

example :
    ∀ (Auth : AuthoritySet) (s0 : State)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hno_asr : AuthHasNoASR Auth)
      (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
      (instr : instruction) (s : State) (res : ExecutionResult) (s' : State),
      ReadableTidcBounded Auth s →
      FullUnprivInv Auth s0 s → PccTagged s →
      (execute instr).run s = .ok res s' →
      FullUnprivInv Auth s0 s' :=
  execute_all_monotonicity

example :
    ∀ (Auth : AuthoritySet) (s0 : State)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hno_asr : AuthHasNoASR Auth)
      (hsentry : ∀ c, Auth.holds c → Auth.holds (unsealCap c))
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
      (hnp : isPrivInstr instr = false)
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

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      UserSandboxInv Auth SandboxPAddr s0 s' ∨
      SentryEntryStateOn SandboxPAddr Auth s s' ∨
      TrapEntryStateOn SandboxPAddr Auth s0 s' :=
  try_step_user_sandbox_trichotomy

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      s'.regs.get? Register.utidc = s.regs.get? Register.utidc :=
  try_step_user_no_asr_preserves_utidc

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr),
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_exit,
          UserSandboxInv Auth SandboxPAddr s0 s_prev ∧
          (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
           TrapEntryStateOn SandboxPAddr Auth s0 s_exit) ∧
          TryStepTrace s_exit s' :=
  try_step_user_trace_until_exit

example :
    ∀ (R : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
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
  user_sandbox_bare_trace_until_exit

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
      (calleeRel trapRel : State → State → Prop),
      UserSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      UserTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      UserSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        UserSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        UserSandboxInv Auth SandboxPAddr s0 s' :=
  user_sandbox_isolation_trace

example :
    ∀ (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      UserSandboxInv Auth SandboxPAddr s0 s →
      RamGlobalOn SharedPAddr s →
      (try_step step_no exit_wait).run s = .ok b s' →
      RamGlobalOn SharedPAddr s' :=
  try_step_user_preserves_ramGlobalOn

example :
    ∀ (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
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
  user_sandbox_local_non_leakage

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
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
  user_sandbox_no_SL_ram_global

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      SupervisorSandboxInv Auth SandboxPAddr s0 s →
      (try_step step_no exit_wait).run s = .ok b s' →
      SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
      SentryEntryStateOn SandboxPAddr Auth s s' ∨
      (TrapEntryStateOn SandboxPAddr Auth s0 s' ∧ s'.regs.get? Register.utidc = s.regs.get? Register.utidc) :=
  try_step_supervisor_sandbox_trichotomy

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr),
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        TryStepTrace s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' ∨
        ∃ s_prev s_exit,
          SupervisorSandboxInv Auth SandboxPAddr s0 s_prev ∧
          (SentryEntryStateOn SandboxPAddr Auth s_prev s_exit ∨
           (TrapEntryStateOn SandboxPAddr Auth s0 s_exit ∧ s_exit.regs.get? Register.utidc = s_prev.regs.get? Register.utidc)) ∧
          TryStepTrace s_exit s' :=
  try_step_supervisor_trace_until_exit

example :
    ∀ (R : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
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
  supervisor_sandbox_bare_trace_until_exit

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
      (calleeRel trapRel : State → State → Prop),
      SupervisorSentryCalleeContract Auth SandboxPAddr s0 calleeRel →
      SupervisorTrapHandlerContract Auth SandboxPAddr s0 trapRel →
      SupervisorSandboxInv Auth SandboxPAddr s0 s0 →
      ∀ {s' : State},
        SupervisorSandboxTrace Auth SandboxPAddr s0 calleeRel trapRel s0 s' →
        SupervisorSandboxInv Auth SandboxPAddr s0 s' :=
  supervisor_sandbox_isolation_trace

example :
    ∀ (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hnoSL : AuthHasNoSLOn Auth SharedVAddr)
      (step_no : Nat) (exit_wait : Bool) (s : State) (b : Bool) (s' : State),
      SupervisorSandboxInv Auth SandboxPAddr s0 s →
      RamGlobalOn SharedPAddr s →
      (try_step step_no exit_wait).run s = .ok b s' →
      RamGlobalOn SharedPAddr s' :=
  try_step_supervisor_preserves_ramGlobalOn

example :
    ∀ (SandboxVAddr SandboxPAddr SharedVAddr SharedPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hshared : InitialSharedVmemSafe SharedVAddr SharedPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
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
  supervisor_sandbox_local_non_leakage

example :
    ∀ (SandboxVAddr SandboxPAddr : BitVec 64 → Prop)
      (Auth : AuthoritySet) (s0 : State)
      (hdu : Functions.plat_enable_dirty_update = false)
      (htag : TagRamContract) (hplat : PlatformExterns)
      (hgran : GranuleClosed SandboxPAddr)
      (hno_asr : AuthHasNoASR Auth)
      (hvmem : InitialVmemSafe SandboxVAddr SandboxPAddr s0)
      (hva_bound : AuthBoundedToVAddr Auth SandboxVAddr)
      (hwrite_bound : AuthWriteBoundedToVAddr Auth SandboxVAddr)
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
  supervisor_sandbox_no_SL_ram_global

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
    capWellFormed c' ∧
    capLeq c' raw ∧
    (raw.sealed = true → al ≠ raw.address → c'.tag = false) ∧
    (raw.tag = true → capWellFormed raw → (∃ b t, capBounds raw = some (b, t)) →
      al = raw.address → c' = raw) :=
  ⟨h.addr_aligned, h.bit0_zero, h.ialign32_low_zero, h.wellFormed,
   h.authority_le, h.sealed_cleared, h.unchanged_identity⟩

end StatementPinning

end CheriProofs.Tests.AxiomsAndStatements
