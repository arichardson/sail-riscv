import Lean
import CheriProofs.SailAuto
import CheriProofs.CtrlEffect

/-!
# Fast-Path Effect Automation (`NonCapAuto`)

Syntax-directed, zero-backtracking `MetaM` proof-term builder for `NonCapRel` /
`NonCapRelME` (`noncap_auto`, `@[noncap_rule]`, `derive_noncap`, `derive_noncap_execute`)
and `PureCtrlRel` / `PureCtrlRelME` (`pure_ctrl_auto`, `@[pure_ctrl_rule]`,
`derive_pure_ctrl`).

## Design

1. **Zero pure unfolding**: arguments to `pure`, `wX_bits`, `writeReg`, arithmetic, softfloat,
   crypto, and vector lane calculations are never traversed or unfolded.
2. **Linear join-point sharing**: `do`-block join points (`let __do_jp := fun ... => <SailM>`)
   are proved once and bound with a local `let` in the proof term so proof size stays linear
   in the AST size.
3. **Direct `casesOn` proof synthesis**: pattern matches (`match`, `casesOn`, `ite`, `dite`, `cond`)
   construct a `T.casesOn` proof term over an abstracted relational motive with zero tactic
   backtracking.
4. **Bottom-up memoization**: `@[noncap_rule]` / `derive_noncap` and `@[pure_ctrl_rule]` /
   `derive_pure_ctrl` register proved theorems in persistent environment extensions so shared
   helpers are proved once and reused in O(1).
5. **Fail-closed safety guard**: capability-register and tagged-memory writers (`wX_full`, `wY`,
   `wY_bits`, `write_ram`, `write_tag_bool`, `write_ylen_csr*`, `handle_csr_op`, `execute_MRET`,
   `execute_SRET`, etc.) are explicitly blacklisted, and `writeReg` refuses any register not
   definitionally satisfying the mode's writability guard (`isCapOrModeReg r = false` for `noncap_auto`,
   `isProtectedReg r = false` for `pure_ctrl_auto`).
-/

namespace CheriProofs

open Lean Meta Elab Tactic Command
open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1

/-! ### 1. Persistent `@[noncap_rule]` & `@[pure_ctrl_rule]` Rule Tables -/

namespace NonCapAuto

/-- Proof target mode shared by `noncap_auto` and `pure_ctrl_auto`. -/
private inductive RelMode
  | nonCap
  | pureCtrl
  | vmemCtrl
  deriving BEq

private def RelMode.isCtrl (m : RelMode) : Bool :=
  m == .pureCtrl || m == .vmemCtrl

private def relPrefix (mode : RelMode) (isME : Bool) : Name :=
  match mode, isME with
  | .nonCap, false => ``NonCapRel
  | .nonCap, true => ``NonCapRelME
  | .pureCtrl, false => ``PureCtrlRel
  | .pureCtrl, true => ``PureCtrlRelME
  | .vmemCtrl, false => ``VmemCtrlRel
  | .vmemCtrl, true => ``VmemCtrlRelME

private def relName (mode : RelMode) (isME : Bool) (suffix : String) : Name :=
  (relPrefix mode isME).str suffix

/-- Shared built-in rules from `MemorySubsystem`, `CapOps`, and `Basic`. -/
private def commonBuiltinRules : List (Name × Name) := [
  (``LeanRV64D.Functions.cur_privilege, ``stateEq_cur_privilege),
  (``LeanRV64D.Functions.currentlyEnabled, ``stateEq_currentlyEnabled),
  (``LeanRV64D.Functions.virtual_memory_supported, ``stateEq_virtual_memory_supported),
  (``LeanRV64D.Functions.reg_name_forwards, ``stateEq_reg_name_forwards),
  (``LeanRV64D.Functions.feature_enabled_for_priv, ``stateEq_feature_enabled_for_priv),
  (``LeanRV64D.Functions.cheri_registers_enabled, ``stateEq_cheri_registers_enabled),
  (``LeanRV64D.Functions.effective_cheri_mode, ``stateEq_effective_cheri_mode),
  (``LeanRV64D.Functions.rX_full, ``stateEq_rX_full),
  (``LeanRV64D.Functions.rX_bits, ``stateEq_rX_bits),
  (``LeanRV64D.Functions.rY_bits, ``stateEq_rY_bits),
  (``LeanRV64D.Functions.effectivePrivilege, ``stateEq_effectivePrivilege),
  (``LeanRV64D.Functions.phys_access_check, ``stateEq_phys_access_check),
  (``LeanRV64D.Functions.within_mmio_writable, ``stateEq_within_mmio_writable),
  (``LeanRV64D.Functions.within_mmio_readable, ``stateEq_within_mmio_readable),
  (``LeanRV64D.Functions.within_clint, ``stateEq_within_clint),
  (``LeanRV64D.Functions.write_kind_of_flags, ``stateEq_write_kind_of_flags),
  (``LeanRV64D.Functions.ext_data_get_addr, ``stateEq_ext_data_get_addr),
  (``LeanRV64D.Functions.xreg_write_callback, ``stateEq_xreg_write_callback),
  (``LeanRV64D.Functions.get_cheri_mode_cap_addr, ``stateEq_get_cheri_mode_cap_addr),
  (``LeanRV64D.Functions.pmpCheck, ``stateEq_pmpCheck),
  (``LeanRV64D.Functions.pmaCheck, ``stateEq_pmaCheck),
  (``LeanRV64D.Functions.mmio_read, ``stateEq_mmio_read),
  (``LeanRV64D.Functions.canR, ``pureSail_canR),
  (``LeanRV64D.Functions.canW, ``pureSail_canW),
  (``LeanRV64D.Functions.canX, ``pureSail_canX),
  (``LeanRV64D.Functions.canASR, ``pureSail_canASR),
  (``LeanRV64D.Functions.canC, ``pureSail_canC),
  (``LeanRV64D.Functions.getCapBounds, ``pureSail_getCapBounds),
  (``LeanRV64D.Functions.inCapBounds, ``pureSail_inCapBounds),
  (``LeanRV64D.Functions.capBoundsInfinite, ``pureSail_capBoundsInfinite)
]

/-- Built-in pre-proved rules for `noncap_auto`. -/
private def builtinRules : Std.HashMap Name Name :=
  Std.HashMap.ofList <| commonBuiltinRules ++ [
    (``LeanRV64D.Functions.translateAddr, ``nonCapRel_translateAddr),
    (``LeanRV64D.Functions.mmio_write, ``capState_mmio_write)
  ]

/-- Built-in pre-proved rules for `pure_ctrl_auto`. -/
private def builtinPureCtrlRules : Std.HashMap Name Name :=
  Std.HashMap.ofList <| commonBuiltinRules ++ [
    (``LeanRV64D.Functions.mmio_write, ``pureCtrlRel_mmio_write),
    (``LeanRV64D.Functions.dirty_fd_context, ``pureCtrlRel_dirty_fd_context),
    (``LeanRV64D.Functions.dirty_v_context, ``pureCtrlRel_dirty_v_context)
  ]

/-- Maps a Sail function name to a proved theorem concluding `NonCapRel` / `StateEq` / `PreservesCapState` / `PureSail`. -/
initialize nonCapExt : SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries =>
      entries.foldl (init := {}) fun acc arr =>
        arr.foldl (init := acc) fun m (k, v) => m.insert k v
    addEntryFn := fun m (k, v) => m.insert k v
  }

/-- Maps a Sail function name to a proved theorem concluding `PureCtrlRel` / `StateEq` / `PureSail`. -/
initialize pureCtrlExt : SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries =>
      entries.foldl (init := {}) fun acc arr =>
        arr.foldl (init := acc) fun m (k, v) => m.insert k v
    addEntryFn := fun m (k, v) => m.insert k v
  }

/-- Maps a Sail function name to a proved theorem concluding `VmemCtrlRel` / `PureCtrlRel` / `StateEq` / `PureSail`. -/
initialize vmemCtrlExt : SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries =>
      entries.foldl (init := {}) fun acc arr =>
        arr.foldl (init := acc) fun m (k, v) => m.insert k v
    addEntryFn := fun m (k, v) => m.insert k v
  }

/-- Extract the head Sail function name from a theorem concluding `NonCapRel[ME]` / `PureCtrlRel[ME]` /
    `VmemCtrlRel[ME]` / `StateEq` / `PreservesCapState` / `PureSail`. -/
private def extractRuleKeyFor (mode : RelMode) (thmType : Expr) : MetaM Name := do
  forallTelescope thmType fun _ body => do
    let fn := body.getAppFn
    let args := body.getAppArgs
    let tag := match mode with
      | .nonCap => "noncap_rule"
      | .pureCtrl => "pure_ctrl_rule"
      | .vmemCtrl => "vmem_ctrl_rule"
    let some c := fn.constName? | throwError "{tag}: conclusion head is not a constant: {body}"
    let target ←
      match mode with
      | .nonCap =>
        if c == ``NonCapRel || c == ``StateEq || c == ``PreservesCapState || c == ``PureSail then
          if h : args.size ≥ 2 then pure args[1] else throwError "{tag}: malformed {body}"
        else if c == ``NonCapRelME then
          if h : args.size ≥ 3 then pure args[2] else throwError "{tag}: malformed {body}"
        else
          throwError "{tag}: unsupported conclusion predicate `{c}` in {body}"
      | .pureCtrl =>
        if c == ``PureCtrlRel || c == ``StateEq || c == ``PureSail then
          if h : args.size ≥ 2 then pure args[1] else throwError "{tag}: malformed {body}"
        else if c == ``PureCtrlRelME then
          if h : args.size ≥ 3 then pure args[2] else throwError "{tag}: malformed {body}"
        else
          throwError "{tag}: unsupported conclusion predicate `{c}` in {body}"
      | .vmemCtrl =>
        if c == ``VmemCtrlRel then
          if h : args.size ≥ 4 then pure args[3] else throwError "{tag}: malformed {body}"
        else if c == ``VmemCtrlRelME then
          if h : args.size ≥ 5 then pure args[4] else throwError "{tag}: malformed {body}"
        else if c == ``PureCtrlRel || c == ``StateEq || c == ``PureSail then
          if h : args.size ≥ 2 then pure args[1] else throwError "{tag}: malformed {body}"
        else if c == ``PureCtrlRelME then
          if h : args.size ≥ 3 then pure args[2] else throwError "{tag}: malformed {body}"
        else
          throwError "{tag}: unsupported conclusion predicate `{c}` in {body}"
    let some sailFn := target.consumeMData.getAppFn.constName?
      | throwError "{tag}: target expression head is not a constant: {target}"
    return sailFn

initialize registerBuiltinAttribute {
  name := `noncap_rule
  descr := "Register a NonCapRel/StateEq/PreservesCapState/PureSail theorem for NonCapAuto"
  add := fun declName _ _ => do
    let info ← getConstInfo declName
    let key ← MetaM.run' (extractRuleKeyFor .nonCap info.type)
    modifyEnv fun env => nonCapExt.addEntry env (key, declName)
}

initialize registerBuiltinAttribute {
  name := `pure_ctrl_rule
  descr := "Register a PureCtrlRel/StateEq/PureSail theorem for NonCapAuto"
  add := fun declName _ _ => do
    let info ← getConstInfo declName
    let key ← MetaM.run' (extractRuleKeyFor .pureCtrl info.type)
    modifyEnv fun env => pureCtrlExt.addEntry env (key, declName)
}

initialize registerBuiltinAttribute {
  name := `vmem_ctrl_rule
  descr := "Register a VmemCtrlRel/PureCtrlRel/StateEq/PureSail theorem for NonCapAuto"
  add := fun declName _ _ => do
    let info ← getConstInfo declName
    let key ← MetaM.run' (extractRuleKeyFor .vmemCtrl info.type)
    modifyEnv fun env => vmemCtrlExt.addEntry env (key, declName)
}

/-- Capability-sensitive functions that `NonCapAuto` must NEVER unfold automatically. -/
private def forbiddenFns : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``LeanRV64D.Functions.wX_full,
    ``LeanRV64D.Functions.wY,
    ``LeanRV64D.Functions.wY_bits,
    ``LeanRV64D.Functions.write_ram,
    ``_root_.write_tag_bool,
    ``LeanRV64D.Functions.mem_write_cap,
    ``LeanRV64D.Functions.write_ylen_csr,
    ``LeanRV64D.Functions.write_ylen_csr_with_xlen,
    ``LeanRV64D.Functions.set_utidc,
    ``LeanRV64D.Functions.handle_csr_op,
    ``LeanRV64D.Functions.execute_MRET,
    ``LeanRV64D.Functions.execute_SRET,
    ``LeanRV64D.Functions.execute_LoadCapImm,
    ``LeanRV64D.Functions.execute_StoreCapImm,
    ``LeanRV64D.Functions.execute_AMOSwapCap,
    ``LeanRV64D.Functions.execute_LoadResCap,
    ``LeanRV64D.Functions.execute_StoreCondCap
  ]

/-- Control-, TLB-, RAM-, and capability-sensitive functions refused by `pure_ctrl_auto`. -/
private def ctrlForbiddenFns : Std.HashSet Name :=
  forbiddenFns.insertMany [
    ``LeanRV64D.Functions.vmem_write,
    ``LeanRV64D.Functions.vmem_write_addr,
    ``LeanRV64D.Functions.mem_write_value,
    ``LeanRV64D.Functions.mem_write_value_priv,
    ``LeanRV64D.Functions.mem_write_value_meta,
    ``LeanRV64D.Functions.mem_write_value_priv_meta,
    ``LeanRV64D.Functions.mem_write_value_amo,
    ``LeanRV64D.Functions.write_pte,
    ``LeanRV64D.Functions.flush_TLB,
    ``LeanRV64D.Functions.write_TLB,
    ``LeanRV64D.Functions.add_to_TLB,
    ``LeanRV64D.Functions.reset_TLB,
    ``LeanRV64D.Functions.pmpWriteCfgReg,
    ``LeanRV64D.Functions.pmpWriteAddrReg,
    ``LeanRV64D.Functions.set_menvcfg,
    ``LeanRV64D.Functions.set_senvcfg,
    ``LeanRV64D.Functions.set_xstatus,
    ``LeanRV64D.Functions.execute_SFENCE_VMA,
    ``LeanRV64D.Functions.execute_SINVAL_VMA,
    ``LeanRV64D.Functions.execute_STORE,
    ``LeanRV64D.Functions.execute_STORE_FP,
    ``LeanRV64D.Functions.execute_STORECON,
    ``LeanRV64D.Functions.execute_AMO,
    ``LeanRV64D.Functions.execute_ZICBOZ,
    ``LeanRV64D.Functions.execute_VSSEGTYPE,
    ``LeanRV64D.Functions.execute_VSSSEGTYPE,
    ``LeanRV64D.Functions.execute_VSUXSEGTYPE,
    ``LeanRV64D.Functions.execute_VSOXSEGTYPE,
    ``LeanRV64D.Functions.execute_VSRETYPE,
    ``LeanRV64D.Functions.execute_VMTYPE,
    ``LeanRV64D.Functions.execute_C_SW,
    ``LeanRV64D.Functions.execute_C_SD,
    ``LeanRV64D.Functions.execute_C_FSW,
    ``LeanRV64D.Functions.execute_C_FSD,
    ``LeanRV64D.Functions.execute_C_SWSP,
    ``LeanRV64D.Functions.execute_C_SDSP,
    ``LeanRV64D.Functions.execute_C_FSWSP,
    ``LeanRV64D.Functions.execute_C_FSDSP,
    ``LeanRV64D.Functions.execute_C_SB,
    ``LeanRV64D.Functions.execute_C_SH
  ]

/-- `pure_ctrl_auto` additionally refuses translating operations (`translateAddr`, `vmem_read`);
    use `vmem_ctrl_auto` for mode-independent translation-aware proofs. -/
private def pureCtrlForbiddenFns : Std.HashSet Name :=
  ctrlForbiddenFns.insertMany [
    ``LeanRV64D.Functions.translateAddr,
    ``LeanRV64D.Functions.vmem_read
  ]

/-! ### 3. Syntax-Directed Proof-Term Builder -/

private structure Ctx where
  htag : Expr
  hplat : Expr
  mode : RelMode := .nonCap
  vmemR : Option Expr := none
  vmemC : Option Expr := none
  /-- Local monadic bindings (`let __do_jp := ...`) mapped to `(arity, isME, meErrTy, proofFVar)`. -/
  localProofs : Std.HashMap FVarId (Nat × Bool × Option Expr × Expr) := {}
  unfoldDepth : Nat := 0
  /-- Current `ε` when `isME = true` (i.e. inside `SailME ε _`). -/
  meErrTy : Option Expr := none
  /-- When true (inside `derive_*`), automatically prove and cache `LeanRV64D.Functions.*`
      helpers into the active extension so every shared helper is proved at most once. -/
  autoCache : Bool := false
  failedCache : Option (IO.Ref (Std.HashSet Name)) := none
  inProgress : Std.HashSet Name := {}

export SailAuto (tryMeta extractExceptSumErr? classifyMonadicType unwrapLetFVar)

private def relModeTag : RelMode → String
  | .nonCap => "noncap_auto"
  | .pureCtrl => "pure_ctrl_auto"
  | .vmemCtrl => "vmem_ctrl_auto"

/-- Prove a `Nat` width-bound side-condition (`w ≤ 2^64 - 16`) via local hyps,
    `vlewidth_bytesnumber_bound`, `decide`, or `omega`. -/
private def proveWidthBound (mode : RelMode) (goalType : Expr) : MetaM Expr := do
  -- Fast path 1: direct local hypothesis match
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← isDefEq ldecl.type goalType then
        return ldecl.toExpr
  -- Fast path 2: extract any local `decide p = true` facts via `of_decide_eq_true`, then `decide`/`omega`
  let mvar ← mkFreshExprMVar goalType
  let mut goal := mvar.mvarId!
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      let ty := ldecl.type.consumeMData
      if ty.getAppFn.isConstOf ``Eq && ty.getAppArgs.size == 3 then
        let lhs := ty.getAppArgs[1]!.consumeMData
        let rhs := ty.getAppArgs[2]!.consumeMData
        if rhs.isConstOf ``Bool.true && lhs.getAppFn.isConstOf ``decide && lhs.getAppArgs.size == 2 then
          let p := lhs.getAppArgs[0]!
          let inst := lhs.getAppArgs[1]!
          let prf := mkAppN (mkConst ``of_decide_eq_true) #[p, inst, ldecl.toExpr]
          let (_, goal') ← (← goal.assert `hdec p prf).intro1P
          goal := goal'
  let tac ← `(tactic| first
    | exact vlewidth_bytesnumber_bound _
    | decide
    | (try simp only [LeanRV64D.Functions.xlen_bytes, LeanRV64D.Functions.flen_bytes,
                      LeanRV64D.Functions.plat_cache_block_size_exp,
                      beq_iff_eq, Bool.and_eq_true] at *
       try (have := vlewidth_bytesnumber_bound ‹vlewidth›)
       omega))
  let remaining ← (Elab.Tactic.run goal (Elab.Tactic.evalTactic tac)).run' {} {}
  if remaining.isEmpty then
    instantiateMVars mvar
  else
    throwError "{relModeTag mode}: failed to prove width bound:\n  {goalType}"

/-- Check if `m` is `sail_assert cond msg` (possibly wrapped in `liftM`). -/
private def matchSailAssert (e : Expr) (isME : Bool) : Option (Expr × Expr) :=
  let e := e.consumeMData
  let inner :=
    if isME then
      let fn := e.getAppFn
      let args := e.getAppArgs
      if fn.isConstOf ``liftM || fn.isConstOf ``MonadLiftT.monadLift || fn.isConstOf ``MonadLift.monadLift then
        if h : args.size > 0 then args[args.size - 1].consumeMData else e
      else if fn.isConstOf ``ExceptT.lift then
        if h : args.size > 0 then args[args.size - 1].consumeMData else e
      else e
    else e
  let fn := inner.getAppFn
  let args := inner.getAppArgs
  if fn.isConstOf ``LeanRV64D.sail_assert || fn.isConstOf ``PreSail.sail_assert then
    if h : args.size ≥ 2 then some (args[args.size - 2], args[args.size - 1]) else none
  else none

/-- Check if `m` is `get_sew_bytes ()` (possibly wrapped in `liftM`). -/
private def isGetSewBytes (e : Expr) (isME : Bool) : Bool :=
  let e := e.consumeMData
  let inner :=
    if isME then
      let fn := e.getAppFn
      let args := e.getAppArgs
      if fn.isConstOf ``liftM || fn.isConstOf ``MonadLiftT.monadLift || fn.isConstOf ``MonadLift.monadLift || fn.isConstOf ``ExceptT.lift then
        if h : args.size > 0 then args[args.size - 1].consumeMData else e
      else e
    else e
  inner.getAppFn.isConstOf ``LeanRV64D.Functions.get_sew_bytes

/-- Helper: construct `VmemContract R`. -/
private def mkVmemContractTy (rExpr : Expr) : MetaM Expr :=
  mkAppM ``VmemContract #[rExpr]

/-- Helper: construct `NonCapRel[ME] e`, `PureCtrlRel[ME] e`, or `VmemCtrlRel[ME] vc e`. -/
private def mkRelGoal (ctx : Ctx) (e : Expr) (isME : Bool) : MetaM Expr :=
  match ctx.vmemR, ctx.vmemC with
  | some rExpr, some vcExpr => mkAppM' (mkApp2 (mkConst (relPrefix ctx.mode isME)) rExpr vcExpr) #[e]
  | _, _ => mkAppM (relPrefix ctx.mode isME) #[e]

private def mkRelAppOpt (ctx : Ctx) (isME : Bool) (suffix : String) (args : Array (Option Expr)) : MetaM Expr :=
  match ctx.vmemR, ctx.vmemC with
  | some rExpr, some vcExpr => mkAppOptM (relName ctx.mode isME suffix) (#[some rExpr, some vcExpr] ++ args)
  | _, _ => mkAppOptM (relName ctx.mode isME suffix) args

private def mkRelApp (ctx : Ctx) (isME : Bool) (suffix : String) (args : Array Expr) : MetaM Expr :=
  match ctx.vmemR, ctx.vmemC with
  | some rExpr, some vcExpr => mkAppM' (mkApp2 (mkConst (relName ctx.mode isME suffix)) rExpr vcExpr) args
  | _, _ => mkAppM (relName ctx.mode isME suffix) args

private def mkRelAppN (ctx : Ctx) (isME : Bool) (suffix : String) (args : Array Expr) : Expr :=
  match ctx.vmemR, ctx.vmemC with
  | some rExpr, some vcExpr => mkAppN (mkConst (relName ctx.mode isME suffix)) (#[rExpr, vcExpr] ++ args)
  | _, _ => mkAppN (mkConst (relName ctx.mode isME suffix)) args

/-- Try applying a registered theorem `thmName` to prove `NonCapRel[ME]`, `PureCtrlRel[ME]`, or `VmemCtrlRel[ME]`. -/
private def tryApplyRule (thmName : Name) (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM (Option Expr) := do
  let info ← getConstInfo thmName
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let thmExpr := mkConst thmName lvls
  let thmType := info.instantiateTypeLevelParams lvls
  let (mvars, _, concl) ← forallMetaTelescope thmType
  let vmemCTy? ← match ctx.vmemR with
    | some rExpr => some <$> mkVmemContractTy rExpr
    | none => pure none
  -- Fill `TagRamContract`, `PlatformExterns`, `VmemRegions`, and `VmemContract R` arguments eagerly
  for mv in mvars do
    let mvTy ← inferType mv
    if mvTy.isConstOf ``TagRamContract then
      let _ ← isDefEq mv ctx.htag
    else if mvTy.isConstOf ``PlatformExterns then
      let _ ← isDefEq mv ctx.hplat
    else if let some rExpr := ctx.vmemR then
      if mvTy.isConstOf ``VmemRegions then
        let _ ← isDefEq mv rExpr
      else if let (some vcTy, some vcExpr) := (vmemCTy?, ctx.vmemC) then
        if ← isDefEq mvTy vcTy then
          let _ ← isDefEq mv vcExpr
  let conclFn := concl.getAppFn
  let conclArgs := concl.getAppArgs
  let some predName := conclFn.constName? | return none
  let (expectedTarget, wrapper) ←
    match ctx.mode with
    | .nonCap =>
      if isME && predName == ``NonCapRelME then
        if h : conclArgs.size ≥ 3 then pure (conclArgs[2], fun p => pure p) else return none
      else if !isME && predName == ``NonCapRel then
        if h : conclArgs.size ≥ 2 then pure (conclArgs[1], fun p => pure p) else return none
      else if !isME && predName == ``StateEq then
        if h : conclArgs.size ≥ 2 then pure (conclArgs[1], fun p => mkAppM ``StateEq.toNonCapRel #[p]) else return none
      else if !isME && predName == ``PreservesCapState then
        if h : conclArgs.size ≥ 2 then pure (conclArgs[1], fun p => mkAppM ``PreservesCapState.toNonCapRel #[p]) else return none
      else if !isME && predName == ``PureSail then
        if h : conclArgs.size ≥ 2 then
          pure (conclArgs[1], fun p => do
            let se ← mkAppM ``PureSail.toStateEq #[p]
            mkAppM ``StateEq.toNonCapRel #[se])
        else return none
      else return none
    | .pureCtrl =>
      if isME && predName == ``PureCtrlRelME then
        if h : conclArgs.size ≥ 3 then pure (conclArgs[2], fun p => pure p) else return none
      else if !isME && predName == ``PureCtrlRel then
        if h : conclArgs.size ≥ 2 then pure (conclArgs[1], fun p => pure p) else return none
      else if !isME && predName == ``StateEq then
        if h : conclArgs.size ≥ 2 then pure (conclArgs[1], fun p => mkAppM ``StateEq.toPureCtrlRel #[p]) else return none
      else if !isME && predName == ``PureSail then
        if h : conclArgs.size ≥ 2 then
          pure (conclArgs[1], fun p => do
            let se ← mkAppM ``PureSail.toStateEq #[p]
            mkAppM ``StateEq.toPureCtrlRel #[se])
        else return none
      else return none
    | .vmemCtrl =>
      let some rExpr := ctx.vmemR | return none
      let some vcExpr := ctx.vmemC | return none
      if isME && predName == ``VmemCtrlRelME then
        if h : conclArgs.size ≥ 5 then pure (conclArgs[4], fun p => pure p) else return none
      else if !isME && predName == ``VmemCtrlRel then
        if h : conclArgs.size ≥ 4 then pure (conclArgs[3], fun p => pure p) else return none
      else if isME && predName == ``PureCtrlRelME then
        if h : conclArgs.size ≥ 3 then
          pure (conclArgs[2], fun p => mkAppOptM ``PureCtrlRelME.toVmemCtrlRelME #[some rExpr, some vcExpr, none, none, none, some p])
        else return none
      else if !isME && predName == ``PureCtrlRel then
        if h : conclArgs.size ≥ 2 then
          pure (conclArgs[1], fun p => mkAppOptM ``PureCtrlRel.toVmemCtrlRel #[some rExpr, some vcExpr, none, none, some p])
        else return none
      else if !isME && predName == ``StateEq then
        if h : conclArgs.size ≥ 2 then
          pure (conclArgs[1], fun p => mkAppOptM ``StateEq.toVmemCtrlRel #[some rExpr, some vcExpr, none, none, some p])
        else return none
      else if !isME && predName == ``PureSail then
        if h : conclArgs.size ≥ 2 then
          pure (conclArgs[1], fun p => do
            let se ← mkAppM ``PureSail.toStateEq #[p]
            mkAppOptM ``StateEq.toVmemCtrlRel #[some rExpr, some vcExpr, none, none, some se])
        else return none
      else return none
  if !(← isDefEq expectedTarget e) then
    return none
  -- Discharge any unassigned `Prop` side-conditions (e.g., `width ≤ 2^64 - 16`)
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy ← instantiateMVars (← inferType mv)
      if ← isProp mvTy then
        let prf ← proveWidthBound ctx.mode mvTy
        mv.mvarId!.assign prf
      else
        return none
  let rawProof ← instantiateMVars (mkAppN thmExpr mvars)
  let wrapped ← wrapper rawProof
  return some wrapped

/-- Helper: build the `Nat` expression `2 ^ 64 - 16`. -/
private def mkMaxWidthBound (w : Expr) : MetaM Expr := do
  let rhs ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64], mkNatLit 16]
  mkAppM ``LE.le #[w, rhs]

/-- Unpack nested `(a && b) = true` hypotheses into atomic `Bool` equalities. -/
partial def collectBoolTrueHyps (ty : Expr) (prf : Expr) (fuel : Nat := 6) : MetaM (Array (Expr × Expr)) := do
  let ty := ty.consumeMData
  let mut out := #[(ty, prf)]
  if fuel == 0 then return out
  if ty.getAppFn.isConstOf ``Eq && ty.getAppArgs.size == 3 then
    let aTy := ty.getAppArgs[0]!
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!.consumeMData
    if aTy.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
       lhs.getAppFn.isConstOf ``Bool.and && lhs.getAppArgs.size == 2 then
      let a := lhs.getAppArgs[0]!
      let b := lhs.getAppArgs[1]!
      if let some pair ← tryMeta (do
          let iffPrf ← mkAppM ``Bool.and_eq_true #[a, b]
          let conj ← mkAppM ``Eq.mp #[iffPrf, prf]
          let pL ← mkAppM ``And.left #[conj]
          let pR ← mkAppM ``And.right #[conj]
          pure (pL, pR)) then
        out := out ++ (← collectBoolTrueHyps (← mkEq a (mkConst ``Bool.true)) pair.1 (fuel - 1))
        out := out ++ (← collectBoolTrueHyps (← mkEq b (mkConst ``Bool.true)) pair.2 (fuel - 1))
  return out

/-- Discharge an unreachable branch (e.g. a YLEN CSR branch when `is_ylen_csr csr = false`,
    or a privileged/PMP CSR branch when `check_CSR_priv csr Privilege.User = true`) by combining
    local `x = lit`, `(x == lit) = true`, `(a && b) = true`, or `extractLsb csr 11 4 = top8`
    equalities with local `Bool` hypotheses. -/
private def tryLocalBoolContradiction? (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let mut eqCandidates : Array (Expr × Expr) := #[]
  for dEq in lctx do
    if !dEq.isImplementationDetail then
      eqCandidates := eqCandidates ++ (← collectBoolTrueHyps dEq.type dEq.toExpr)
  for (eqTy, rawEqPrf) in eqCandidates do
    let eqTy := eqTy.consumeMData
    if eqTy.getAppFn.isConstOf ``Eq && eqTy.getAppArgs.size == 3 then
      let aTy := eqTy.getAppArgs[0]!
      let lhs := eqTy.getAppArgs[1]!.consumeMData
      let rhs := eqTy.getAppArgs[2]!.consumeMData
      let extracted? : Option (Expr × Expr × Expr × Expr) ← do
        if aTy.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
           lhs.getAppFn.isConstOf ``BEq.beq && lhs.getAppArgs.size ≥ 4 then
          let bArgs := lhs.getAppArgs
          if let some eqP ← tryMeta (mkAppM ``eq_of_beq #[rawEqPrf]) then
            pure (some (bArgs[0]!, bArgs[2]!, bArgs[3]!, eqP))
          else pure none
        else
          pure (some (aTy, lhs, rhs, rawEqPrf))
      if let some (valTy, rawL, rawR, eqProof) := extracted? then
        let l' ← unwrapLetFVar rawL
        let r' ← unwrapLetFVar rawR
        -- Case A: `extractLsb fv 11 4 = top8` vs `check_CSR_priv fv Privilege.User = true`
        for (extSide, litSide, flipExt) in #[(l', r', false), (r', l', true)] do
          if extSide.getAppFn.isConstOf ``Sail.BitVec.extractLsb && extSide.getAppArgs.size == 4 && !litSide.hasFVar then
            let eArgs := extSide.getAppArgs
            let fvCand ← unwrapLetFVar eArgs[1]!
            let hiCand := eArgs[2]!.consumeMData
            let loCand := eArgs[3]!.consumeMData
            if fvCand.isFVar && (← isDefEq hiCand (mkNatLit 11)) && (← isDefEq loCand (mkNatLit 4)) then
              let fvId := fvCand.fvarId!
              for dBool in lctx do
                if !dBool.isImplementationDetail && dBool.type.containsFVar fvId then
                  let bTy := dBool.type.consumeMData
                  if bTy.getAppFn.isConstOf ``Eq && bTy.getAppArgs.size == 3 &&
                     bTy.getAppArgs[0]!.isConstOf ``Bool &&
                     bTy.getAppArgs[2]!.consumeMData.isConstOf ``Bool.true then
                    let bLhs := bTy.getAppArgs[1]!.consumeMData
                    if bLhs.getAppFn.isConstOf ``LeanRV64D.Functions.check_CSR_priv &&
                       bLhs.getAppArgs.size == 2 &&
                       bLhs.getAppArgs[1]!.consumeMData.isConstOf ``Privilege.User then
                      let eqPrf ← if flipExt then mkEqSymm eqProof else pure eqProof
                      let hneTy ← tryMeta do
                        let top2 ← mkAppM ``Sail.BitVec.extractLsb #[litSide, mkNatLit 5, mkNatLit 4]
                        let zero2 ← mkAppM ``BitVec.ofNat #[mkNatLit 2, mkNatLit 0]
                        mkAppM ``Ne #[top2, zero2]
                      if let some hneTy := hneTy then
                        if let some hnePrf ← tryMeta (mkDecideProof hneTy) then
                          if let some hFalse ← tryMeta do
                              let goalTy ← mkRelGoal ctx e isME
                              let bot ← mkAppOptM ``check_CSR_priv_user_of_extractLsb_11_4
                                #[some fvCand, some litSide, some eqPrf, some dBool.toExpr, some hnePrf]
                              mkAppOptM ``False.elim #[some goalTy, some bot] then
                            return some hFalse
        -- Case B: `fv = lit` vs `f fv = true/false`
        let pair? : Option (FVarId × Expr × Bool) :=
          if l'.isFVar && !r'.hasFVar then some (l'.fvarId!, r', false)
          else if r'.isFVar && !l'.hasFVar then some (r'.fvarId!, l', true)
          else none
        if let some (fvId, lit, flip) := pair? then
          for dBool in lctx do
            if !dBool.isImplementationDetail && dBool.type.containsFVar fvId then
              let bTy := dBool.type.consumeMData
              if bTy.getAppFn.isConstOf ``Eq && bTy.getAppArgs.size == 3 &&
                 bTy.getAppArgs[0]!.isConstOf ``Bool then
                let bLhs := bTy.getAppArgs[1]!
                let bRhs := bTy.getAppArgs[2]!.consumeMData
                let opposite? :=
                  if bRhs.isConstOf ``Bool.false then some (mkConst ``Bool.true)
                  else if bRhs.isConstOf ``Bool.true then some (mkConst ``Bool.false)
                  else none
                if let some opp := opposite? then
                  let fvExpr := mkFVar fvId
                  let substituted := bLhs.replaceFVar fvExpr lit
                  if ← isDefEq substituted opp then
                    let eqPrf ← if flip then mkEqSymm eqProof else pure eqProof
                    let motive ← mkLambdaFVars #[fvExpr] bTy
                    let hSubst ← mkAppOptM ``Eq.ndrec #[some valTy, some fvExpr, some motive, some dBool.toExpr, some lit, some eqPrf]
                    let goalTy ← mkRelGoal ctx e isME
                    let hFalse ←
                      if bRhs.isConstOf ``Bool.false then
                        mkAppOptM ``Bool.noConfusion #[some goalTy, some (mkConst ``Bool.true), some (mkConst ``Bool.false), some hSubst]
                      else
                        mkAppOptM ``Bool.noConfusion #[some goalTy, some (mkConst ``Bool.false), some (mkConst ``Bool.true), some hSubst]
                    return some hFalse
  return none

/-- Syntax-directed proof-term builder for `NonCapRel e` (`isME = false`) or `NonCapRelME e` (`isME = true`). -/
partial def proveNonCap (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM Expr := do
  let e := e.consumeMData
  -- 1. Let-expressions: preserve pure lets, prove & share monadic lets / join points once!
  if let .letE n t v b _ := e then
    match ← classifyMonadicType t with
    | none =>
      return ← withLetDecl n t v fun x => do
        let p ← proveNonCap (b.instantiate1 x) isME ctx
        mkLetFVars #[x] p
    | some (arity, valIsME, valErrTy) =>
      return ← SailAuto.mkJoinPointProof e n t v b arity valIsME valErrTy
        (match ctx.mode with | .vmemCtrl => "_vc" | .pureCtrl => "_pc" | .nonCap => "_nc")
        isME ctx.meErrTy ctx.localProofs
        (fun target targetME => mkRelGoal ctx target targetME)
        (fun body bodyME lp errTy => proveNonCap body bodyME { ctx with localProofs := lp, meErrTy := errTy })
  -- 2. Lambda redexes and `let`-headed applications (`(let x := v; b) args`)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    return ← proveNonCap e.headBeta isME ctx
  if let .letE n t v b _ := fn then
    return ← withLetDecl n t v fun x => do
      let p ← proveNonCap (mkAppN (b.instantiate1 x) args) isME ctx
      mkLetFVars #[x] p
  -- 3. Local join-point / monadic let variable call
  if fn.isFVar then
    if let some (arity, valIsME, _, px) := ctx.localProofs[fn.fvarId!]? then
      if valIsME == isME && args.size == arity then
        return mkAppN px args
  -- 3b. Projected `ForIn.forIn` / `ForIn'.forIn'` (e.g. `instForInOfForIn'.1 col init body`)
  if let .proj sName 0 _ := fn then
    if sName == ``ForIn && args.size ≥ 4 then
      let col := args[1]!
      let init := args[2]!
      let bodyFn := args[3]!
      let colTy ← inferType col
      if colTy.consumeMData.isConstOf ``_root_.IntRange then
        let bodyTy ← inferType bodyFn
        let pb ← forallTelescopeReducing bodyTy fun xs _ => do
          if xs.size ≥ 2 then
            let bApp := (mkAppN bodyFn xs[:2]).headBeta
            let prf ← proveNonCap bApp isME ctx
            mkLambdaFVars xs[:2] prf
          else throwError "{relModeTag ctx.mode}: unexpected proj ForIn body type {bodyTy}"
        return ← if isME then mkRelAppOpt ctx true "forIn_intRange" #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkRelAppOpt ctx false "forIn_intRange" #[none, some col, some init, some bodyFn, some pb]
    if sName == ``ForIn' && args.size ≥ 4 then
      let col := args[1]!
      let init := args[2]!
      let bodyFn := args[3]!
      let colTy ← inferType col
      if colTy.consumeMData.isConstOf ``_root_.IntRange then
        let bodyTy ← inferType bodyFn
        let pb ← forallTelescopeReducing bodyTy fun xs _ => do
          if xs.size ≥ 3 then
            let bApp := (mkAppN bodyFn xs[:3]).headBeta
            let prf ← proveNonCap bApp isME ctx
            mkLambdaFVars xs[:3] prf
          else throwError "{relModeTag ctx.mode}: unexpected proj ForIn' body type {bodyTy}"
        return ← if isME then mkRelAppOpt ctx true "forIn'_intRange" #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkRelAppOpt ctx false "forIn'_intRange" #[none, some col, some init, some bodyFn, some pb]
  -- 4. Constant head dispatch
  let some c := fn.constName?
    | throwError "{relModeTag ctx.mode}: unsupported non-constant head in:\n  {e}"
  -- Strip trivial wrappers (`id`)
  if c == ``id && args.size ≥ 2 then
    return ← proveNonCap (mkAppN args[1]! args[2:]) isME ctx
  -- 4a. Monad combinators
  if c == ``Pure.pure || c == ``EStateM.pure || c == ``ExceptT.pure then
    let val := args[args.size - 1]!
    return ← if isME then mkRelAppOpt ctx true "pure" #[ctx.meErrTy, none, some val]
             else mkRelAppOpt ctx false "pure" #[none, some val]
  if c == ``Bind.bind || c == ``EStateM.bind || c == ``ExceptT.bind then
    let m := args[args.size - 2]!
    let f := args[args.size - 1]!
    -- Special case: `sail_assert c msg >>= f` injects `hc : c = true` into the local context
    if let some (condExpr, msgExpr) := matchSailAssert m isME then
      let hcTy ← mkEq condExpr (mkConst ``Bool.true)
      let pf ← withLocalDeclD `_hassert hcTy fun hc => do
        let body := (mkApp f (mkConst ``PUnit.unit)).headBeta
        let pb ← proveNonCap body isME ctx
        mkLambdaFVars #[hc] pb
      return ← if isME then mkRelAppOpt ctx true "bind_lift_sail_assert" #[ctx.meErrTy, none, some condExpr, some msgExpr, some f, some pf]
               else mkRelAppOpt ctx false "bind_sail_assert" #[none, some condExpr, some msgExpr, some f, some pf]
    -- Special case: `get_sew_bytes () >>= f` injects `hb : b.toNat ≤ 2^64 - 16` into the local context
    if isGetSewBytes m isME then
      let pf ← withLocalDeclD `sew_b (mkConst ``Int) fun b => do
        let hbTy ← mkMaxWidthBound (← mkAppM ``Int.toNat #[b])
        withLocalDeclD `_hsew hbTy fun hb => do
          let body := (mkApp f b).headBeta
          let pb ← proveNonCap body isME ctx
          mkLambdaFVars #[b, hb] pb
      let spec := mkConst ``get_sew_bytes_spec
      return ← if isME then mkRelAppOpt ctx true "bind_lift_spec" #[ctx.meErrTy, none, none, none, none, some f, some spec, some pf]
               else mkRelAppOpt ctx false "bind_spec" #[none, none, none, none, some f, some spec, some pf]
    let pm ← proveNonCap m isME ctx
    let fTy ← inferType f
    let dom ← match fTy with
      | .forallE _ d _ _ => pure d
      | _ => do
        match ← whnfD fTy with
        | .forallE _ d _ _ => pure d
        | _ => throwError "{relModeTag ctx.mode}: expected function type for bind continuation: {fTy}"
    let pf ← withLocalDeclD `x dom fun x => do
      let body := (mkApp f x).headBeta
      let pb ← proveNonCap body isME ctx
      mkLambdaFVars #[x] pb
    return ← if isME then mkRelAppOpt ctx true "bind" #[ctx.meErrTy, none, none, some m, some f, some pm, some pf]
             else mkRelAppOpt ctx false "bind" #[none, none, some m, some f, some pm, some pf]
  if c == ``SeqRight.seqRight then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkRelAppOpt ctx true "seqRight" #[ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkRelAppOpt ctx false "seqRight" #[none, none, some m1, some m2, some p1, some p2]
  if c == ``SeqLeft.seqLeft then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkRelAppOpt ctx true "seqLeft" #[ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkRelAppOpt ctx false "seqLeft" #[none, none, some m1, some m2, some p1, some p2]
  if c == ``Functor.map then
    let fnArg := args[args.size - 2]!
    let m := args[args.size - 1]!
    let pm ← proveNonCap m isME ctx
    return ← if isME then mkRelAppOpt ctx true "map" #[ctx.meErrTy, none, none, some fnArg, some m, some pm]
             else mkRelAppOpt ctx false "map" #[none, none, some fnArg, some m, some pm]
  if c == ``andM then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkRelAppOpt ctx true "andM" #[ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkRelAppOpt ctx false "andM" #[some m1, some m2, some p1, some p2]
  if c == ``orM then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkRelAppOpt ctx true "orM" #[ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkRelAppOpt ctx false "orM" #[some m1, some m2, some p1, some p2]
  if (c == ``LeanRV64D.SailME.run || c == ``PreSail.PreSailME.run) && !isME then
    let inner := args[args.size - 1]!
    let innerTy ← inferType inner
    let errTy? ← match ← classifyMonadicType innerTy with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveNonCap inner true { ctx with meErrTy := errTy? }
    return ← mkRelAppOpt ctx true "run" #[errTy?, some inner, some pi]
  if (c == ``LeanRV64D.SailME.throw || c == ``PreSail.PreSailME.throw) && isME then
    let errVal := args[args.size - 1]!
    let eTy ← inferType e
    let retAlpha ← match (← whnfR eTy).getAppArgs with
      | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
    return ← mkRelAppOpt ctx true "throw" #[ctx.meErrTy, retAlpha, some errVal]
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe || c == ``EStateM.throw then
    let errVal := args[args.size - 1]!
    let eTy ← inferType e
    let retAlpha ← match (← whnfR eTy).getAppArgs with
      | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
    let expected ← mkRelGoal ctx e isME
    if isME then
      for suf in #["throw_top", "throw_error", "monadExcept_throw"] do
        if let some p ← tryMeta (mkRelAppOpt ctx true suf #[ctx.meErrTy, retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then
            return p
      return ← mkRelAppOpt ctx true "throw_top" #[ctx.meErrTy, retAlpha, some errVal]
    else
      for suf in #["throw_error", "monadExcept_throw", "throwThe_error"] do
        if let some p ← tryMeta (mkRelAppOpt ctx false suf #[retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then
            return p
      return ← mkRelAppOpt ctx false "throwThe_error" #[retAlpha, some errVal]
  if (c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift || c == ``ExceptT.lift) && isME then
    let inner := args[args.size - 1]!
    let pi ← proveNonCap inner false { ctx with meErrTy := none }
    return ← mkRelAppOpt ctx true "lift" #[ctx.meErrTy, none, some inner, some pi]
  if c == ``ExceptT.map_error && isME then
    let inner := args[args.size - 2]!
    let innerTy ← inferType inner
    let innerErr? ← match ← classifyMonadicType innerTy with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveNonCap inner true { ctx with meErrTy := innerErr? }
    return ← mkRelAppOpt ctx true "map_error" #[innerErr?, ctx.meErrTy, none, some args[args.size - 1]!, some inner, some pi]
  -- 4b. Conditionals (`ite`, `dite`, `cond`)
  if c == ``ite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tBr := mkAppN args[3]! args[5:]
    let eBr := mkAppN args[4]! args[5:]
    let pt ← withLocalDeclD `_hcond condP fun hc => do
      let pb ← proveNonCap tBr isME ctx
      mkLambdaFVars #[hc] pb
    let pe ← withLocalDeclD `_hcond (mkNot condP) fun hc => do
      let pb ← proveNonCap eBr isME ctx
      mkLambdaFVars #[hc] pb
    if args.size == 5 then
      let mTy := args[0]!.consumeMData.headBeta
      let mFn := mTy.getAppFn
      let mTyArgs := mTy.getAppArgs
      if isME then
        if let some errTy := ctx.meErrTy then
          if mFn.isConstOf ``LeanRV64D.SailME && mTyArgs.size == 2 then
            return mkRelAppN ctx true "ite_ctx" #[errTy, mTyArgs[1]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkRelAppOpt ctx true "ite_ctx" #[ctx.meErrTy, none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkRelAppN ctx false "ite_ctx" #[mTyArgs[0]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkRelAppOpt ctx false "ite_ctx" #[none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkRelApp ctx true "ite_ctx" #[pt, pe] else mkRelApp ctx false "ite_ctx" #[pt, pe]
  if c == ``dite && args.size ≥ 5 then
    let condP := args[1]!
    let decInst := args[2]!
    let tFn := args[3]!
    let eFn := args[4]!
    let extra := args[5:]
    let pt ← withLocalDeclD `_hcond condP fun hc => do
      let pb ← proveNonCap (mkAppN (mkApp tFn hc).headBeta extra) isME ctx
      mkLambdaFVars #[hc] pb
    let pe ← withLocalDeclD `_hcond (mkNot condP) fun hc => do
      let pb ← proveNonCap (mkAppN (mkApp eFn hc).headBeta extra) isME ctx
      mkLambdaFVars #[hc] pb
    if args.size == 5 then
      -- Extract return type `α` directly from `args[0]!` (`SailM α` or `SailME ε α`) to avoid O(k²) `mkAppOptM` `isDefEq` on nested `dite` chains!
      let mTy := args[0]!.consumeMData.headBeta
      let mFn := mTy.getAppFn
      let mTyArgs := mTy.getAppArgs
      if isME then
        if let some errTy := ctx.meErrTy then
          if mFn.isConstOf ``LeanRV64D.SailME && mTyArgs.size == 2 then
            return mkRelAppN ctx true "dite" #[errTy, mTyArgs[1]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkRelAppOpt ctx true "dite" #[ctx.meErrTy, none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkRelAppN ctx false "dite" #[mTyArgs[0]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkRelAppOpt ctx false "dite" #[none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
    else
      return ← if isME then mkRelApp ctx true "dite" #[pt, pe] else mkRelApp ctx false "dite" #[pt, pe]
  if c == ``cond && args.size ≥ 4 then
    let bExpr := args[1]!
    let tBr := mkAppN args[2]! args[4:]
    let eBr := mkAppN args[3]! args[4:]
    let pt ← withLocalDeclD `_hcond (← mkEq bExpr (mkConst ``Bool.true)) fun hc => do
      let pb ← proveNonCap tBr isME ctx
      mkLambdaFVars #[hc] pb
    let pe ← withLocalDeclD `_hcond (← mkEq bExpr (mkConst ``Bool.false)) fun hc => do
      let pb ← proveNonCap eBr isME ctx
      mkLambdaFVars #[hc] pb
    if args.size == 4 then
      return ← if isME then mkRelAppOpt ctx true "cond_ctx" #[ctx.meErrTy, none, some bExpr, some tBr, some eBr, some pt, some pe]
               else mkRelAppOpt ctx false "cond_ctx" #[none, some bExpr, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkRelApp ctx true "cond_ctx" #[pt, pe] else mkRelApp ctx false "cond_ctx" #[pt, pe]
  -- 4c. Bounded `_root_.IntRange` `for` loops
  if c == ``ForIn.forIn && args.size ≥ 7 then
    let col := args[4]!
    let init := args[5]!
    let bodyFn := args[6]!
    let colTy ← inferType col
    if colTy.consumeMData.isConstOf ``_root_.IntRange then
      let bodyTy ← inferType bodyFn
      let pb ← forallTelescopeReducing bodyTy fun xs _ => do
        if xs.size ≥ 2 then
          let bApp := (mkAppN bodyFn xs[:2]).headBeta
          let prf ← proveNonCap bApp isME ctx
          mkLambdaFVars xs[:2] prf
        else throwError "{relModeTag ctx.mode}: unexpected ForIn body type {bodyTy}"
      return ← if isME then mkRelAppOpt ctx true "forIn_intRange" #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkRelAppOpt ctx false "forIn_intRange" #[none, some col, some init, some bodyFn, some pb]
  if c == ``ForIn'.forIn' && args.size ≥ 8 then
    let col := args[5]!
    let init := args[6]!
    let bodyFn := args[7]!
    let colTy ← inferType col
    if colTy.consumeMData.isConstOf ``_root_.IntRange then
      let bodyTy ← inferType bodyFn
      let pb ← forallTelescopeReducing bodyTy fun xs _ => do
        if xs.size ≥ 3 then
          let bApp := (mkAppN bodyFn xs[:3]).headBeta
          let prf ← proveNonCap bApp isME ctx
          mkLambdaFVars xs[:3] prf
        else throwError "{relModeTag ctx.mode}: unexpected ForIn' body type {bodyTy}"
      return ← if isME then mkRelAppOpt ctx true "forIn'_intRange" #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkRelAppOpt ctx false "forIn'_intRange" #[none, some col, some init, some bodyFn, some pb]
  -- 4d0. `internal_error` works in both `SailM` and `SailME` (instantiating `k_a := Except ...`)
  if c == ``LeanRV64D.Functions.internal_error then
    if isME then
      let kA := args[0]!.consumeMData.headBeta
      let retAlpha :=
        if kA.getAppFn.isConstOf ``Except && kA.getAppArgs.size == 2 then some kA.getAppArgs[1]! else none
      return ← mkRelAppOpt ctx true "internal_error" #[ctx.meErrTy, retAlpha, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
    else
      let retAlpha := args[0]!
      return ← mkRelAppOpt ctx false "internal_error" #[some retAlpha, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  -- 4d. Primitive Sail operations (`!isME`)
  if !isME then
    if c == ``LeanRV64D.readReg || c == ``PreSail.readReg then
      return ← mkRelApp ctx false "readReg" #[args[args.size - 1]!]
    if c == ``LeanRV64D.sail_assert || c == ``PreSail.sail_assert || c == ``PreSail.assert then
      return ← mkRelApp ctx false "sail_assert" #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
      let eTy ← inferType e
      let retAlpha ← match (← whnfR eTy).getAppArgs with
        | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
      return ← mkRelAppOpt ctx false "sailThrow" #[retAlpha, some args[args.size - 1]!]
    if c == ``LeanRV64D.writeReg || c == ``PreSail.writeReg then
      let regExpr := args[args.size - 2]!
      let valExpr := args[args.size - 1]!
      let checkFn := if ctx.mode.isCtrl then ``isProtectedReg else ``isCapOrModeReg
      let check ← mkAppM checkFn #[regExpr]
      if ← isDefEq check (mkConst ``Bool.false) then
        let hnc ← mkEqRefl (mkConst ``Bool.false)
        let wrSuf := if ctx.mode.isCtrl then "writeReg_unprotected" else "writeReg_nonCap"
        return ← mkRelApp ctx false wrSuf #[ctx.htag, regExpr, hnc, valExpr]
      else
        if let some hFalse ← tryLocalBoolContradiction? e isME ctx then
          return hFalse
        let msg := if ctx.mode.isCtrl then s!"{relModeTag ctx.mode}: REFUSED writeReg to protected or non-literal register"
                   else "noncap_auto: REFUSED writeReg to capability or non-literal register"
        throwError "{msg} `{regExpr}`"
    if c == ``LeanRV64D.Functions.wX then
      return ← mkRelApp ctx false "wX" #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.wX_bits then
      return ← mkRelApp ctx false "wX_bits" #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.set_next_pc then
      return ← mkRelApp ctx false "set_next_pc" #[ctx.htag, args[0]!]
    let liftCapTlb (cap tlbEq : Expr) : MetaM Expr := do
      if ctx.mode.isCtrl then
        let pc ← mkAppM ``PreservesCapState.toPureCtrlRel_of_tlbEq #[cap, tlbEq]
        if let (some rExpr, some vcExpr) := (ctx.vmemR, ctx.vmemC) then
          return ← mkAppOptM ``PureCtrlRel.toVmemCtrlRel #[some rExpr, some vcExpr, none, none, some pc]
        return pc
      return ← mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``_root_.load_reservation then
      return ← liftCapTlb (← mkAppM ``PlatformExterns.load_reservation_capState #[ctx.hplat, args[0]!])
        (← mkAppM ``PlatformExterns.load_reservation_tlbEq #[ctx.hplat, args[0]!])
    if c == ``_root_.cancel_reservation then
      return ← liftCapTlb (← mkAppM ``PlatformExterns.cancel_reservation_capState #[ctx.hplat])
        (← mkAppM ``PlatformExterns.cancel_reservation_tlbEq #[ctx.hplat])
    if c == ``_root_.plat_term_write then
      return ← liftCapTlb (← mkAppM ``PlatformExterns.plat_term_write_capState #[ctx.hplat, args[0]!])
        (← mkAppM ``PlatformExterns.plat_term_write_tlbEq #[ctx.hplat, args[0]!])
    if c == ``_root_.get_16_random_bits then
      return ← liftCapTlb (← mkAppM ``PlatformExterns.get_16_random_bits_capState #[ctx.hplat])
        (← mkAppM ``PlatformExterns.get_16_random_bits_tlbEq #[ctx.hplat])
    if c == ``LeanRV64D.Functions.translateAddr && ctx.mode == .vmemCtrl then
      if let some vcExpr := ctx.vmemC then
        return ← mkAppM ``vmemCtrlRel_translateAddr #[vcExpr, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.vmem_read then
      if ctx.mode == .vmemCtrl then
        if let some vcExpr := ctx.vmemC then
          return ← mkAppM ``vmemCtrlRel_vmem_read #[vcExpr, ctx.hplat, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
      else if ctx.mode == .nonCap then
        return ← mkAppM ``nonCapRel_vmem_read #[ctx.htag, ctx.hplat, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
    if ctx.mode == .nonCap then
      if c == ``LeanRV64D.Functions.vmem_write then
        let w := args[2]!
        let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
        return ← mkAppM ``nonCapRel_vmem_write #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]
      if c == ``LeanRV64D.Functions.vmem_write_addr then
        let w := args[1]!
        let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
        return ← mkAppM ``nonCapRel_vmem_write_addr #[ctx.htag, ctx.hplat, args[0]!, w, hw, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
      if c == ``LeanRV64D.Functions.mem_write_value then
        let w := args[2]!
        let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
        return ← mkAppM ``NonCapRel.mem_write_value_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!]
      if c == ``LeanRV64D.Functions.mem_write_value_priv then
        let w := args[2]!
        let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
        return ← mkAppM ``NonCapRel.mem_write_value_priv_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]
      if c == ``LeanRV64D.Functions.mem_write_value_meta && args.size ≥ 9 then
        if ← isDefEq args[5]! (mkConst ``Bool.false) then
          let w := args[2]!
          let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
          return ← mkAppM ``NonCapRel.mem_write_value_meta_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[6]!, args[7]!, args[8]!]
      if c == ``LeanRV64D.Functions.mem_write_value_priv_meta && args.size ≥ 10 then
        if ← isDefEq args[6]! (mkConst ``Bool.false) then
          let w := args[2]!
          let hw ← proveWidthBound ctx.mode (← mkMaxWidthBound w)
          return ← mkAppM ``NonCapRel.mem_write_value_priv_meta_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[7]!, args[8]!, args[9]!]
    let liftStateEq (se : Expr) : MetaM Expr :=
      match ctx.mode, ctx.vmemR, ctx.vmemC with
      | .vmemCtrl, some rExpr, some vcExpr => mkAppOptM ``StateEq.toVmemCtrlRel #[some rExpr, some vcExpr, none, none, some se]
      | .pureCtrl, _, _ => mkAppM ``StateEq.toPureCtrlRel #[se]
      | _, _, _ => mkAppM ``StateEq.toNonCapRel #[se]
    if c == ``LeanRV64D.Functions.mem_write_ea then
      return ← liftStateEq (← mkAppM ``stateEq_mem_write_ea #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!])
    if c == ``LeanRV64D.Functions.mem_read then
      return ← liftStateEq (← mkAppM ``stateEq_mem_read #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!])
    if c == ``LeanRV64D.Functions.mem_read_priv then
      return ← liftStateEq (← mkAppM ``stateEq_mem_read_priv #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!])
    if c == ``PreSail.choose then
      return ← mkRelApp ctx false "choose" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_unit || c == ``PreSail.undefined_unit then
      return ← mkRelApp ctx false "undefined_unit" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bit || c == ``PreSail.undefined_bit then
      return ← mkRelApp ctx false "undefined_bit" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bool || c == ``PreSail.undefined_bool then
      return ← mkRelApp ctx false "undefined_bool" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_int || c == ``PreSail.undefined_int then
      return ← mkRelApp ctx false "undefined_int" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_nat || c == ``PreSail.undefined_nat then
      return ← mkRelApp ctx false "undefined_nat" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_string || c == ``PreSail.undefined_string then
      return ← mkRelApp ctx false "undefined_string" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bitvector || c == ``PreSail.undefined_bitvector then
      return ← mkRelApp ctx false "undefined_bitvector" #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_range || c == ``PreSail.undefined_range then
      return ← mkRelApp ctx false "undefined_range" #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_vector || c == ``PreSail.undefined_vector then
      return ← mkRelApp ctx false "undefined_vector" #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.internal_pick || c == ``PreSail.internal_pick then
      return ← mkRelApp ctx false "internal_pick" #[args[args.size - 1]!]
    if c == ``PreSail.sail_barrier || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_barrier then
      return ← mkRelApp ctx false "sail_barrier" #[args[args.size - 1]!]
    if c == ``PreSail.sail_cache_op || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op then
      return ← mkRelApp ctx false "sail_cache_op" #[args[args.size - 1]!]
    if c == ``PreSail.sail_tlbi || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi then
      return ← mkRelApp ctx false "sail_tlbi" #[args[args.size - 1]!]
    if c == ``PreSail.readRegRef then
      return ← mkRelApp ctx false "readRegRef" #[args[args.size - 1]!]
    if c == ``PreSail.reg_deref then
      return ← mkRelApp ctx false "reg_deref" #[args[args.size - 1]!]
    if c == ``PreSail.get_cycle_count then
      return ← mkRelApp ctx false "get_cycle_count" #[args[args.size - 1]!]
  -- 4e. Fail-closed blacklist check BEFORE rule lookup / unfolding
  let activeForbidden :=
    match ctx.mode with
    | .pureCtrl => pureCtrlForbiddenFns
    | .vmemCtrl => ctrlForbiddenFns
    | .nonCap => forbiddenFns
  if activeForbidden.contains c then
    if let some hFalse ← tryLocalBoolContradiction? e isME ctx then
      return hFalse
    let msg := if ctx.mode.isCtrl then s!"{relModeTag ctx.mode}: REFUSED forbidden control/RAM/capability function"
               else "noncap_auto: REFUSED forbidden capability-sensitive function"
    throwError "{msg} `{c}`"
  -- 4f. Registered rule / built-in rule lookup (O(1))
  let env ← getEnv
  let rule? :=
    match ctx.mode with
    | .vmemCtrl =>
      (vmemCtrlExt.getState env)[c]?.orElse fun _ =>
      (pureCtrlExt.getState env)[c]?.orElse fun _ => builtinPureCtrlRules[c]?
    | .pureCtrl =>
      (pureCtrlExt.getState env)[c]?.orElse (fun _ => builtinPureCtrlRules[c]?)
    | .nonCap =>
      (nonCapExt.getState env)[c]?.orElse (fun _ => builtinRules[c]?)
  if let some thmName := rule? then
    if let some prf ← tryApplyRule thmName e isME ctx then
      return prf
  -- 4g. Pattern-match (`*.match_N`) unfolding via direct delta instantiation + syntactic `@id` type annotation
  if let some e' ← SailAuto.tryUnfoldMatcher c fn args then
    let prf ← proveNonCap e' isME ctx
    let expected ← mkRelGoal ctx e isME
    return mkApp2 (mkConst ``id [Level.zero]) expected prf
  let mkG (target : Expr) (targetME : Bool) : MetaM Expr := mkRelGoal ctx target targetME
  let proveBr (body : Expr) (bodyME : Bool) (lp : SailAuto.LocalMonadicProofs) : MetaM Expr :=
    proveNonCap body bodyME { ctx with localProofs := lp }
  let proveEx (extBody : Expr) (extME : Bool) (errTy : Option Expr) : MetaM Expr :=
    proveNonCap extBody extME { ctx with meErrTy := errTy }
  -- 4h0. Equality transport (`Eq.rec`, `Eq.ndrec`, `Eq.ndrec_symm`)
  if (c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm) && args.size ≥ 6 then
    return ← SailAuto.mkEqRecProof c fn.constLevels! args isME ctx.localProofs mkG proveBr proveEx
  -- 4h0b. O(1) non-dependent `Option.casesOn` fast path for `SailM` decoders
  if c == ``Option.casesOn && args.size == 5 && !isME then
    if let .lam _ _ mBody _ := args[1]! then
      if !mBody.hasLooseBVars && mBody.getAppFn.isConstOf ``LeanRV64D.SailM then
        let optExpr := args[2]!
        let noneBr := args[3]!
        let someFn := args[4]!
        let hn ← proveNonCap noneBr false ctx
        let dom := args[0]!
        let hs ← withLocalDeclD `a dom fun a => do
          let pb ← proveNonCap (mkApp someFn a).headBeta false ctx
          mkLambdaFVars #[a] pb
        return ← mkRelAppOpt ctx false "option_casesOn" #[some dom, none, some optExpr, some noneBr, some someFn, some hn, some hs]
  -- 4h1. Direct `T.casesOn` proof-term synthesis (order: params, motive, indices, major, minors, extra)
  if isCasesOnRecursor env c then
    if let some (.inductInfo indVal) := env.find? c.getPrefix then
      if args.size ≥ indVal.numParams + 1 + indVal.numIndices + 1 + indVal.numCtors then
        return ← SailAuto.mkCasesOnProof (relModeTag ctx.mode) c fn.constLevels! indVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4h2. Direct `T.rec` proof-term synthesis (order: params, motive, minors, indices, major, extra)
  if let some (.recInfo recVal) := env.find? c then
    if recVal.numMotives == 1 && !recVal.k then
      if args.size ≥ recVal.numParams + 1 + recVal.numMinors + recVal.numIndices + 1 then
        return ← SailAuto.mkRecProof (relModeTag ctx.mode) c fn.constLevels! recVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4i. Bottom-up auto-caching + transparent unfolding of helper Sail functions
  if let some (.defnInfo dinfo) := env.find? c then
    if ctx.autoCache && c.getPrefix == `LeanRV64D.Functions && !c.isInternal && !ctx.inProgress.contains c then
      let alreadyFailed ← match ctx.failedCache with
        | some ref => pure ((← ref.get).contains c)
        | none => pure false
      let alreadyCached :=
        match ctx.mode with
        | .vmemCtrl => (vmemCtrlExt.getState env).contains c || (pureCtrlExt.getState env).contains c
        | .pureCtrl => (pureCtrlExt.getState env).contains c
        | .nonCap => (nonCapExt.getState env).contains c
      if !alreadyFailed && !alreadyCached then
        let cached? ← tryMeta <| withLCtx {} {} do
          let buildHelper (rOpt vcOpt : Option Expr) (prefixBinds : Array Expr) := do
            withLocalDeclD `htag (mkConst ``TagRamContract) fun htag' =>
            withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat' =>
            forallTelescope dinfo.type fun xs retTy => do
              let some (0, hIsME, hErrTy) ← classifyMonadicType retTy | throwError "not monadic"
              let appExpr := mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs
              let hCtx : Ctx := {
                htag := htag', hplat := hplat', mode := ctx.mode, vmemR := rOpt, vmemC := vcOpt,
                meErrTy := hErrTy, autoCache := true,
                failedCache := ctx.failedCache, inProgress := ctx.inProgress.insert c
              }
              let goalTy ← mkRelGoal hCtx appExpr hIsME
              let some unfolded ← unfoldDefinition? appExpr | throwError "cannot unfold"
              let prf ← proveNonCap unfolded hIsME hCtx
              let allBinds := prefixBinds ++ #[htag', hplat'] ++ xs
              let fullTy ← mkForallFVars allBinds goalTy
              let fullVal ← mkLambdaFVars allBinds prf
              return (fullTy, fullVal)
          if ctx.mode == .vmemCtrl then
            withLocalDeclD `R (mkConst ``VmemRegions) fun r' => do
            let vcTy ← mkVmemContractTy r'
            withLocalDeclD `vc vcTy fun vc' =>
              buildHelper (some r') (some vc') #[r', vc']
          else
            buildHelper none none #[]
        match cached? with
        | some (fullTy, fullVal) =>
          let pfx := match ctx.mode with
            | .vmemCtrl => "vmem_ctrl_auto_"
            | .pureCtrl => "pure_ctrl_auto_"
            | .nonCap => "noncap_auto_"
          let thmName := (`CheriProofs).str (pfx ++ c.getString!)
          if !(← getEnv).contains thmName then
            addDecl <| Declaration.thmDecl {
              name := thmName
              levelParams := dinfo.levelParams
              type := fullTy
              value := fullVal
            }
          modifyEnv fun env =>
            match ctx.mode with
            | .vmemCtrl => vmemCtrlExt.addEntry env (c, thmName)
            | .pureCtrl => pureCtrlExt.addEntry env (c, thmName)
            | .nonCap => nonCapExt.addEntry env (c, thmName)
          if let some prf ← tryApplyRule thmName e isME ctx then
            return prf
        | none =>
          if let some ref := ctx.failedCache then
            ref.modify (·.insert c)
    if ctx.unfoldDepth < 16 then
      if let some e' ← unfoldDefinition? e then
        let prf ← proveNonCap e' isME { ctx with unfoldDepth := ctx.unfoldDepth + 1 }
        let expected ← mkRelGoal ctx e isME
        return mkApp2 (mkConst ``id [Level.zero]) expected prf
  throwError "{relModeTag ctx.mode}: cannot discharge `{c}` (depth={ctx.unfoldDepth}) in:\n  {e}"

/-! ### 4. `noncap_auto` Tactic and `derive_noncap` Command -/

/-- Find local hypotheses of type `TagRamContract` and `PlatformExterns`. -/
def findContextHypotheses (mode : RelMode := .nonCap) : MetaM (Expr × Expr) := do
  let mut htag? : Option Expr := none
  let mut hplat? : Option Expr := none
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      let ty ← whnfR ldecl.type
      if ty.isConstOf ``TagRamContract then
        htag? := some ldecl.toExpr
      else if ty.isConstOf ``PlatformExterns then
        hplat? := some ldecl.toExpr
  let some htag := htag?
    | throwError "{relModeTag mode}: missing `TagRamContract` hypothesis in local context"
  let some hplat := hplat?
    | throwError "{relModeTag mode}: missing `PlatformExterns` hypothesis in local context"
  return (htag, hplat)

elab "noncap_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let fn := target.getAppFn
    let args := target.getAppArgs
    let (mExpr, isME, meErrTy) ←
      if fn.isConstOf ``NonCapRel && args.size ≥ 2 then
        pure (args[1]!, false, none)
      else if fn.isConstOf ``NonCapRelME && args.size ≥ 3 then
        pure (args[2]!, true, some args[0]!)
      else
        throwError "noncap_auto: expected goal of form `NonCapRel _` or `NonCapRelME _`, got:\n  {target}"
    let (htag, hplat) ← findContextHypotheses
    let prf ← proveNonCap mExpr isME { htag, hplat, meErrTy }
    goal.assign prf

/-- `derive_noncap f₁ f₂ ...` proves `NonCapRel (fᵢ ...)` (or `NonCapRelME (fᵢ ...)`) for each
    Sail function `fᵢ`, automatically memoizing shared `LeanRV64D.Functions.*` helpers bottom-up
    in `nonCapExt`, so every helper and instruction is proved at most once. -/
elab "derive_noncap " ids:ident+ : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  for id in ids do
    liftTermElabM do
      let fnName ← realizeGlobalConstNoOverload id
      let info ← getConstInfo fnName
      let thmName := (`CheriProofs).str ("noncap_" ++ fnName.getString!)
      if (← getEnv).contains thmName then
        modifyEnv fun env => nonCapExt.addEntry env (fnName, thmName)
        return
      let (thmType, thmVal) ←
        withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
        withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
        forallTelescope info.type fun xs retTy => do
          let some (0, isME, meErrTy) ← classifyMonadicType retTy
            | throwError "derive_noncap: `{fnName}` does not return `SailM` or `SailME` (returns {retTy})"
          let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
          let goalTy ← mkRelGoal { htag, hplat, mode := .nonCap } appExpr isME
          let some unfolded ← unfoldDefinition? appExpr
            | throwError "derive_noncap: cannot unfold `{fnName}`"
          let prf ← proveNonCap unfolded isME { htag, hplat, meErrTy, autoCache := true, failedCache := some failedRef }
          let fullTy ← mkForallFVars (#[htag, hplat] ++ xs) goalTy
          let fullVal ← mkLambdaFVars (#[htag, hplat] ++ xs) prf
          return (fullTy, fullVal)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }
      modifyEnv fun env => nonCapExt.addEntry env (fnName, thmName)

/-- Collect all `LeanRV64D.Functions.execute_*` constants referenced in `LeanRV64D.Functions.execute`,
    and prove + cache `NonCapRel` for every non-capability instruction in a single bottom-up pass
    (skipping capability-modifying instructions, which must be proved explicitly in the full-ISA
    dispatcher theorem). -/
elab "derive_noncap_execute" : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  let execInfo ← getConstInfo ``LeanRV64D.Functions.execute
  let some execVal := execInfo.value? | throwError "derive_noncap_execute: execute has no body"
  let mut execFns : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for c in execVal.getUsedConstants do
    if c.getPrefix == `LeanRV64D.Functions && c.getString!.startsWith "execute_" && !seen.contains c then
      seen := seen.insert c
      execFns := execFns.push c
  let mut provedCount := 0
  let mut skipped : Array (Name × String) := #[]
  for fnName in execFns do
    if forbiddenFns.contains fnName then
      skipped := skipped.push (fnName, "forbidden")
      continue
    let env ← getEnv
    if (nonCapExt.getState env).contains fnName then
      continue
    let ok ← liftTermElabM do
      try
        let info ← getConstInfo fnName
        let thmName := (`CheriProofs).str ("noncap_" ++ fnName.getString!)
        if (← getEnv).contains thmName then
          modifyEnv fun env => nonCapExt.addEntry env (fnName, thmName)
          return Except.ok ()
        let (thmType, thmVal) ←
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
          withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
          forallTelescope info.type fun xs retTy => do
            let some (0, isME, meErrTy) ← classifyMonadicType retTy
              | throwError "not SailM/SailME"
            let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
            let goalTy ← mkRelGoal { htag, hplat, mode := .nonCap } appExpr isME
            let some unfolded ← unfoldDefinition? appExpr
              | throwError "cannot unfold"
            let prf ← proveNonCap unfolded isME { htag, hplat, meErrTy, autoCache := true, failedCache := some failedRef }
            let fullTy ← mkForallFVars (#[htag, hplat] ++ xs) goalTy
            let fullVal ← mkLambdaFVars (#[htag, hplat] ++ xs) prf
            return (fullTy, fullVal)
        addDecl <| Declaration.thmDecl {
          name := thmName
          levelParams := info.levelParams
          type := thmType
          value := thmVal
        }
        modifyEnv fun env => nonCapExt.addEntry env (fnName, thmName)
        return Except.ok ()
      catch e =>
        let msg ← e.toMessageData.toString
        return Except.error msg
    match ok with
    | .ok () => provedCount := provedCount + 1
    | .error msg => skipped := skipped.push (fnName, msg)
  if ← isTracingEnabledFor `CheriProofs.NonCapAuto then
    let mut lines := s!"derive_noncap_execute: proved {provedCount}/{execFns.size}, skipped {skipped.size}:\n"
    for (n, m) in skipped do
      let firstLine := (m.splitOn "\n").headD m
      lines := lines ++ s!"  SKIP {n}: {firstLine}\n"
    logInfo lines

elab "pure_ctrl_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let fn := target.getAppFn
    let args := target.getAppArgs
    let (mExpr, isME, meErrTy) ←
      if fn.isConstOf ``PureCtrlRel && args.size ≥ 2 then
        pure (args[1]!, false, none)
      else if fn.isConstOf ``PureCtrlRelME && args.size ≥ 3 then
        pure (args[2]!, true, some args[0]!)
      else
        throwError "pure_ctrl_auto: expected goal of form `PureCtrlRel _` or `PureCtrlRelME _`, got:\n  {target}"
    let (htag, hplat) ← findContextHypotheses .pureCtrl
    let prf ← proveNonCap mExpr isME { htag, hplat, mode := .pureCtrl, meErrTy }
    goal.assign prf

/-- `derive_pure_ctrl f₁ f₂ ...` proves `PureCtrlRel (fᵢ ...)` (or `PureCtrlRelME`),
    memoizing shared helpers in `pureCtrlExt`. -/
elab "derive_pure_ctrl " ids:ident+ : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  for id in ids do
    liftTermElabM do
      let fnName ← realizeGlobalConstNoOverload id
      let info ← getConstInfo fnName
      let thmName := (`CheriProofs).str ("pure_ctrl_" ++ fnName.getString!)
      if (← getEnv).contains thmName then
        modifyEnv fun env => pureCtrlExt.addEntry env (fnName, thmName)
        return
      let (thmType, thmVal) ←
        withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
        withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
        forallTelescope info.type fun xs retTy => do
          let some (0, isME, meErrTy) ← classifyMonadicType retTy
            | throwError "derive_pure_ctrl: `{fnName}` does not return `SailM` or `SailME` (returns {retTy})"
          let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
          let ctx : Ctx := { htag, hplat, mode := .pureCtrl, meErrTy, autoCache := true, failedCache := some failedRef }
          let goalTy ← mkRelGoal ctx appExpr isME
          let some unfolded ← unfoldDefinition? appExpr
            | throwError "derive_pure_ctrl: cannot unfold `{fnName}`"
          let prf ← proveNonCap unfolded isME ctx
          let fullTy ← mkForallFVars (#[htag, hplat] ++ xs) goalTy
          let fullVal ← mkLambdaFVars (#[htag, hplat] ++ xs) prf
          return (fullTy, fullVal)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }
      modifyEnv fun env => pureCtrlExt.addEntry env (fnName, thmName)

elab "vmem_ctrl_auto" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    let fn := target.getAppFn
    let args := target.getAppArgs
    let (rExpr, vcExpr, mExpr, isME, meErrTy) ←
      if fn.isConstOf ``VmemCtrlRel && args.size ≥ 4 then
        pure (args[0]!, args[1]!, args[3]!, false, none)
      else if fn.isConstOf ``VmemCtrlRelME && args.size ≥ 5 then
        pure (args[0]!, args[1]!, args[4]!, true, some args[2]!)
      else
        throwError "vmem_ctrl_auto: expected goal of form `VmemCtrlRel vc _` or `VmemCtrlRelME vc _`, got:\n  {target}"
    let (htag, hplat) ← findContextHypotheses .vmemCtrl
    let prf ← proveNonCap mExpr isME {
      htag, hplat, mode := .vmemCtrl, vmemR := some rExpr, vmemC := some vcExpr, meErrTy
    }
    goal.assign prf

/-- `derive_vmem_ctrl f₁ f₂ ...` proves mode-independent `VmemCtrlRel vc (fᵢ ...)`
    (or `VmemCtrlRelME`), memoizing shared helpers in `vmemCtrlExt`. -/
elab "derive_vmem_ctrl " ids:ident+ : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  for id in ids do
    liftTermElabM do
      let fnName ← realizeGlobalConstNoOverload id
      let info ← getConstInfo fnName
      let thmName := (`CheriProofs).str ("vmem_ctrl_" ++ fnName.getString!)
      if (← getEnv).contains thmName then
        modifyEnv fun env => vmemCtrlExt.addEntry env (fnName, thmName)
        return
      let (thmType, thmVal) ←
        withLocalDeclD `R (mkConst ``VmemRegions) fun rExpr => do
        let vcTy ← mkVmemContractTy rExpr
        withLocalDeclD `vc vcTy fun vcExpr =>
        withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
        withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
        forallTelescope info.type fun xs retTy => do
          let some (0, isME, meErrTy) ← classifyMonadicType retTy
            | throwError "derive_vmem_ctrl: `{fnName}` does not return `SailM` or `SailME` (returns {retTy})"
          let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
          let ctx : Ctx := {
            htag, hplat, mode := .vmemCtrl, vmemR := some rExpr, vmemC := some vcExpr,
            meErrTy, autoCache := true, failedCache := some failedRef
          }
          let goalTy ← mkRelGoal ctx appExpr isME
          let some unfolded ← unfoldDefinition? appExpr
            | throwError "derive_vmem_ctrl: cannot unfold `{fnName}`"
          let prf ← proveNonCap unfolded isME ctx
          let fullTy ← mkForallFVars (#[rExpr, vcExpr, htag, hplat] ++ xs) goalTy
          let fullVal ← mkLambdaFVars (#[rExpr, vcExpr, htag, hplat] ++ xs) prf
          return (fullTy, fullVal)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }
      modifyEnv fun env => vmemCtrlExt.addEntry env (fnName, thmName)

/-- Prove and cache mode-independent `VmemCtrlRel` for every non-privileged, non-capability,
    non-store, non-TLB-flush `execute_*` helper referenced in `LeanRV64D.Functions.execute`. -/
elab "derive_vmem_ctrl_execute" : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  let execInfo ← getConstInfo ``LeanRV64D.Functions.execute
  let some execVal := execInfo.value? | throwError "derive_vmem_ctrl_execute: execute has no body"
  let mut execFns : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for c in execVal.getUsedConstants do
    if c.getPrefix == `LeanRV64D.Functions && c.getString!.startsWith "execute_" && !seen.contains c then
      seen := seen.insert c
      execFns := execFns.push c
  let mut provedCount := 0
  let mut skipped : Array (Name × String) := #[]
  for fnName in execFns do
    if ctrlForbiddenFns.contains fnName then
      skipped := skipped.push (fnName, "forbidden")
      continue
    let env ← getEnv
    if (vmemCtrlExt.getState env).contains fnName then
      continue
    let ok ← liftTermElabM do
      try
        let info ← getConstInfo fnName
        let thmName := (`CheriProofs).str ("vmem_ctrl_" ++ fnName.getString!)
        if (← getEnv).contains thmName then
          modifyEnv fun env => vmemCtrlExt.addEntry env (fnName, thmName)
          return Except.ok ()
        let (thmType, thmVal) ←
          withLocalDeclD `R (mkConst ``VmemRegions) fun rExpr => do
          let vcTy ← mkVmemContractTy rExpr
          withLocalDeclD `vc vcTy fun vcExpr =>
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
          withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
          forallTelescope info.type fun xs retTy => do
            let some (0, isME, meErrTy) ← classifyMonadicType retTy
              | throwError "not SailM/SailME"
            let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
            let ctx : Ctx := {
              htag, hplat, mode := .vmemCtrl, vmemR := some rExpr, vmemC := some vcExpr,
              meErrTy, autoCache := true, failedCache := some failedRef
            }
            let goalTy ← mkRelGoal ctx appExpr isME
            let some unfolded ← unfoldDefinition? appExpr
              | throwError "cannot unfold"
            let prf ← proveNonCap unfolded isME ctx
            let fullTy ← mkForallFVars (#[rExpr, vcExpr, htag, hplat] ++ xs) goalTy
            let fullVal ← mkLambdaFVars (#[rExpr, vcExpr, htag, hplat] ++ xs) prf
            return (fullTy, fullVal)
        addDecl <| Declaration.thmDecl {
          name := thmName
          levelParams := info.levelParams
          type := thmType
          value := thmVal
        }
        modifyEnv fun env => vmemCtrlExt.addEntry env (fnName, thmName)
        return Except.ok ()
      catch e =>
        let msg ← e.toMessageData.toString
        return Except.error msg
    match ok with
    | .ok () => provedCount := provedCount + 1
    | .error msg => skipped := skipped.push (fnName, msg)
  if ← isTracingEnabledFor `CheriProofs.NonCapAuto then
    let mut lines := s!"derive_vmem_ctrl_execute: proved {provedCount}/{execFns.size}, skipped {skipped.size}:\n"
    for (n, m) in skipped do
      let firstLine := (m.splitOn "\n").headD m
      lines := lines ++ s!"  SKIP {n}: {firstLine}\n"
    logInfo lines

initialize registerTraceClass `CheriProofs.NonCapAuto

end NonCapAuto

end CheriProofs
