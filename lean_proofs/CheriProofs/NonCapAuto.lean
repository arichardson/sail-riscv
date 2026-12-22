import Lean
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
   definitionally satisfying the mode's writability guard (`isCapReg r = false` for `noncap_auto`,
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
  deriving BEq

private def relPrefix (mode : RelMode) (isME : Bool) : Name :=
  match mode, isME with
  | .nonCap, false => ``NonCapRel
  | .nonCap, true => ``NonCapRelME
  | .pureCtrl, false => ``PureCtrlRel
  | .pureCtrl, true => ``PureCtrlRelME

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

/-- Extract the head Sail function name from a theorem concluding `NonCapRel[ME]` / `PureCtrlRel[ME]` /
    `StateEq` / `PreservesCapState` / `PureSail`. -/
private def extractRuleKeyFor (mode : RelMode) (thmType : Expr) : MetaM Name := do
  forallTelescope thmType fun _ body => do
    let fn := body.getAppFn
    let args := body.getAppArgs
    let tag := if mode == .pureCtrl then "pure_ctrl_rule" else "noncap_rule"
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

/-! ### 3. Syntax-Directed Proof-Term Builder -/

private structure Ctx where
  htag : Expr
  hplat : Expr
  mode : RelMode := .nonCap
  hdu : Option Expr := none
  /-- Local monadic bindings (`let __do_jp := ...`) mapped to `(arity, isME, meErrTy, proofFVar)`. -/
  localProofs : Std.HashMap FVarId (Nat × Bool × Option Expr × Expr) := {}
  unfoldDepth : Nat := 0
  /-- Current `ε` when `isME = true` (i.e. inside `SailME ε _`). -/
  meErrTy : Option Expr := none
  /-- When true (inside `derive_noncap` / `derive_pure_ctrl`), automatically prove and cache
      `LeanRV64D.Functions.*` helpers into the active extension so every shared helper is proved at most once. -/
  autoCache : Bool := false
  failedCache : Option (IO.Ref (Std.HashSet Name)) := none
  inProgress : Std.HashSet Name := {}

private def tryMeta {α : Type} (x : MetaM α) : MetaM (Option α) :=
  try return some (← x) catch _ => return none

/-- Detect if `valTy` is `Except (Sail.Error exception ⊕ ε) α`, returning `some ε`. -/
private def extractExceptSumErr? (valTy : Expr) : MetaM (Option Expr) := do
  let v := valTy.consumeMData.headBeta
  if v.getAppFn.isConstOf ``Except && v.getAppArgs.size == 2 then
    let eArg := v.getAppArgs[0]!.consumeMData.headBeta
    if eArg.getAppFn.isConstOf ``Sum && eArg.getAppArgs.size == 2 then
      return some eArg.getAppArgs[1]!
  return none

/-- Extract `(arity, isME, meErrTy)` if `ty` is a (possibly curried) `SailM _` or `SailME ε _` type. -/
partial def classifyMonadicType (ty : Expr) : MetaM (Option (Nat × Bool × Option Expr)) := do
  forallTelescope ty fun xs body => do
    let b := body.consumeMData.headBeta
    let fn := b.getAppFn
    let args := b.getAppArgs
    if fn.isConstOf ``LeanRV64D.SailM && args.size ≥ 1 then
      if let some errTy ← extractExceptSumErr? args[args.size - 1]! then
        return some (xs.size, true, some errTy)
      return some (xs.size, false, none)
    if fn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSailM && args.size ≥ 1 then
      if let some errTy ← extractExceptSumErr? args[args.size - 1]! then
        return some (xs.size, true, some errTy)
      return some (xs.size, false, none)
    if fn.isConstOf ``LeanRV64D.SailME && args.size ≥ 2 then
      return some (xs.size, true, some args[0]!)
    if fn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSailME && args.size ≥ 5 then
      return some (xs.size, true, some args[3]!)
    let b' ← whnfR b
    let fn' := b'.getAppFn
    let args' := b'.getAppArgs
    if fn'.isConstOf ``EStateM && args'.size ≥ 1 then
      if let some errTy ← extractExceptSumErr? args'[args'.size - 1]! then
        return some (xs.size, true, some errTy)
      return some (xs.size, false, none)
    if fn'.isConstOf ``ExceptT && args'.size ≥ 3 then
      -- `SailME ε α` unfolds to `ExceptT (Sail.Error exception ⊕ ε) ...`
      let eArg := args'[0]!.consumeMData.headBeta
      if eArg.getAppFn.isConstOf ``Sum && eArg.getAppArgs.size == 2 then
        return some (xs.size, true, some eArg.getAppArgs[1]!)
      return some (xs.size, true, none)
    return none

/-- Wrapper around `mkAppOptM` (keeps default `smartUnfolding := true` for speed). -/
private def mkAppOptMSmart (declName : Name) (xs : Array (Option Expr)) : MetaM Expr :=
  mkAppOptM declName xs

/-- Prove a `Nat` width-bound side-condition (`w ≤ 2^64 - 16`) via local hyps,
    `vlewidth_bytesnumber_bound`, `decide`, or `omega`. -/
private def proveWidthBound (goalType : Expr) : MetaM Expr := do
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
    throwError "noncap_auto: failed to prove width bound:\n  {goalType}"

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

/-- Helper: construct `Functions.plat_enable_dirty_update = false`. -/
private def mkDirtyUpdateFalseTy : MetaM Expr :=
  mkEq (mkConst ``LeanRV64D.Functions.plat_enable_dirty_update) (mkConst ``Bool.false)

/-- Helper: construct `NonCapRel[ME] e` or `PureCtrlRel[ME] e` target type. -/
private def mkRelGoal (mode : RelMode) (e : Expr) (isME : Bool) : MetaM Expr :=
  mkAppM (relPrefix mode isME) #[e]

/-- Try applying a registered theorem `thmName` to prove `NonCapRel[ME] e` or `PureCtrlRel[ME] e`. -/
private def tryApplyRule (thmName : Name) (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM (Option Expr) := do
  let info ← getConstInfo thmName
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let thmExpr := mkConst thmName lvls
  let thmType := info.instantiateTypeLevelParams lvls
  let (mvars, _, concl) ← forallMetaTelescope thmType
  let hduTy ← mkDirtyUpdateFalseTy
  -- Fill `TagRamContract`, `PlatformExterns`, and `plat_enable_dirty_update = false` arguments eagerly
  for mv in mvars do
    let mvTy ← inferType mv
    if mvTy.isConstOf ``TagRamContract then
      let _ ← isDefEq mv ctx.htag
    else if mvTy.isConstOf ``PlatformExterns then
      let _ ← isDefEq mv ctx.hplat
    else if let some hdu := ctx.hdu then
      if ← isDefEq mvTy hduTy then
        let _ ← isDefEq mv hdu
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
  if !(← isDefEq expectedTarget e) then
    return none
  -- Discharge any unassigned `Prop` side-conditions (e.g., `width ≤ 2^64 - 16`)
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy ← instantiateMVars (← inferType mv)
      if ← isProp mvTy then
        let prf ← proveWidthBound mvTy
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

def unwrapLetFVar (e : Expr) : MetaM Expr := do
  let mut cur := e.consumeMData
  for _ in [:8] do
    if cur.isFVar then
      if let some ldecl := (← getLCtx).find? cur.fvarId! then
        if let some v := ldecl.value? then
          cur := v.consumeMData
          continue
    break
  return cur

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
private def tryLocalBoolContradiction? (e : Expr) (isME : Bool) (mode : RelMode := .nonCap) : MetaM (Option Expr) := do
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
                              let goalTy ← mkRelGoal mode e isME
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
                    let goalTy ← mkRelGoal mode e isME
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
      let shared? ← tryMeta <| withLetDecl n t v fun x => do
        let vCtx := { ctx with meErrTy := valErrTy }
        let pv ← forallTelescope t fun xs _ => do
          let vApp := (mkAppN v xs).headBeta
          let pb ← proveNonCap vApp valIsME vCtx
          mkLambdaFVars xs pb
        let pvTy ← forallTelescope t fun xs _ => do
          let g ← mkRelGoal ctx.mode (mkAppN x xs) valIsME
          mkForallFVars xs g
        withLetDecl (n.appendAfter (if ctx.mode == .pureCtrl then "_pc" else "_nc")) pvTy pv fun px => do
          let ctx' := { ctx with localProofs := ctx.localProofs.insert x.fvarId! (arity, valIsME, valErrTy, px) }
          let pb ← proveNonCap (b.instantiate1 x) isME ctx'
          mkLetFVars #[x, px] pb
      if let some p := shared? then
        return p
      let p ← proveNonCap (b.instantiate1 v) isME ctx
      let expected ← mkRelGoal ctx.mode e isME
      return mkApp2 (mkConst ``id [Level.zero]) expected p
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
          else throwError "noncap_auto: unexpected proj ForIn body type {bodyTy}"
        return ← if isME then mkAppOptMSmart (relName ctx.mode true "forIn_intRange") #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkAppOptMSmart (relName ctx.mode false "forIn_intRange") #[none, some col, some init, some bodyFn, some pb]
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
          else throwError "noncap_auto: unexpected proj ForIn' body type {bodyTy}"
        return ← if isME then mkAppOptMSmart (relName ctx.mode true "forIn'_intRange") #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkAppOptMSmart (relName ctx.mode false "forIn'_intRange") #[none, some col, some init, some bodyFn, some pb]
  -- 4. Constant head dispatch
  let some c := fn.constName?
    | throwError "noncap_auto: unsupported non-constant head in:\n  {e}"
  -- Strip trivial wrappers (`id`)
  if c == ``id && args.size ≥ 2 then
    return ← proveNonCap (mkAppN args[1]! args[2:]) isME ctx
  -- 4a. Monad combinators
  if c == ``Pure.pure || c == ``EStateM.pure || c == ``ExceptT.pure then
    let val := args[args.size - 1]!
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "pure") #[ctx.meErrTy, none, some val]
             else mkAppOptMSmart (relName ctx.mode false "pure") #[none, some val]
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
      return ← if isME then mkAppOptMSmart (relName ctx.mode true "bind_lift_sail_assert") #[ctx.meErrTy, none, some condExpr, some msgExpr, some f, some pf]
               else mkAppOptMSmart (relName ctx.mode false "bind_sail_assert") #[none, some condExpr, some msgExpr, some f, some pf]
    -- Special case: `get_sew_bytes () >>= f` injects `hb : b.toNat ≤ 2^64 - 16` into the local context
    if isGetSewBytes m isME then
      let pf ← withLocalDeclD `sew_b (mkConst ``Int) fun b => do
        let hbTy ← mkMaxWidthBound (← mkAppM ``Int.toNat #[b])
        withLocalDeclD `_hsew hbTy fun hb => do
          let body := (mkApp f b).headBeta
          let pb ← proveNonCap body isME ctx
          mkLambdaFVars #[b, hb] pb
      let spec := mkConst ``get_sew_bytes_spec
      return ← if isME then mkAppOptMSmart (relName ctx.mode true "bind_lift_spec") #[ctx.meErrTy, none, none, none, none, some f, some spec, some pf]
               else mkAppOptMSmart (relName ctx.mode false "bind_spec") #[none, none, none, none, some f, some spec, some pf]
    let pm ← proveNonCap m isME ctx
    let fTy ← inferType f
    let dom ← match fTy with
      | .forallE _ d _ _ => pure d
      | _ => do
        match ← whnfD fTy with
        | .forallE _ d _ _ => pure d
        | _ => throwError "noncap_auto: expected function type for bind continuation: {fTy}"
    let pf ← withLocalDeclD `x dom fun x => do
      let body := (mkApp f x).headBeta
      let pb ← proveNonCap body isME ctx
      mkLambdaFVars #[x] pb
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "bind") #[ctx.meErrTy, none, none, some m, some f, some pm, some pf]
             else mkAppOptMSmart (relName ctx.mode false "bind") #[none, none, some m, some f, some pm, some pf]
  if c == ``SeqRight.seqRight then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "seqRight") #[ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkAppOptMSmart (relName ctx.mode false "seqRight") #[none, none, some m1, some m2, some p1, some p2]
  if c == ``SeqLeft.seqLeft then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "seqLeft") #[ctx.meErrTy, none, none, some m1, some m2, some p1, some p2]
             else mkAppOptMSmart (relName ctx.mode false "seqLeft") #[none, none, some m1, some m2, some p1, some p2]
  if c == ``Functor.map then
    let fnArg := args[args.size - 2]!
    let m := args[args.size - 1]!
    let pm ← proveNonCap m isME ctx
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "map") #[ctx.meErrTy, none, none, some fnArg, some m, some pm]
             else mkAppOptMSmart (relName ctx.mode false "map") #[none, none, some fnArg, some m, some pm]
  if c == ``andM then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "andM") #[ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkAppOptMSmart (relName ctx.mode false "andM") #[some m1, some m2, some p1, some p2]
  if c == ``orM then
    let m1 := args[args.size - 2]!
    let m2 := args[args.size - 1]!
    let p1 ← proveNonCap m1 isME ctx
    let p2 ← proveNonCap m2 isME ctx
    return ← if isME then mkAppOptMSmart (relName ctx.mode true "orM") #[ctx.meErrTy, some m1, some m2, some p1, some p2]
             else mkAppOptMSmart (relName ctx.mode false "orM") #[some m1, some m2, some p1, some p2]
  if (c == ``LeanRV64D.SailME.run || c == ``PreSail.PreSailME.run) && !isME then
    let inner := args[args.size - 1]!
    let innerTy ← inferType inner
    let errTy? ← match ← classifyMonadicType innerTy with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveNonCap inner true { ctx with meErrTy := errTy? }
    return ← mkAppOptMSmart (relName ctx.mode true "run") #[errTy?, some inner, some pi]
  if (c == ``LeanRV64D.SailME.throw || c == ``PreSail.PreSailME.throw) && isME then
    let errVal := args[args.size - 1]!
    let eTy ← inferType e
    let retAlpha ← match (← whnfR eTy).getAppArgs with
      | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
    return ← mkAppOptMSmart (relName ctx.mode true "throw") #[ctx.meErrTy, retAlpha, some errVal]
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe || c == ``EStateM.throw then
    let errVal := args[args.size - 1]!
    let eTy ← inferType e
    let retAlpha ← match (← whnfR eTy).getAppArgs with
      | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
    let expected ← mkRelGoal ctx.mode e isME
    if isME then
      for cand in #[(relName ctx.mode true "throw_top"), (relName ctx.mode true "throw_error"), (relName ctx.mode true "monadExcept_throw")] do
        if let some p ← tryMeta (mkAppOptMSmart cand #[ctx.meErrTy, retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then
            return p
      return ← mkAppOptMSmart (relName ctx.mode true "throw_top") #[ctx.meErrTy, retAlpha, some errVal]
    else
      for cand in #[(relName ctx.mode false "throw_error"), (relName ctx.mode false "monadExcept_throw"), (relName ctx.mode false "throwThe_error")] do
        if let some p ← tryMeta (mkAppOptMSmart cand #[retAlpha, some errVal]) then
          if ← isDefEq (← inferType p) expected then
            return p
      return ← mkAppOptMSmart (relName ctx.mode false "throwThe_error") #[retAlpha, some errVal]
  if (c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift || c == ``ExceptT.lift) && isME then
    let inner := args[args.size - 1]!
    let pi ← proveNonCap inner false { ctx with meErrTy := none }
    return ← mkAppOptMSmart (relName ctx.mode true "lift") #[ctx.meErrTy, none, some inner, some pi]
  if c == ``ExceptT.map_error && isME then
    let inner := args[args.size - 2]!
    let innerTy ← inferType inner
    let innerErr? ← match ← classifyMonadicType innerTy with
      | some (_, true, et) => pure et
      | _ => pure none
    let pi ← proveNonCap inner true { ctx with meErrTy := innerErr? }
    return ← mkAppOptMSmart (relName ctx.mode true "map_error") #[innerErr?, ctx.meErrTy, none, some args[args.size - 1]!, some inner, some pi]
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
            return mkAppN (mkConst (relName ctx.mode true "ite_ctx")) #[errTy, mTyArgs[1]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkAppOptMSmart (relName ctx.mode true "ite_ctx") #[ctx.meErrTy, none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkAppN (mkConst (relName ctx.mode false "ite_ctx")) #[mTyArgs[0]!, condP, decInst, tBr, eBr, pt, pe]
        return ← mkAppOptMSmart (relName ctx.mode false "ite_ctx") #[none, some condP, some decInst, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkAppM (relName ctx.mode true "ite_ctx") #[pt, pe] else mkAppM (relName ctx.mode false "ite_ctx") #[pt, pe]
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
            return mkAppN (mkConst (relName ctx.mode true "dite")) #[errTy, mTyArgs[1]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkAppOptMSmart (relName ctx.mode true "dite") #[ctx.meErrTy, none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
      else
        if mFn.isConstOf ``LeanRV64D.SailM && mTyArgs.size == 1 then
          return mkAppN (mkConst (relName ctx.mode false "dite")) #[mTyArgs[0]!, condP, decInst, tFn, eFn, pt, pe]
        return ← mkAppOptMSmart (relName ctx.mode false "dite") #[none, some condP, some decInst, some tFn, some eFn, some pt, some pe]
    else
      return ← if isME then mkAppM (relName ctx.mode true "dite") #[pt, pe] else mkAppM (relName ctx.mode false "dite") #[pt, pe]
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
      return ← if isME then mkAppOptMSmart (relName ctx.mode true "cond_ctx") #[ctx.meErrTy, none, some bExpr, some tBr, some eBr, some pt, some pe]
               else mkAppOptMSmart (relName ctx.mode false "cond_ctx") #[none, some bExpr, some tBr, some eBr, some pt, some pe]
    else
      return ← if isME then mkAppM (relName ctx.mode true "cond_ctx") #[pt, pe] else mkAppM (relName ctx.mode false "cond_ctx") #[pt, pe]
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
        else throwError "noncap_auto: unexpected ForIn body type {bodyTy}"
      return ← if isME then mkAppOptMSmart (relName ctx.mode true "forIn_intRange") #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkAppOptMSmart (relName ctx.mode false "forIn_intRange") #[none, some col, some init, some bodyFn, some pb]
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
        else throwError "noncap_auto: unexpected ForIn' body type {bodyTy}"
      return ← if isME then mkAppOptMSmart (relName ctx.mode true "forIn'_intRange") #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
               else mkAppOptMSmart (relName ctx.mode false "forIn'_intRange") #[none, some col, some init, some bodyFn, some pb]
  -- 4d0. `internal_error` works in both `SailM` and `SailME` (instantiating `k_a := Except ...`)
  if c == ``LeanRV64D.Functions.internal_error then
    if isME then
      let kA := args[0]!.consumeMData.headBeta
      let retAlpha :=
        if kA.getAppFn.isConstOf ``Except && kA.getAppArgs.size == 2 then some kA.getAppArgs[1]! else none
      return ← mkAppOptMSmart (relName ctx.mode true "internal_error") #[ctx.meErrTy, retAlpha, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
    else
      let retAlpha := args[0]!
      return ← mkAppOptMSmart (relName ctx.mode false "internal_error") #[some retAlpha, some args[args.size - 3]!, some args[args.size - 2]!, some args[args.size - 1]!]
  -- 4d. Primitive Sail operations (`!isME`)
  if !isME then
    if c == ``LeanRV64D.readReg || c == ``PreSail.readReg then
      return ← mkAppM (relName ctx.mode false "readReg") #[args[args.size - 1]!]
    if c == ``LeanRV64D.sail_assert || c == ``PreSail.sail_assert || c == ``PreSail.assert then
      return ← mkAppM (relName ctx.mode false "sail_assert") #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.sailThrow || c == ``PreSail.sailThrow then
      let eTy ← inferType e
      let retAlpha ← match (← whnfR eTy).getAppArgs with
        | a => pure (if h : a.size > 0 then some a[a.size - 1] else none)
      return ← mkAppOptMSmart (relName ctx.mode false "sailThrow") #[retAlpha, some args[args.size - 1]!]
    if c == ``LeanRV64D.writeReg || c == ``PreSail.writeReg then
      let regExpr := args[args.size - 2]!
      let valExpr := args[args.size - 1]!
      let checkFn := if ctx.mode == .pureCtrl then ``isProtectedReg else ``isCapOrModeReg
      let check ← mkAppM checkFn #[regExpr]
      if ← isDefEq check (mkConst ``Bool.false) then
        let hnc ← mkEqRefl (mkConst ``Bool.false)
        let wrThm := if ctx.mode == .pureCtrl then ``PureCtrlRel.writeReg_unprotected else ``NonCapRel.writeReg_nonCap
        return ← mkAppM wrThm #[ctx.htag, regExpr, hnc, valExpr]
      else
        if let some hFalse ← tryLocalBoolContradiction? e isME ctx.mode then
          return hFalse
        let msg := if ctx.mode == .pureCtrl then "pure_ctrl_auto: REFUSED writeReg to protected or non-literal register"
                   else "noncap_auto: REFUSED writeReg to capability or non-literal register"
        throwError "{msg} `{regExpr}`"
    if c == ``LeanRV64D.Functions.wX then
      return ← mkAppM (relName ctx.mode false "wX") #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.wX_bits then
      return ← mkAppM (relName ctx.mode false "wX_bits") #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.set_next_pc then
      return ← mkAppM (relName ctx.mode false "set_next_pc") #[ctx.htag, args[0]!]
    if c == ``_root_.load_reservation then
      let cap ← mkAppM ``PlatformExterns.load_reservation_capState #[ctx.hplat, args[0]!]
      if ctx.mode == .pureCtrl then
        return ← mkAppM ``PreservesCapState.toPureCtrlRel_of_tlbEq #[cap, ← mkAppM ``PlatformExterns.load_reservation_tlbEq #[ctx.hplat, args[0]!]]
      return ← mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``_root_.cancel_reservation then
      let cap ← mkAppM ``PlatformExterns.cancel_reservation_capState #[ctx.hplat]
      if ctx.mode == .pureCtrl then
        return ← mkAppM ``PreservesCapState.toPureCtrlRel_of_tlbEq #[cap, ← mkAppM ``PlatformExterns.cancel_reservation_tlbEq #[ctx.hplat]]
      return ← mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``_root_.plat_term_write then
      let cap ← mkAppM ``PlatformExterns.plat_term_write_capState #[ctx.hplat, args[0]!]
      if ctx.mode == .pureCtrl then
        return ← mkAppM ``PreservesCapState.toPureCtrlRel_of_tlbEq #[cap, ← mkAppM ``PlatformExterns.plat_term_write_tlbEq #[ctx.hplat, args[0]!]]
      return ← mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``_root_.get_16_random_bits then
      let cap ← mkAppM ``PlatformExterns.get_16_random_bits_capState #[ctx.hplat]
      if ctx.mode == .pureCtrl then
        return ← mkAppM ``PreservesCapState.toPureCtrlRel_of_tlbEq #[cap, ← mkAppM ``PlatformExterns.get_16_random_bits_tlbEq #[ctx.hplat]]
      return ← mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``LeanRV64D.Functions.translateAddr && ctx.mode == .pureCtrl then
      if let some hdu := ctx.hdu then
        return ← mkAppM ``pureCtrlRel_translateAddr #[hdu, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.vmem_read then
      if ctx.mode == .pureCtrl then
        if let some hdu := ctx.hdu then
          return ← mkAppM ``pureCtrlRel_vmem_read #[hdu, ctx.hplat, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
      else
        return ← mkAppM ``nonCapRel_vmem_read #[ctx.htag, ctx.hplat, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
    if ctx.mode == .nonCap then
      if c == ``LeanRV64D.Functions.vmem_write then
        let w := args[2]!
        let hw ← proveWidthBound (← mkMaxWidthBound w)
        return ← mkAppM ``nonCapRel_vmem_write #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]
      if c == ``LeanRV64D.Functions.vmem_write_addr then
        let w := args[1]!
        let hw ← proveWidthBound (← mkMaxWidthBound w)
        return ← mkAppM ``nonCapRel_vmem_write_addr #[ctx.htag, ctx.hplat, args[0]!, w, hw, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
      if c == ``LeanRV64D.Functions.mem_write_value then
        let w := args[2]!
        let hw ← proveWidthBound (← mkMaxWidthBound w)
        return ← mkAppM ``NonCapRel.mem_write_value_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!]
      if c == ``LeanRV64D.Functions.mem_write_value_priv then
        let w := args[2]!
        let hw ← proveWidthBound (← mkMaxWidthBound w)
        return ← mkAppM ``NonCapRel.mem_write_value_priv_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]
      if c == ``LeanRV64D.Functions.mem_write_value_meta && args.size ≥ 9 then
        if ← isDefEq args[5]! (mkConst ``Bool.false) then
          let w := args[2]!
          let hw ← proveWidthBound (← mkMaxWidthBound w)
          return ← mkAppM ``NonCapRel.mem_write_value_meta_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[6]!, args[7]!, args[8]!]
      if c == ``LeanRV64D.Functions.mem_write_value_priv_meta && args.size ≥ 10 then
        if ← isDefEq args[6]! (mkConst ``Bool.false) then
          let w := args[2]!
          let hw ← proveWidthBound (← mkMaxWidthBound w)
          return ← mkAppM ``NonCapRel.mem_write_value_priv_meta_false #[ctx.htag, ctx.hplat, args[0]!, args[1]!, w, hw, args[3]!, args[4]!, args[5]!, args[7]!, args[8]!, args[9]!]
    if c == ``LeanRV64D.Functions.mem_write_ea then
      return ← mkAppM (if ctx.mode == .pureCtrl then ``StateEq.toPureCtrlRel else ``StateEq.toNonCapRel) #[← mkAppM ``stateEq_mem_write_ea #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!]]
    if c == ``LeanRV64D.Functions.mem_read then
      return ← mkAppM (if ctx.mode == .pureCtrl then ``StateEq.toPureCtrlRel else ``StateEq.toNonCapRel) #[← mkAppM ``stateEq_mem_read #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]]
    if c == ``LeanRV64D.Functions.mem_read_priv then
      return ← mkAppM (if ctx.mode == .pureCtrl then ``StateEq.toPureCtrlRel else ``StateEq.toNonCapRel) #[← mkAppM ``stateEq_mem_read_priv #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]]
    if c == ``PreSail.choose then
      return ← mkAppM (relName ctx.mode false "choose") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_unit || c == ``PreSail.undefined_unit then
      return ← mkAppM (relName ctx.mode false "undefined_unit") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bit || c == ``PreSail.undefined_bit then
      return ← mkAppM (relName ctx.mode false "undefined_bit") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bool || c == ``PreSail.undefined_bool then
      return ← mkAppM (relName ctx.mode false "undefined_bool") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_int || c == ``PreSail.undefined_int then
      return ← mkAppM (relName ctx.mode false "undefined_int") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_nat || c == ``PreSail.undefined_nat then
      return ← mkAppM (relName ctx.mode false "undefined_nat") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_string || c == ``PreSail.undefined_string then
      return ← mkAppM (relName ctx.mode false "undefined_string") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_bitvector || c == ``PreSail.undefined_bitvector then
      return ← mkAppM (relName ctx.mode false "undefined_bitvector") #[args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_range || c == ``PreSail.undefined_range then
      return ← mkAppM (relName ctx.mode false "undefined_range") #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.undefined_vector || c == ``PreSail.undefined_vector then
      return ← mkAppM (relName ctx.mode false "undefined_vector") #[args[args.size - 2]!, args[args.size - 1]!]
    if c == ``LeanRV64D.internal_pick || c == ``PreSail.internal_pick then
      return ← mkAppM (relName ctx.mode false "internal_pick") #[args[args.size - 1]!]
    if c == ``PreSail.sail_barrier || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_barrier then
      return ← mkAppM (relName ctx.mode false "sail_barrier") #[args[args.size - 1]!]
    if c == ``PreSail.sail_cache_op || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_cache_op then
      return ← mkAppM (relName ctx.mode false "sail_cache_op") #[args[args.size - 1]!]
    if c == ``PreSail.sail_tlbi || c == ``LeanRV64D.ConcurrencyInterfaceV1.sail_tlbi then
      return ← mkAppM (relName ctx.mode false "sail_tlbi") #[args[args.size - 1]!]
    if c == ``PreSail.readRegRef then
      return ← mkAppM (relName ctx.mode false "readRegRef") #[args[args.size - 1]!]
    if c == ``PreSail.reg_deref then
      return ← mkAppM (relName ctx.mode false "reg_deref") #[args[args.size - 1]!]
    if c == ``PreSail.get_cycle_count then
      return ← mkAppM (relName ctx.mode false "get_cycle_count") #[args[args.size - 1]!]
  -- 4e. Fail-closed blacklist check BEFORE rule lookup / unfolding
  let activeForbidden := if ctx.mode == .pureCtrl then ctrlForbiddenFns else forbiddenFns
  if activeForbidden.contains c then
    if let some hFalse ← tryLocalBoolContradiction? e isME ctx.mode then
      return hFalse
    let msg := if ctx.mode == .pureCtrl then "pure_ctrl_auto: REFUSED forbidden control/RAM/capability function"
               else "noncap_auto: REFUSED forbidden capability-sensitive function"
    throwError "{msg} `{c}`"
  -- 4f. Registered rule / built-in rule lookup (O(1))
  let env ← getEnv
  let rule? :=
    if ctx.mode == .pureCtrl then
      (pureCtrlExt.getState env)[c]?.orElse (fun _ => builtinPureCtrlRules[c]?)
    else
      (nonCapExt.getState env)[c]?.orElse (fun _ => builtinRules[c]?)
  if let some thmName := rule? then
    if let some prf ← tryApplyRule thmName e isME ctx then
      return prf
  -- 4g. Pattern-match (`*.match_N`) unfolding via direct delta instantiation + syntactic `@id` type annotation
  if ← Meta.isMatcher c then
    if let some info := env.find? c then
      if let some val := info.value? then
        let e' := (mkAppN (val.instantiateLevelParams info.levelParams fn.constLevels!) args).headBeta
        let prf ← proveNonCap e' isME ctx
        let expected ← mkRelGoal ctx.mode e isME
        return mkApp2 (mkConst ``id [Level.zero]) expected prf
  -- 4h0. Equality transport (`Eq.rec`, `Eq.ndrec`, `Eq.ndrec_symm`)
  if (c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm) && args.size ≥ 6 then
    let lvls := fn.constLevels!
    let propLvls := Level.zero :: lvls.tail!
    let alpha := args[0]!
    let lhs := args[1]!
    let oldMotive := args[2]!
    let reflVal := args[3]!
    let rhs := args[4]!
    let eqPrf := args[5]!
    let extra := args[6:].toArray
    let eqArg :=
      if c == ``Eq.ndrec_symm then mkAppN (mkConst ``Eq.symm lvls.tail!) #[alpha, rhs, lhs, eqPrf]
      else eqPrf
    let mkEAbs (x h : Expr) (extArgs : Array Expr) : Expr :=
      let hArg :=
        if c == ``Eq.ndrec_symm then mkAppN (mkConst ``Eq.symm lvls.tail!) #[alpha, lhs, x, h]
        else h
      mkAppN (mkAppN (mkConst c lvls) #[alpha, lhs, oldMotive, reflVal, x, hArg]) extArgs
    if extra.isEmpty then
      let newMotive ← withLocalDeclD `_x alpha fun x => do
        withLocalDeclD `_h (← mkEq lhs x) fun h => do
          let g ← mkRelGoal ctx.mode (mkEAbs x h #[]) isME
          mkLambdaFVars #[x, h] g
      let newRefl ← proveNonCap reflVal.headBeta isME ctx
      return mkAppN (mkConst ``Eq.rec propLvls) #[alpha, lhs, newMotive, newRefl, rhs, eqArg]
    else
      let mut monadicExtInfo : Array (Nat × Nat × Bool × Option Expr) := #[]
      for j in [:extra.size] do
        let extTy ← inferType extra[j]!
        if let some (arity, extIsME, extErrTy) ← classifyMonadicType extTy then
          monadicExtInfo := monadicExtInfo.push (j, arity, extIsME, extErrTy)
      let mkMRetTy (x h : Expr) : Expr :=
        if c == ``Eq.rec then (mkApp2 oldMotive x h).headBeta else (mkApp oldMotive x).headBeta
      let newMotive ← withLocalDeclD `_x alpha fun x => do
        withLocalDeclD `_h (← mkEq lhs x) fun h => do
          forallBoundedTelescope (mkMRetTy x h) (some extra.size) fun extVars _ => do
            let mut hypSpecs : Array (Name × Expr) := #[]
            for j in [:extVars.size] do
              let extTy ← inferType extVars[j]!
              if let some (_arity, extIsME, _extErrTy) ← classifyMonadicType extTy then
                let hypTy ← forallTelescope extTy fun ys _ => do
                  mkForallFVars ys (← mkRelGoal ctx.mode (mkAppN extVars[j]! ys) extIsME)
                hypSpecs := hypSpecs.push (`_hext, hypTy)
            let g ← mkRelGoal ctx.mode (mkEAbs x h extVars) isME
            let body ← withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars =>
              mkForallFVars (extVars ++ hypVars) g
            mkLambdaFVars #[x, h] body
      let reflEq := mkAppN (mkConst ``Eq.refl lvls.tail!) #[alpha, lhs]
      let newRefl ← forallBoundedTelescope (mkMRetTy lhs reflEq) (some extra.size) fun extVars _ => do
        let mut hypSpecs : Array (Name × Expr) := #[]
        for j in [:extVars.size] do
          let extTy ← inferType extVars[j]!
          if let some (_arity, extIsME, _extErrTy) ← classifyMonadicType extTy then
            let hypTy ← forallTelescope extTy fun ys _ => do
              mkForallFVars ys (← mkRelGoal ctx.mode (mkAppN extVars[j]! ys) extIsME)
            hypSpecs := hypSpecs.push (`_hext, hypTy)
        withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars => do
          let mut branchLP := ctx.localProofs
          for k in [:monadicExtInfo.size] do
            let (extIdx, arity, extIsME, extErrTy) := monadicExtInfo[k]!
            branchLP := branchLP.insert extVars[extIdx]!.fvarId! (arity, extIsME, extErrTy, hypVars[k]!)
          let prf ← proveNonCap (mkAppN reflVal extVars).headBeta isME { ctx with localProofs := branchLP }
          mkLambdaFVars (extVars ++ hypVars) prf
      let mut res := mkAppN (mkConst ``Eq.rec propLvls) #[alpha, lhs, newMotive, newRefl, rhs, eqArg]
      res := mkAppN res extra
      for (extIdx, _, extIsME, extErrTy) in monadicExtInfo do
        let extVal := extra[extIdx]!
        let extValTy ← inferType extVal
        let extPrf ← forallTelescope extValTy fun ys _ => do
          let prf ← proveNonCap (mkAppN extVal ys).headBeta extIsME { ctx with meErrTy := extErrTy }
          mkLambdaFVars ys prf
        res := mkApp res extPrf
      return res
  -- 4h1. Direct `T.casesOn` proof-term synthesis (order: params, motive, indices, major, minors, extra)
  if isCasesOnRecursor env c then
    let indName := c.getPrefix
    if let some (.inductInfo indVal) := env.find? indName then
      let numParams := indVal.numParams
      let numIndices := indVal.numIndices
      let numCtors := indVal.numCtors
      let motiveIdx := numParams
      let majorIdx := numParams + 1 + numIndices
      let minorsStart := majorIdx + 1
      if args.size ≥ minorsStart + numCtors then
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let indices := args[numParams + 1 : majorIdx].toArray
        let major := args[majorIdx]!
        let minors := args[minorsStart : minorsStart + numCtors].toArray
        let extra := args[minorsStart + numCtors :].toArray
        let oldMotiveTy ← inferType oldMotive
        let mut monadicExtInfo : Array (Nat × Nat × Bool × Option Expr) := #[]
        let newMotive ← forallTelescope oldMotiveTy fun mVars _ => do
          if extra.isEmpty then
            let eAbstract := mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)
            let g ← mkRelGoal ctx.mode eAbstract isME
            mkLambdaFVars mVars g
          else
            let mRetTy := (mkAppN oldMotive mVars).headBeta
            forallBoundedTelescope mRetTy (some extra.size) fun extVars _ => do
              let mut hypSpecs : Array (Name × Expr) := #[]
              for j in [:extVars.size] do
                let extTy ← inferType extVars[j]!
                if let some (_arity, extIsME, _extErrTy) ← classifyMonadicType extTy then
                  let hypTy ← forallTelescope extTy fun ys _ => do
                    mkForallFVars ys (← mkRelGoal ctx.mode (mkAppN extVars[j]! ys) extIsME)
                  hypSpecs := hypSpecs.push (`_hext, hypTy)
              let eAbstract := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)) extVars
              let g ← mkRelGoal ctx.mode eAbstract isME
              let body ← withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars =>
                mkForallFVars (extVars ++ hypVars) g
              mkLambdaFVars mVars body
        if !extra.isEmpty then
          for j in [:extra.size] do
            let extTy ← inferType extra[j]!
            if let some (arity, extIsME, extErrTy) ← classifyMonadicType extTy then
              monadicExtInfo := monadicExtInfo.push (j, arity, extIsME, extErrTy)
        let numExt := extra.size
        let numHyps := monadicExtInfo.size
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numCtors] do
          let minorExpr := minors[i]!
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType
            | throwError "noncap_auto: unexpected casesOn type for `{c}`"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let numLead := allVars.size - numExt - numHyps
            let fields := allVars[:numLead]
            let extVarsInMinor := allVars[numLead : numLead + numExt]
            let hypVarsInMinor := allVars[numLead + numExt :]
            let mut branchLP := ctx.localProofs
            for k in [:numHyps] do
              let (extIdx, arity, extIsME, extErrTy) := monadicExtInfo[k]!
              branchLP := branchLP.insert extVarsInMinor[extIdx]!.fvarId! (arity, extIsME, extErrTy, hypVarsInMinor[k]!)
            let branchBody := (mkAppN (mkAppN minorExpr fields) extVarsInMinor).headBeta
            let prf ← proveNonCap branchBody isME { ctx with localProofs := branchLP }
            mkLambdaFVars allVars prf
          newMinors := newMinors.push newMinor
          curType := restTy.instantiate1 newMinor
        let mut res := mkAppN headPrefix newMinors
        if !extra.isEmpty then
          res := mkAppN res extra
          for (extIdx, _, extIsME, extErrTy) in monadicExtInfo do
            let extVal := extra[extIdx]!
            let extValTy ← inferType extVal
            let extPrf ← forallTelescope extValTy fun ys _ => do
              let prf ← proveNonCap (mkAppN extVal ys).headBeta extIsME { ctx with meErrTy := extErrTy }
              mkLambdaFVars ys prf
            res := mkApp res extPrf
        return res
  -- 4h2. Direct `T.rec` proof-term synthesis (order: params, motive, minors, indices, major, extra)
  if let some (.recInfo recVal) := env.find? c then
    if recVal.numMotives == 1 && !recVal.k then
      let numParams := recVal.numParams
      let numMinors := recVal.numMinors
      let numIndices := recVal.numIndices
      let motiveIdx := numParams
      let minorsStart := numParams + 1
      let indicesStart := minorsStart + numMinors
      let majorIdx := indicesStart + numIndices
      if args.size ≥ majorIdx + 1 then
        let lvls := fn.constLevels!
        let propLvls := Level.zero :: lvls.tail!
        let params := args[:numParams].toArray
        let oldMotive := args[motiveIdx]!
        let minors := args[minorsStart : indicesStart].toArray
        let indices := args[indicesStart : majorIdx].toArray
        let major := args[majorIdx]!
        let extra := args[majorIdx + 1 :].toArray
        let oldMotiveTy ← inferType oldMotive
        let mut monadicExtInfo : Array (Nat × Nat × Bool × Option Expr) := #[]
        let newMotive ← forallTelescope oldMotiveTy fun mVars _ => do
          if extra.isEmpty then
            let eAbstract := mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ minors ++ mVars)
            let g ← mkRelGoal ctx.mode eAbstract isME
            mkLambdaFVars mVars g
          else
            let mRetTy := (mkAppN oldMotive mVars).headBeta
            forallBoundedTelescope mRetTy (some extra.size) fun extVars _ => do
              let mut hypSpecs : Array (Name × Expr) := #[]
              for j in [:extVars.size] do
                let extTy ← inferType extVars[j]!
                if let some (_arity, extIsME, _extErrTy) ← classifyMonadicType extTy then
                  let hypTy ← forallTelescope extTy fun ys _ => do
                    mkForallFVars ys (← mkRelGoal ctx.mode (mkAppN extVars[j]! ys) extIsME)
                  hypSpecs := hypSpecs.push (`_hext, hypTy)
              let eAbstract := mkAppN (mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ minors ++ mVars)) extVars
              let g ← mkRelGoal ctx.mode eAbstract isME
              let body ← withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars =>
                mkForallFVars (extVars ++ hypVars) g
              mkLambdaFVars mVars body
        if !extra.isEmpty then
          for j in [:extra.size] do
            let extTy ← inferType extra[j]!
            if let some (arity, extIsME, extErrTy) ← classifyMonadicType extTy then
              monadicExtInfo := monadicExtInfo.push (j, arity, extIsME, extErrTy)
        let numExt := extra.size
        let numHyps := monadicExtInfo.size
        let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive])
        let mut newMinors : Array Expr := #[]
        let mut curType ← inferType headPrefix
        for i in [:numMinors] do
          let minorExpr := minors[i]!
          curType ← whnfD curType
          let .forallE _ minorExpectedTy restTy _ := curType
            | throwError "noncap_auto: unexpected rec type for `{c}`"
          let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
            let numLead := allVars.size - numExt - numHyps
            let fields := allVars[:numLead]
            let extVarsInMinor := allVars[numLead : numLead + numExt]
            let hypVarsInMinor := allVars[numLead + numExt :]
            let mut branchLP := ctx.localProofs
            for k in [:numHyps] do
              let (extIdx, arity, extIsME, extErrTy) := monadicExtInfo[k]!
              branchLP := branchLP.insert extVarsInMinor[extIdx]!.fvarId! (arity, extIsME, extErrTy, hypVarsInMinor[k]!)
            let branchBody := (mkAppN (mkAppN minorExpr fields) extVarsInMinor).headBeta
            let prf ← proveNonCap branchBody isME { ctx with localProofs := branchLP }
            mkLambdaFVars allVars prf
          newMinors := newMinors.push newMinor
          curType := restTy.instantiate1 newMinor
        let mut res := mkAppN (mkAppN headPrefix newMinors) (indices ++ #[major])
        if !extra.isEmpty then
          res := mkAppN res extra
          for (extIdx, _, extIsME, extErrTy) in monadicExtInfo do
            let extVal := extra[extIdx]!
            let extValTy ← inferType extVal
            let extPrf ← forallTelescope extValTy fun ys _ => do
              let prf ← proveNonCap (mkAppN extVal ys).headBeta extIsME { ctx with meErrTy := extErrTy }
              mkLambdaFVars ys prf
            res := mkApp res extPrf
        return res
  -- 4i. Bottom-up auto-caching + transparent unfolding of helper Sail functions
  if let some (.defnInfo dinfo) := env.find? c then
    if ctx.autoCache && c.getPrefix == `LeanRV64D.Functions && !c.isInternal && !ctx.inProgress.contains c then
      let alreadyFailed ← match ctx.failedCache with
        | some ref => pure ((← ref.get).contains c)
        | none => pure false
      let alreadyCached :=
        if ctx.mode == .pureCtrl then (pureCtrlExt.getState env).contains c
        else (nonCapExt.getState env).contains c
      if !alreadyFailed && !alreadyCached then
        let cached? ← tryMeta <| withLCtx {} {} do
          let hduTy ← mkDirtyUpdateFalseTy
          let buildHelper (hduOpt : Option Expr) (prefixBinds : Array Expr) := do
            withLocalDeclD `htag (mkConst ``TagRamContract) fun htag' =>
            withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat' =>
            forallTelescope dinfo.type fun xs retTy => do
              let some (0, hIsME, hErrTy) ← classifyMonadicType retTy | throwError "not monadic"
              let appExpr := mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs
              let goalTy ← mkRelGoal ctx.mode appExpr hIsME
              let some unfolded ← unfoldDefinition? appExpr | throwError "cannot unfold"
              let hCtx : Ctx := {
                htag := htag', hplat := hplat', mode := ctx.mode, hdu := hduOpt,
                meErrTy := hErrTy, autoCache := true,
                failedCache := ctx.failedCache, inProgress := ctx.inProgress.insert c
              }
              let prf ← proveNonCap unfolded hIsME hCtx
              let allBinds := prefixBinds ++ #[htag', hplat'] ++ xs
              let fullTy ← mkForallFVars allBinds goalTy
              let fullVal ← mkLambdaFVars allBinds prf
              return (fullTy, fullVal)
          if ctx.mode == .pureCtrl then
            withLocalDeclD `hdu hduTy fun hdu' => buildHelper (some hdu') #[hdu']
          else
            buildHelper none #[]
        match cached? with
        | some (fullTy, fullVal) =>
          let pfx := if ctx.mode == .pureCtrl then "pure_ctrl_auto_" else "noncap_auto_"
          let thmName := (`CheriProofs).str (pfx ++ c.getString!)
          if !(← getEnv).contains thmName then
            addDecl <| Declaration.thmDecl {
              name := thmName
              levelParams := dinfo.levelParams
              type := fullTy
              value := fullVal
            }
          modifyEnv fun env =>
            if ctx.mode == .pureCtrl then pureCtrlExt.addEntry env (c, thmName)
            else nonCapExt.addEntry env (c, thmName)
          if let some prf ← tryApplyRule thmName e isME ctx then
            return prf
        | none =>
          if let some ref := ctx.failedCache then
            ref.modify (·.insert c)
    if ctx.unfoldDepth < 16 then
      if let some e' ← unfoldDefinition? e then
        let prf ← proveNonCap e' isME { ctx with unfoldDepth := ctx.unfoldDepth + 1 }
        let expected ← mkRelGoal ctx.mode e isME
        return mkApp2 (mkConst ``id [Level.zero]) expected prf
  throwError "noncap_auto: cannot discharge `{c}` (depth={ctx.unfoldDepth}) in:\n  {e}"

/-! ### 4. `noncap_auto` Tactic and `derive_noncap` Command -/

/-- Find local hypotheses of type `TagRamContract` and `PlatformExterns`. -/
def findContextHypotheses : MetaM (Expr × Expr) := do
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
    | throwError "noncap_auto: missing `TagRamContract` hypothesis in local context"
  let some hplat := hplat?
    | throwError "noncap_auto: missing `PlatformExterns` hypothesis in local context"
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
          let goalTy ← mkRelGoal .nonCap appExpr isME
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
            let goalTy ← mkRelGoal .nonCap appExpr isME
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

/-- Find local hypothesis of type `Functions.plat_enable_dirty_update = false`. -/
private def findDirtyUpdateHyp : MetaM Expr := do
  let hduTy ← mkDirtyUpdateFalseTy
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← isDefEq ldecl.type hduTy then
        return ldecl.toExpr
  throwError "pure_ctrl_auto: missing `Functions.plat_enable_dirty_update = false` hypothesis in local context"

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
    let hdu ← findDirtyUpdateHyp
    let (htag, hplat) ← findContextHypotheses
    let prf ← proveNonCap mExpr isME { htag, hplat, mode := .pureCtrl, hdu := some hdu, meErrTy }
    goal.assign prf

/-- `derive_pure_ctrl f₁ f₂ ...` proves `PureCtrlRel (fᵢ ...)` (or `PureCtrlRelME`) under Svade
    (`plat_enable_dirty_update = false`), memoizing shared helpers in `pureCtrlExt`. -/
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
      let (thmType, thmVal) ← do
        let hduTy ← mkDirtyUpdateFalseTy
        withLocalDeclD `hdu hduTy fun hdu =>
        withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
        withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
        forallTelescope info.type fun xs retTy => do
          let some (0, isME, meErrTy) ← classifyMonadicType retTy
            | throwError "derive_pure_ctrl: `{fnName}` does not return `SailM` or `SailME` (returns {retTy})"
          let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
          let goalTy ← mkRelGoal .pureCtrl appExpr isME
          let some unfolded ← unfoldDefinition? appExpr
            | throwError "derive_pure_ctrl: cannot unfold `{fnName}`"
          let prf ← proveNonCap unfolded isME {
            htag, hplat, mode := .pureCtrl, hdu := some hdu,
            meErrTy, autoCache := true, failedCache := some failedRef
          }
          let fullTy ← mkForallFVars (#[hdu, htag, hplat] ++ xs) goalTy
          let fullVal ← mkLambdaFVars (#[hdu, htag, hplat] ++ xs) prf
          return (fullTy, fullVal)
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := info.levelParams
        type := thmType
        value := thmVal
      }
      modifyEnv fun env => pureCtrlExt.addEntry env (fnName, thmName)

/-- Prove and cache `PureCtrlRel` for every non-privileged, non-capability, non-store,
    non-TLB-flush `execute_*` helper referenced in `LeanRV64D.Functions.execute`. -/
elab "derive_pure_ctrl_execute" : command => do
  let failedRef ← IO.mkRef (∅ : Std.HashSet Name)
  let execInfo ← getConstInfo ``LeanRV64D.Functions.execute
  let some execVal := execInfo.value? | throwError "derive_pure_ctrl_execute: execute has no body"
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
    if (pureCtrlExt.getState env).contains fnName then
      continue
    let ok ← liftTermElabM do
      try
        let info ← getConstInfo fnName
        let thmName := (`CheriProofs).str ("pure_ctrl_" ++ fnName.getString!)
        if (← getEnv).contains thmName then
          modifyEnv fun env => pureCtrlExt.addEntry env (fnName, thmName)
          return Except.ok ()
        let (thmType, thmVal) ← do
          let hduTy ← mkDirtyUpdateFalseTy
          withLocalDeclD `hdu hduTy fun hdu =>
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag =>
          withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat =>
          forallTelescope info.type fun xs retTy => do
            let some (0, isME, meErrTy) ← classifyMonadicType retTy
              | throwError "not SailM/SailME"
            let appExpr := mkAppN (mkConst fnName (info.levelParams.map Level.param)) xs
            let goalTy ← mkRelGoal .pureCtrl appExpr isME
            let some unfolded ← unfoldDefinition? appExpr
              | throwError "cannot unfold"
            let prf ← proveNonCap unfolded isME {
              htag, hplat, mode := .pureCtrl, hdu := some hdu,
              meErrTy, autoCache := true, failedCache := some failedRef
            }
            let fullTy ← mkForallFVars (#[hdu, htag, hplat] ++ xs) goalTy
            let fullVal ← mkLambdaFVars (#[hdu, htag, hplat] ++ xs) prf
            return (fullTy, fullVal)
        addDecl <| Declaration.thmDecl {
          name := thmName
          levelParams := info.levelParams
          type := thmType
          value := thmVal
        }
        modifyEnv fun env => pureCtrlExt.addEntry env (fnName, thmName)
        return Except.ok ()
      catch e =>
        let msg ← e.toMessageData.toString
        return Except.error msg
    match ok with
    | .ok () => provedCount := provedCount + 1
    | .error msg => skipped := skipped.push (fnName, msg)
  if ← isTracingEnabledFor `CheriProofs.NonCapAuto then
    let mut lines := s!"derive_pure_ctrl_execute: proved {provedCount}/{execFns.size}, skipped {skipped.size}:\n"
    for (n, m) in skipped do
      let firstLine := (m.splitOn "\n").headD m
      lines := lines ++ s!"  SKIP {n}: {firstLine}\n"
    logInfo lines

initialize registerTraceClass `CheriProofs.NonCapAuto

end NonCapAuto

end CheriProofs
