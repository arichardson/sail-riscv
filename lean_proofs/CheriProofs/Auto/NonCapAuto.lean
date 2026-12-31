import Lean
import CheriProofs.Auto.SailAuto
import CheriProofs.Auto.NonCapEffect

/-!
# Fast-Path Effect Automation (`NonCapAuto`)

Syntax-directed, zero-backtracking `MetaM` proof-term builder for `NonCapRel` /
`NonCapRelME` (`noncap_auto`, `@[noncap_rule]`, `derive_noncap`, `derive_noncap_execute`).

## Design

1. **Zero pure unfolding**: arguments to `pure`, `wX_bits`, `writeReg`, arithmetic, softfloat,
   crypto, and vector lane calculations are never traversed or unfolded.
2. **Linear join-point sharing**: `do`-block join points (`let __do_jp := fun ... => <SailM>`)
   are proved once and bound with a local `let` in the proof term so proof size stays linear
   in the AST size.
3. **Direct `casesOn` proof synthesis**: pattern matches (`match`, `casesOn`, `ite`, `dite`, `cond`)
   construct a `T.casesOn` proof term over an abstracted relational motive with zero tactic
   backtracking.
4. **Bottom-up memoization**: `@[noncap_rule]` / `derive_noncap` register proved theorems in a
   persistent environment extension so shared helpers are proved once and reused in O(1).
5. **Fail-closed safety guard**: capability-register and tagged-memory writers (`wX_full`, `wY`,
   `wY_bits`, `write_ram`, `write_tag_bool`, `write_ylen_csr*`, `handle_csr_op`, `execute_MRET`,
   `execute_SRET`, etc.) are explicitly blacklisted, and `writeReg` refuses any register not
   definitionally satisfying `isCapOrModeReg r = false`.
-/

namespace CheriProofs

open Lean Meta Elab Tactic Command
open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1

/-! ### 1. Persistent `@[noncap_rule]` Rule Table -/

namespace NonCapAuto

private def relPrefix (isME : Bool) : Name :=
  if isME then ``NonCapRelME else ``NonCapRel

private def relName (isME : Bool) (suffix : String) : Name :=
  (relPrefix isME).str suffix

/-- Built-in pre-proved rules for `noncap_auto`. -/
private def builtinRules : Std.HashMap Name Name :=
  Std.HashMap.ofList [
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
    (``LeanRV64D.Functions.capBoundsInfinite, ``pureSail_capBoundsInfinite),
    (``LeanRV64D.Functions.translateAddr, ``nonCapRel_translateAddr),
    (``LeanRV64D.Functions.mmio_write, ``capState_mmio_write)
  ]

/-- Maps a Sail function name to a proved theorem concluding `NonCapRel` / `StateEq` / `PreservesCapState` / `PureSail`. -/
initialize nonCapExt : SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries =>
      entries.foldl (init := {}) fun acc arr =>
        arr.foldl (init := acc) fun m (k, v) => m.insert k v
    addEntryFn := fun m (k, v) => m.insert k v
  }

/-- Extract the head Sail function name from a theorem concluding `NonCapRel[ME]` /
    `StateEq` / `PreservesCapState` / `PureSail`. -/
private def extractRuleKey (thmType : Expr) : MetaM Name := do
  forallTelescope thmType fun _ body => do
    let fn := body.getAppFn
    let args := body.getAppArgs
    let some c := fn.constName? | throwError "noncap_rule: conclusion head is not a constant: {body}"
    let target ←
      if c == ``NonCapRel || c == ``StateEq || c == ``PreservesCapState || c == ``PureSail then
        if h : args.size ≥ 2 then pure args[1] else throwError "noncap_rule: malformed {body}"
      else if c == ``NonCapRelME then
        if h : args.size ≥ 3 then pure args[2] else throwError "noncap_rule: malformed {body}"
      else
        throwError "noncap_rule: unsupported conclusion predicate `{c}` in {body}"
    let some sailFn := target.consumeMData.getAppFn.constName?
      | throwError "noncap_rule: target expression head is not a constant: {target}"
    return sailFn

initialize registerBuiltinAttribute {
  name := `noncap_rule
  descr := "Register a NonCapRel/StateEq/PreservesCapState/PureSail theorem for NonCapAuto"
  add := fun declName _ _ => do
    let info ← getConstInfo declName
    let key ← MetaM.run' (extractRuleKey info.type)
    modifyEnv fun env => nonCapExt.addEntry env (key, declName)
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

/-! ### 3. Syntax-Directed Proof-Term Builder -/

private structure Ctx where
  htag : Expr
  hplat : Expr
  /-- Local monadic bindings (`let __do_jp := ...`) mapped to `(arity, isME, meErrTy, proofFVar)`. -/
  localProofs : Std.HashMap FVarId (Nat × Bool × Option Expr × Expr) := {}
  unfoldDepth : Nat := 0
  /-- Current `ε` when `isME = true` (i.e. inside `SailME ε _`). -/
  meErrTy : Option Expr := none
  /-- When true (inside `derive_*`), automatically prove and cache `LeanRV64D.Functions.*`
      helpers into `nonCapExt` so every shared helper is proved at most once. -/
  autoCache : Bool := false
  failedCache : Option (IO.Ref (Std.HashSet Name)) := none
  inProgress : Std.HashSet Name := {}

export SailAuto (tryMeta extractExceptSumErr? classifyMonadicType unwrapLetFVar)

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

/-- Helper: construct `NonCapRel[ME] e`. -/
private def mkRelGoal (_ctx : Ctx) (e : Expr) (isME : Bool) : MetaM Expr :=
  mkAppM (relPrefix isME) #[e]

private def mkRelAppOpt (_ctx : Ctx) (isME : Bool) (suffix : String) (args : Array (Option Expr)) : MetaM Expr :=
  mkAppOptM (relName isME suffix) args

private def mkRelApp (_ctx : Ctx) (isME : Bool) (suffix : String) (args : Array Expr) : MetaM Expr :=
  mkAppM (relName isME suffix) args

private def mkRelAppN (_ctx : Ctx) (isME : Bool) (suffix : String) (args : Array Expr) : Expr :=
  mkAppN (mkConst (relName isME suffix)) args

/-- Try applying a registered theorem `thmName` to prove `NonCapRel[ME]`. -/
private def tryApplyRule (thmName : Name) (e : Expr) (isME : Bool) (ctx : Ctx) : MetaM (Option Expr) := do
  let info ← getConstInfo thmName
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let thmExpr := mkConst thmName lvls
  let thmType := info.instantiateTypeLevelParams lvls
  let (mvars, _, concl) ← forallMetaTelescope thmType
  -- Fill `TagRamContract` and `PlatformExterns` arguments eagerly
  for mv in mvars do
    let mvTy ← inferType mv
    if mvTy.isConstOf ``TagRamContract then
      let _ ← isDefEq mv ctx.htag
    else if mvTy.isConstOf ``PlatformExterns then
      let _ ← isDefEq mv ctx.hplat
  let conclFn := concl.getAppFn
  let conclArgs := concl.getAppArgs
  let some predName := conclFn.constName? | return none
  let (expectedTarget, wrapper) ←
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
        "_nc"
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
          else throwError "noncap_auto: unexpected proj ForIn body type {bodyTy}"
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
          else throwError "noncap_auto: unexpected proj ForIn' body type {bodyTy}"
        return ← if isME then mkRelAppOpt ctx true "forIn'_intRange" #[ctx.meErrTy, none, some col, some init, some bodyFn, some pb]
                 else mkRelAppOpt ctx false "forIn'_intRange" #[none, some col, some init, some bodyFn, some pb]
  -- 4. Constant head dispatch
  let some c := fn.constName?
    | throwError "noncap_auto: unsupported non-constant head in:\n  {e}"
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
        | _ => throwError "noncap_auto: expected function type for bind continuation: {fTy}"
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
        else throwError "noncap_auto: unexpected ForIn body type {bodyTy}"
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
        else throwError "noncap_auto: unexpected ForIn' body type {bodyTy}"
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
      let check ← mkAppM ``isCapOrModeReg #[regExpr]
      if ← isDefEq check (mkConst ``Bool.false) then
        let hnc ← mkEqRefl (mkConst ``Bool.false)
        return ← mkRelApp ctx false "writeReg_nonCap" #[ctx.htag, regExpr, hnc, valExpr]
      else
        if let some hFalse ← tryLocalBoolContradiction? e isME ctx then
          return hFalse
        throwError "noncap_auto: REFUSED writeReg to capability or non-literal register `{regExpr}`"
    if c == ``LeanRV64D.Functions.wX then
      return ← mkRelApp ctx false "wX" #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.wX_bits then
      return ← mkRelApp ctx false "wX_bits" #[ctx.htag, args[0]!, args[1]!]
    if c == ``LeanRV64D.Functions.set_next_pc then
      return ← mkRelApp ctx false "set_next_pc" #[ctx.htag, args[0]!]
    let liftCap (cap : Expr) : MetaM Expr :=
      mkAppM ``PreservesCapState.toNonCapRel #[cap]
    if c == ``_root_.load_reservation then
      return ← liftCap (← mkAppM ``PlatformExterns.load_reservation_capState #[ctx.hplat, args[0]!])
    if c == ``_root_.cancel_reservation then
      return ← liftCap (← mkAppM ``PlatformExterns.cancel_reservation_capState #[ctx.hplat])
    if c == ``_root_.plat_term_write then
      return ← liftCap (← mkAppM ``PlatformExterns.plat_term_write_capState #[ctx.hplat, args[0]!])
    if c == ``_root_.get_16_random_bits then
      return ← liftCap (← mkAppM ``PlatformExterns.get_16_random_bits_capState #[ctx.hplat])
    if c == ``LeanRV64D.Functions.vmem_read then
      return ← mkAppM ``nonCapRel_vmem_read #[ctx.htag, ctx.hplat, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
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
    let liftStateEq (se : Expr) : MetaM Expr :=
      mkAppM ``StateEq.toNonCapRel #[se]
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
  if forbiddenFns.contains c then
    if let some hFalse ← tryLocalBoolContradiction? e isME ctx then
      return hFalse
    throwError "noncap_auto: REFUSED forbidden capability-sensitive function `{c}`"
  -- 4f. Registered rule / built-in rule lookup (O(1))
  let env ← getEnv
  let rule? := (nonCapExt.getState env)[c]?.orElse (fun _ => builtinRules[c]?)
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
        return ← SailAuto.mkCasesOnProof "noncap_auto" c fn.constLevels! indVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4h2. Direct `T.rec` proof-term synthesis (order: params, motive, minors, indices, major, extra)
  if let some (.recInfo recVal) := env.find? c then
    if recVal.numMotives == 1 && !recVal.k then
      if args.size ≥ recVal.numParams + 1 + recVal.numMinors + recVal.numIndices + 1 then
        return ← SailAuto.mkRecProof "noncap_auto" c fn.constLevels! recVal args isME ctx.localProofs mkG proveBr proveEx
  -- 4i. Bottom-up auto-caching + transparent unfolding of helper Sail functions
  if let some (.defnInfo dinfo) := env.find? c then
    if ctx.autoCache && c.getPrefix == `LeanRV64D.Functions && !c.isInternal && !ctx.inProgress.contains c then
      let alreadyFailed ← match ctx.failedCache with
        | some ref => pure ((← ref.get).contains c)
        | none => pure false
      let alreadyCached := (nonCapExt.getState env).contains c
      if !alreadyFailed && !alreadyCached then
        let cached? ← tryMeta <| withLCtx {} {} do
          withLocalDeclD `htag (mkConst ``TagRamContract) fun htag' =>
          withLocalDeclD `hplat (mkConst ``PlatformExterns) fun hplat' =>
          forallTelescope dinfo.type fun xs retTy => do
            let some (0, hIsME, hErrTy) ← classifyMonadicType retTy | throwError "not monadic"
            let appExpr := mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs
            let hCtx : Ctx := {
              htag := htag', hplat := hplat',
              meErrTy := hErrTy, autoCache := true,
              failedCache := ctx.failedCache, inProgress := ctx.inProgress.insert c
            }
            let goalTy ← mkRelGoal hCtx appExpr hIsME
            let some unfolded ← unfoldDefinition? appExpr | throwError "cannot unfold"
            let prf ← proveNonCap unfolded hIsME hCtx
            let allBinds := #[htag', hplat'] ++ xs
            let fullTy ← mkForallFVars allBinds goalTy
            let fullVal ← mkLambdaFVars allBinds prf
            return (fullTy, fullVal)
        match cached? with
        | some (fullTy, fullVal) =>
          let thmName := (`CheriProofs).str ("noncap_auto_" ++ c.getString!)
          if !(← getEnv).contains thmName then
            addDecl <| Declaration.thmDecl {
              name := thmName
              levelParams := dinfo.levelParams
              type := fullTy
              value := fullVal
            }
          modifyEnv fun env => nonCapExt.addEntry env (c, thmName)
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
          let goalTy ← mkRelGoal { htag, hplat } appExpr isME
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
            let goalTy ← mkRelGoal { htag, hplat } appExpr isME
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

initialize registerTraceClass `CheriProofs.NonCapAuto

end NonCapAuto

end CheriProofs
