import Lean
import CheriProofs.Core.Basic

/-!
# Shared Sail `MetaM` Proof-Term Synthesis Helpers (`SailAuto`)

Factors out the common syntax-directed `MetaM` plumbing shared by
`NonCapAuto.lean` (`noncap_auto` / `pure_ctrl_auto`), `NotXret.lean`
(`notxret_auto`), and `CtrlAndMemSafety.lean` (`decode_valid_width_auto`):

- Monadic type classification (`classifyMonadicType`, `extractExceptSumErr?`, `unwrapLiftM`)
- Let-binding resolution and error-tolerant execution (`unwrapLetFVar`, `tryMeta`)
- Join-point proof sharing (`mkJoinPointProof`)
- Matcher unfolding and `Prod.casesOn` beta-reduction (`tryUnfoldMatcher`, `tryReduceProdCasesOn`)
- Generic `Eq.rec` / `T.casesOn` / `T.rec` proof-term synthesis with automatic
  threading of higher-order monadic extra arguments (`MonadicExtInfo`,
  `mkEqRecProof`, `mkCasesOnProof`, `mkRecProof`).
-/

namespace CheriProofs.SailAuto

open Lean Meta

/-- Run a `MetaM` action, returning `none` if it throws. -/
def tryMeta {α : Type} (x : MetaM α) : MetaM (Option α) :=
  try return some (← x) catch _ => return none

/-- Follow local `let`-bindings up to 8 hops to inspect the underlying expression. -/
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

/-- Strip nested `liftM` / `monadLift` / `ExceptT.lift` wrappers from a monadic term. -/
partial def unwrapLiftM (m : Expr) : Expr :=
  let m := m.consumeMData.headBeta
  let fn := m.getAppFn
  let args := m.getAppArgs
  match fn.constName? with
  | some c =>
    if (c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift || c == ``ExceptT.lift) && !args.isEmpty then
      unwrapLiftM args[args.size - 1]!
    else m
  | none => m

/-- Detect if `valTy` is `Except (Sail.Error exception ⊕ ε) α`, returning `some ε`. -/
def extractExceptSumErr? (valTy : Expr) : MetaM (Option Expr) := do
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
      let eArg := args'[0]!.consumeMData.headBeta
      if eArg.getAppFn.isConstOf ``Sum && eArg.getAppArgs.size == 2 then
        return some (xs.size, true, some eArg.getAppArgs[1]!)
      return some (xs.size, true, none)
    return none

/-- Map from local monadic `let`/join-point `FVarId` to `(arity, isME, meErrTy, proofFVar)`. -/
abbrev LocalMonadicProofs := Std.HashMap FVarId (Nat × Bool × Option Expr × Expr)

/-- Metadata for monadic extra arguments `(argIndex, arity, isME, meErrTy)`. -/
abbrev MonadicExtInfo := Array (Nat × Nat × Bool × Option Expr)

def collectMonadicExtInfo (extra : Array Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM MonadicExtInfo := do
  let mut info : MonadicExtInfo := #[]
  for j in [:extra.size] do
    if let some (arity, extIsME, extErrTy) ← classify (← inferType extra[j]!) then
      info := info.push (j, arity, extIsME, extErrTy)
  return info

def mkMonadicExtHypSpecs (extVars : Array Expr)
    (mkGoal : Expr → Bool → MetaM Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM (Array (Name × Expr)) := do
  let mut hypSpecs : Array (Name × Expr) := #[]
  for extVar in extVars do
    let extTy ← inferType extVar
    if let some (_, extIsME, _) ← classify extTy then
      let hypTy ← forallTelescope extTy fun ys _ => do
        mkForallFVars ys (← mkGoal (mkAppN extVar ys) extIsME)
      hypSpecs := hypSpecs.push (`_hext, hypTy)
  return hypSpecs

def insertMonadicExtLocalProofs
    (lp : LocalMonadicProofs) (info : MonadicExtInfo)
    (extVars hypVars : Array Expr) : LocalMonadicProofs := Id.run do
  let mut out := lp
  for k in [:info.size] do
    let (extIdx, arity, extIsME, extErrTy) := info[k]!
    out := out.insert extVars[extIdx]!.fvarId! (arity, extIsME, extErrTy, hypVars[k]!)
  return out

def applyMonadicExtProofs (base : Expr) (extra : Array Expr)
    (info : MonadicExtInfo)
    (proveExt : Expr → Bool → Option Expr → MetaM Expr) : MetaM Expr := do
  let mut res := mkAppN base extra
  for (extIdx, _, extIsME, extErrTy) in info do
    let extVal := extra[extIdx]!
    let extPrf ← forallTelescope (← inferType extVal) fun ys _ => do
      let prf ← proveExt (mkAppN extVal ys).headBeta extIsME extErrTy
      mkLambdaFVars ys prf
    res := mkApp res extPrf
  return res

def mkMonadicExtMotiveBody (mRetTy : Expr) (numExt : Nat)
    (mkTarget : Array Expr → Expr) (isME : Bool)
    (mkGoal : Expr → Bool → MetaM Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM Expr :=
  forallBoundedTelescope mRetTy (some numExt) fun extVars _ => do
    let hypSpecs ← mkMonadicExtHypSpecs extVars mkGoal classify
    let g ← mkGoal (mkTarget extVars) isME
    withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars =>
      mkForallFVars (extVars ++ hypVars) g

/-- Share a monadic `let`-binding / join-point proof linearly via a local `let`.
    Falls back to inlining `val` into `body` if sharing fails. -/
def mkJoinPointProof
    (fullE : Expr) (name : Name) (ty val body : Expr)
    (arity : Nat) (valIsME : Bool) (valErrTy : Option Expr) (suffix : String)
    (isME : Bool) (outerErrTy : Option Expr) (localProofs : LocalMonadicProofs)
    (mkGoal : Expr → Bool → MetaM Expr)
    (proveBody : Expr → Bool → LocalMonadicProofs → Option Expr → MetaM Expr) :
    MetaM Expr := do
  let shared? ← tryMeta <| withLetDecl name ty val fun x => do
    let pv ← forallTelescope ty fun xs _ => do
      let pb ← proveBody (mkAppN val xs).headBeta valIsME localProofs valErrTy
      mkLambdaFVars xs pb
    let pvTy ← forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkGoal (mkAppN x xs) valIsME)
    withLetDecl (name.appendAfter suffix) pvTy pv fun px => do
      let lp' := localProofs.insert x.fvarId! (arity, valIsME, valErrTy, px)
      let pb ← proveBody (body.instantiate1 x) isME lp' outerErrTy
      mkLetFVars #[x, px] pb
  if let some p := shared? then
    return p
  let p ← proveBody (body.instantiate1 val) isME localProofs outerErrTy
  let expected ← mkGoal fullE isME
  return mkApp2 (mkConst ``id [Level.zero]) expected p

/-- Unfold a Lean matcher constant (`*.match_N`) directly via delta instantiation. -/
def tryUnfoldMatcher (c : Name) (fn : Expr) (args : Array Expr) : MetaM (Option Expr) := do
  if ← Meta.isMatcher c then
    if let some info := (← getEnv).find? c then
      if let some val := info.value? then
        return some (mkAppN (val.instantiateLevelParams info.levelParams fn.constLevels!) args).headBeta
  return none

/-- Reduce `Prod.casesOn` when its major premise is (or let-unwraps to) `Prod.mk`. -/
def tryReduceProdCasesOn (c : Name) (args : Array Expr) : MetaM (Option Expr) := do
  if c == ``Prod.casesOn && args.size ≥ 5 then
    let maj := (← unwrapLetFVar args[3]!).consumeMData
    if maj.isAppOfArity ``Prod.mk 4 then
      let f := args[4]!
      let extra := args[5:]
      return some (mkAppN (mkApp2 f maj.getAppArgs[2]! maj.getAppArgs[3]!) extra).headBeta
  return none

/-- Generic proof-term synthesis for `Eq.rec`, `Eq.ndrec`, and `Eq.ndrec_symm`. -/
def mkEqRecProof (c : Name) (lvls : List Level) (args : Array Expr)
    (isME : Bool) (localProofs : LocalMonadicProofs)
    (mkGoal : Expr → Bool → MetaM Expr)
    (proveBranch : Expr → Bool → LocalMonadicProofs → MetaM Expr)
    (proveExt : Expr → Bool → Option Expr → MetaM Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM Expr := do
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
  let mkMRetTy (x h : Expr) : Expr :=
    if c == ``Eq.rec then (mkApp2 oldMotive x h).headBeta else (mkApp oldMotive x).headBeta
  let mkEAbs (x h : Expr) (extArgs : Array Expr) : Expr :=
    let hArg :=
      if c == ``Eq.ndrec_symm then mkAppN (mkConst ``Eq.symm lvls.tail!) #[alpha, lhs, x, h]
      else h
    mkAppN (mkAppN (mkConst c lvls) #[alpha, lhs, oldMotive, reflVal, x, hArg]) extArgs
  if extra.isEmpty then
    let newMotive ← withLocalDeclD `_x alpha fun x => do
      withLocalDeclD `_h (← mkEq lhs x) fun h => do
        mkLambdaFVars #[x, h] (← mkGoal (mkEAbs x h #[]) isME)
    let newRefl ← proveBranch reflVal.headBeta isME localProofs
    return mkAppN (mkConst ``Eq.rec propLvls) #[alpha, lhs, newMotive, newRefl, rhs, eqArg]
  let monadicExtInfo ← collectMonadicExtInfo extra classify
  let newMotive ← withLocalDeclD `_x alpha fun x => do
    withLocalDeclD `_h (← mkEq lhs x) fun h => do
      let body ← mkMonadicExtMotiveBody (mkMRetTy x h) extra.size (mkEAbs x h) isME mkGoal classify
      mkLambdaFVars #[x, h] body
  let reflEq := mkAppN (mkConst ``Eq.refl lvls.tail!) #[alpha, lhs]
  let newRefl ← forallBoundedTelescope (mkMRetTy lhs reflEq) (some extra.size) fun extVars _ => do
    let hypSpecs ← mkMonadicExtHypSpecs extVars mkGoal classify
    withLocalDeclsD (hypSpecs.map fun (n, ty) => (n, fun _ => pure ty)) fun hypVars => do
      let branchLP := insertMonadicExtLocalProofs localProofs monadicExtInfo extVars hypVars
      let prf ← proveBranch (mkAppN reflVal extVars).headBeta isME branchLP
      mkLambdaFVars (extVars ++ hypVars) prf
  let base := mkAppN (mkConst ``Eq.rec propLvls) #[alpha, lhs, newMotive, newRefl, rhs, eqArg]
  applyMonadicExtProofs base extra monadicExtInfo proveExt

/-- Generic proof-term synthesis for `T.casesOn` (with monadic extra arguments). -/
def mkCasesOnProof (tag : String) (c : Name) (lvls : List Level) (indVal : InductiveVal)
    (args : Array Expr) (isME : Bool) (localProofs : LocalMonadicProofs)
    (mkGoal : Expr → Bool → MetaM Expr)
    (proveBranch : Expr → Bool → LocalMonadicProofs → MetaM Expr)
    (proveExt : Expr → Bool → Option Expr → MetaM Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM Expr := do
  let numParams := indVal.numParams
  let numIndices := indVal.numIndices
  let numCtors := indVal.numCtors
  let motiveIdx := numParams
  let majorIdx := numParams + 1 + numIndices
  let minorsStart := majorIdx + 1
  let propLvls := Level.zero :: lvls.tail!
  let params := args[:numParams].toArray
  let oldMotive := args[motiveIdx]!
  let indices := args[numParams + 1 : majorIdx].toArray
  let major := args[majorIdx]!
  let minors := args[minorsStart : minorsStart + numCtors].toArray
  let extra := args[minorsStart + numCtors :].toArray
  let monadicExtInfo ← if extra.isEmpty then pure #[] else collectMonadicExtInfo extra classify
  let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
    let eBase := mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ mVars ++ minors)
    if extra.isEmpty then
      mkLambdaFVars mVars (← mkGoal eBase isME)
    else
      let body ← mkMonadicExtMotiveBody (mkAppN oldMotive mVars).headBeta extra.size (mkAppN eBase) isME mkGoal classify
      mkLambdaFVars mVars body
  let numExt := extra.size
  let numHyps := monadicExtInfo.size
  let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive] ++ indices ++ #[major])
  let mut newMinors : Array Expr := #[]
  let mut curType ← inferType headPrefix
  for i in [:numCtors] do
    let minorExpr := minors[i]!
    curType ← whnfD curType
    let .forallE _ minorExpectedTy restTy _ := curType
      | throwError "{tag}: unexpected casesOn type for `{c}`"
    let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
      let numLead := allVars.size - numExt - numHyps
      let fields := allVars[:numLead].toArray
      let extVarsInMinor := allVars[numLead : numLead + numExt].toArray
      let hypVarsInMinor := allVars[numLead + numExt :].toArray
      let branchLP := insertMonadicExtLocalProofs localProofs monadicExtInfo extVarsInMinor hypVarsInMinor
      let branchBody := (mkAppN (mkAppN minorExpr fields) extVarsInMinor).headBeta
      let prf ← proveBranch branchBody isME branchLP
      mkLambdaFVars allVars prf
    newMinors := newMinors.push newMinor
    curType := restTy.instantiate1 newMinor
  let base := mkAppN headPrefix newMinors
  if extra.isEmpty then return base
  applyMonadicExtProofs base extra monadicExtInfo proveExt

/-- Generic proof-term synthesis for `T.rec` (single motive, non-K, with monadic extra arguments). -/
def mkRecProof (tag : String) (c : Name) (lvls : List Level) (recVal : RecursorVal)
    (args : Array Expr) (isME : Bool) (localProofs : LocalMonadicProofs)
    (mkGoal : Expr → Bool → MetaM Expr)
    (proveBranch : Expr → Bool → LocalMonadicProofs → MetaM Expr)
    (proveExt : Expr → Bool → Option Expr → MetaM Expr)
    (classify : Expr → MetaM (Option (Nat × Bool × Option Expr)) := classifyMonadicType) :
    MetaM Expr := do
  let numParams := recVal.numParams
  let numMinors := recVal.numMinors
  let numIndices := recVal.numIndices
  let motiveIdx := numParams
  let minorsStart := numParams + 1
  let indicesStart := minorsStart + numMinors
  let majorIdx := indicesStart + numIndices
  let propLvls := Level.zero :: lvls.tail!
  let params := args[:numParams].toArray
  let oldMotive := args[motiveIdx]!
  let minors := args[minorsStart : indicesStart].toArray
  let indices := args[indicesStart : majorIdx].toArray
  let major := args[majorIdx]!
  let extra := args[majorIdx + 1 :].toArray
  let monadicExtInfo ← if extra.isEmpty then pure #[] else collectMonadicExtInfo extra classify
  let newMotive ← forallTelescope (← inferType oldMotive) fun mVars _ => do
    let eBase := mkAppN (mkConst c lvls) (params ++ #[oldMotive] ++ minors ++ mVars)
    if extra.isEmpty then
      mkLambdaFVars mVars (← mkGoal eBase isME)
    else
      let body ← mkMonadicExtMotiveBody (mkAppN oldMotive mVars).headBeta extra.size (mkAppN eBase) isME mkGoal classify
      mkLambdaFVars mVars body
  let numExt := extra.size
  let numHyps := monadicExtInfo.size
  let headPrefix := mkAppN (mkConst c propLvls) (params ++ #[newMotive])
  let mut newMinors : Array Expr := #[]
  let mut curType ← inferType headPrefix
  for i in [:numMinors] do
    let minorExpr := minors[i]!
    curType ← whnfD curType
    let .forallE _ minorExpectedTy restTy _ := curType
      | throwError "{tag}: unexpected rec type for `{c}`"
    let newMinor ← forallTelescope minorExpectedTy fun allVars _ => do
      let numLead := allVars.size - numExt - numHyps
      let fields := allVars[:numLead].toArray
      let extVarsInMinor := allVars[numLead : numLead + numExt].toArray
      let hypVarsInMinor := allVars[numLead + numExt :].toArray
      let branchLP := insertMonadicExtLocalProofs localProofs monadicExtInfo extVarsInMinor hypVarsInMinor
      let branchBody := (mkAppN (mkAppN minorExpr fields) extVarsInMinor).headBeta
      let prf ← proveBranch branchBody isME branchLP
      mkLambdaFVars allVars prf
    newMinors := newMinors.push newMinor
    curType := restTy.instantiate1 newMinor
  let base := mkAppN (mkAppN headPrefix newMinors) (indices ++ #[major])
  if extra.isEmpty then return base
  applyMonadicExtProofs base extra monadicExtInfo proveExt

end CheriProofs.SailAuto
