import SingularityLab

/-!
# SG-09 audit (whole library: SG-01 … SG-09 modules)

1. `#sg_audit` — unchanged from SG-04 … SG-08: every constant of every `SingularityLab` module in
   the actual import closure is enumerated (public, private and generated), its axiom closure is
   computed and the audit **fails** on any axiom outside `{propext, Classical.choice, Quot.sound}`
   or any declared `axiom`; every elision `⋯` is classified.
2. `#sg09_dep_check` — module-membership traversal through private/generated constants of the four
   SG-09 modules (`Geometry.PointSourceBudgetAlong`, `Geometry.PointPlateauBudget`,
   `Geometry.FiniteBudgetHP`, `Geometry.PointBudgetControls`):
   * tier A — every constant except the five comparison statements must not reach the pointwise
     `RicciConvergence` / `TimelikeRicciConvergence` / `NullRicciConvergence`, the pointwise ⇒
     average shortcuts, the null half-line condition `NullHalfLinePlateauAverage` or its
     focusing/exit/HP descendants (including the SG-09 comparison lemma itself and the SG-06
     roots).  The new roots legitimately need `NullPlateauAverage`, `TimelikePlateauAverage`,
     `IsConjugateAlong`, the SG-08 finite null-screen criterion and the real point-source bridges,
     none of which are forbidden;
   * tier B — the five comparison statements may consume the old half-line inputs (that is their
     content) but must not reach the pointwise convergence predicates or the shortcuts;
   * positive controls: the point-source exit reaches SG-09 A, the SG-08 finite criterion and the
     original conjugate bridge; the unified root reaches the new point-source root and the
     original compact-hypersurface full-average root; the `q ≡ 2` control reaches the actual
     plane-wave connection, Riemann tensor, Jacobi family and the new finite lemma; the `K = 0`
     control reaches the real matrix ODE.
3. `#print axioms` of the four SG-09 modules; complete `#print` of the three new predicates
   (`ReconvergingFiniteBudget`, `HPFiniteBudgetTrappingCondition`,
   `HPFiniteBudgetTrappingConditionDual`); `pp.all` of the headline types.
4. `#sg_audit_local` (audit source self-coverage).

Earlier audit files (SG-01 … SG-08) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG09Audit.lean`.
-/


open Lean Elab Command Meta

/-- Number of elision marks `⋯` in a string. -/
def sgCountElide (s : String) : Nat := (s.splitOn "⋯").length - 1

/-- Pretty-print with modified options. -/
def sgPPWith (f : Options → Options) (e : Expr) : MetaM Format :=
  withTheReader Core.Context (fun ctx => { ctx with options := f ctx.options }) (ppExpr e)

elab "#sg_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let deepOpts : Options → Options := fun o =>
    ((o.setBool `pp.deepTerms true).set `pp.maxSteps (100000000 : Nat))
  let fullOpts : Options → Options := fun o => (deepOpts o).setBool `pp.proofs true
  let mut count := 0
  let mut printed := 0
  let mut mods := 0
  let mut withElide := 0
  let mut deepTrunc := 0
  let mut proofElide := 0
  let mut bad : Array (Name × Name) := #[]
  let mut unresolved : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SingularityLab).isPrefixOf mod do continue
    mods := mods + 1
    logInfo m!"[module] {mod}"
    let data := env.header.moduleData[i]!
    for n in data.constNames do
      let some ci := env.find? n | continue
      count := count + 1
      let axs ← liftCoreM <| collectAxioms n
      for ax in axs do
        unless allowed.contains ax do bad := bad.push (n, ax)
      if ci matches .axiomInfo _ then bad := bad.push (n, n)
      unless n.isInternal do
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
          | .opaqueInfo _ => "opaque" | _ => "other"
        let ty ← liftTermElabM <| ppExpr ci.type
        let s := toString ty
        let c0 := sgCountElide s
        let mut cls := "none"
        if c0 > 0 then
          withElide := withElide + 1
          let tyDeep ← liftTermElabM <| sgPPWith deepOpts ci.type
          let tyFull ← liftTermElabM <| sgPPWith fullOpts ci.type
          let sDeep := toString tyDeep
          let c1 := sgCountElide sDeep
          let c2 := sgCountElide (toString tyFull)
          if c2 > 0 then unresolved := unresolved.push n
          if sDeep != s then
            deepTrunc := deepTrunc + 1
            cls := s!"default={c0} deepTermTruncation=yes proofArgsInDeepPrint={c1} fullPrint={c2}"
            logInfo m!"[deep] {n} :\n  {tyDeep}"
          else
            proofElide := proofElide + 1
            cls := s!"default={c0} deepTermTruncation=no proofArgs={c1} fullPrint={c2}"
        logInfo m!"[{mod}] {kind} {n} :\n  {ty}\n  elisions: {cls}\n  axioms: {axs.toList}"
        printed := printed + 1
  logInfo m!"SG-ELISIONS: {withElide} public constants with ⋯ in the default print: {proofElide} proof arguments only, {deepTrunc} with deep-term truncation (deep print logged); unresolved after pp.proofs: {unresolved.toList}"
  if bad.isEmpty && unresolved.isEmpty then
    logInfo m!"SG-AUDIT PASS: {mods} SingularityLab modules in the import closure, {count} constants checked ({printed} public listed); every axiom closure ⊆ {allowed}"
  else
    throwError m!"SG-AUDIT FAIL: axioms {bad.toList}; unresolved elisions {unresolved.toList}"

elab "#sg_audit_local" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.map₂.toList do
    count := count + 1
    if ci matches .axiomInfo _ then
      throwError m!"SG-AUDIT-LOCAL FAIL: axiom {n} declared in the audit file"
    let axs ← liftCoreM <| collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"SG-AUDIT-LOCAL FAIL: {n} uses disallowed axiom {ax}"
  logInfo m!"SG-AUDIT-LOCAL PASS: {count} constants declared in this audit file; no axiom declarations; closures ⊆ {allowed}"

/-- Is `n` declared in a `SingularityLab` module (or in this audit file)?  Decided by the module
index of the declaration, not by its name. -/
def sgProjConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`SingularityLab).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => (env.find? n).isSome

/-- Transitive constant-dependency closure of `root` (type and value), traversing through every
constant declared in a `SingularityLab` module. -/
def sgDepsMod (env : Environment) (root : Name) : NameSet × Nat × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut offPrefix := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if sgProjConst env n then
        if let some ci := env.find? n then
          own := own + 1
          unless (`SingularityLab).isPrefixOf n do offPrefix := offPrefix + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own, offPrefix)

/-- The namespace-prefix traversal (private-constant positive control only). -/
def sgDepsPrefix (env : Environment) (root : Name) : NameSet × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if (`SingularityLab).isPrefixOf n then
        if let some ci := env.find? n then
          own := own + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own)


elab "#sg09_dep_check" : command => do
  let env ← getEnv
  let shortcuts : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.timelikePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence.null_and_average]
  let pointwise : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike]
  -- the SG-06 null half-line condition, its focusing/exit/HP descendants, and the SG-09 comparison
  -- lemma that derives the point-source budget from it.  The SG-09 roots must not use any of these.
  let halfLine : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage,
    ``SingularityLab.MatrixODE.exists_det_zero_of_halfAvg,
    ``SingularityLab.MatrixODE.exists_det_zero_of_forwardHalf,
    ``SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_halfavg_along,
    ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_halfavg_null_along,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.halfline_core,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage.reconvergingFiniteBudget]
  let newMods : List Name := [`SingularityLab.Geometry.PointSourceBudgetAlong,
    `SingularityLab.Geometry.PointPlateauBudget, `SingularityLab.Geometry.FiniteBudgetHP,
    `SingularityLab.Geometry.PointBudgetControls]
  -- the five comparison statements (they legitimately consume the old half-line inputs)
  let tierBNames : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage.reconvergingFiniteBudget,
    ``SingularityLab.Geometry.LorentzSpacetime.hpTrappingCondition_of_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionDual_of_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_via_finiteBudget,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_via_finiteBudget]
  let mut tierA : Array Name := #[]
  let mut tierB : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless newMods.contains mod do continue
    for n in env.header.moduleData[i]!.constNames do
      if tierBNames.any (fun c => c.isPrefixOf n) then tierB := tierB.push n
      else tierA := tierA.push n
  let forbiddenA := pointwise ++ shortcuts ++ halfLine
  let mut offTotal := 0
  for r in tierA do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbiddenA.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {forbiddenA.length} forbidden"
  for r in tierB do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := (pointwise ++ shortcuts).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: comparison statement {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep-cmp] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {pointwise.length + shortcuts.length} pointwise/shortcut constants"
  -- positive controls: the checker does see the real machinery
  let controls : List (Name × Name) := [
    -- 09A reaches the SG-08 finite null-screen criterion, the point-source bridges and the bridge
    (``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along,
      ``SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_budget_along),
    (``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along,
      ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_det_zero_null_along),
    (``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along,
      ``SingularityLab.Geometry.LorentzSpacetime.point_source_matricesA),
    (``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along,
      ``SingularityLab.MatrixODE.wronskian_const),
    -- 09B exit reaches SG-09 A and the original null variational exit
    (``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_pointBudget_along),
    (``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.chron_of_conjugate_null),
    (``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit),
    -- 09C root reaches the new point-source root and the original compact fullavg root
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_budget),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_witness,
      ``SingularityLab.Geometry.LorentzSpacetime.exists_incomplete_end),
    -- the q = 2 control reaches the actual plane-wave connection, curvature and Jacobi family
    (``SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo,
      ``SingularityLab.Geometry.PlaneWave.covDA_pw),
    (``SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo,
      ``SingularityLab.Geometry.PlaneWave.riem_eq),
    (``SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo,
      ``SingularityLab.Geometry.PlaneWave.riem_sinJ),
    (``SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo,
      ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along),
    -- the K = 0 control reaches the real index cost, and the real matrix ODE is reached by the
    -- ODE statements themselves (the budget negative control is an index-cost statement only)
    (``SingularityLab.Geometry.PointBudgetZero.not_plateauFocusingBudget_zeroK,
      ``SingularityLab.MatrixODE.indexCost),
    (``SingularityLab.Geometry.PointBudgetZero.not_plateauFocusingBudget_zeroK,
      ``SingularityLab.MatrixODE.plateauEnergy),
    (``SingularityLab.Geometry.PointBudgetZero.hasMDerivAt_linA,
      ``SingularityLab.MatrixODE.HasMDerivAt),
    (``SingularityLab.Geometry.PointBudgetZero.hasMDerivAt_constP,
      ``SingularityLab.Geometry.PointBudgetZero.zeroK),
    (``SingularityLab.Geometry.PointBudgetZero.theta_linA,
      ``SingularityLab.MatrixODE.expTensor),
    -- the comparison statements reach the old half-line roots (their content)
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_via_finiteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage.reconvergingFiniteBudget,
      ``SingularityLab.MatrixODE.plateauFocusingBudget_of_halfAvg)]
  for (r, f) in controls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  -- the checker must still see the old predicates (guard against a silently empty traversal)
  let (dsM, _, _) := sgDepsMod env ``SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage
  unless dsM.contains
      ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage do
    throwError m!"SG-DEP FAIL: positive control: the checker does not see the null pointwise shortcut"
  let (dsP, _, _) := sgDepsMod env ``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness
  unless dsP.contains ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence do
    throwError m!"SG-DEP FAIL: positive control: the checker does not see NullRicciConvergence"
  -- private-constant control
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix traversal {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; namespace-prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: tier A {tierA.size} constants (all constants of the 4 SG-09 modules except the comparison statements) avoid {forbiddenA.length} forbidden constants; tier B {tierB.size} comparison constants avoid {pointwise.length + shortcuts.length} pointwise/shortcut constants; {offTotal} off-namespace project constants traversed; {controls.length} positive controls listed"

#sg_audit

#sg09_dep_check

-- SG-09 results: axiom closures
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_pointBudget_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage.reconvergingFiniteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_budget_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_budget_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingCondition
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingConditionDual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hpTrappingCondition_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionDual_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_via_finiteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_via_finiteBudget
#print axioms SingularityLab.Geometry.PlaneWave.qTwo
#print axioms SingularityLab.Geometry.PlaneWave.pw
#print axioms SingularityLab.Geometry.PlaneWave.nullFrame_pw
#print axioms SingularityLab.Geometry.PlaneWave.isJacobi_sin
#print axioms SingularityLab.Geometry.PlaneWave.jacobiMatA_sin
#print axioms SingularityLab.Geometry.PlaneWave.jacobiMatP_sin
#print axioms SingularityLab.Geometry.PlaneWave.theta_sin
#print axioms SingularityLab.Geometry.PlaneWave.theta_sin_neg
#print axioms SingularityLab.Geometry.PlaneWave.indexCost_ricA_gamN_le
#print axioms SingularityLab.Geometry.PlaneWave.indexCost_lt_neg_theta
#print axioms SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo
#print axioms SingularityLab.Geometry.PlaneWave.not_causalGeneric_qTwo
#print axioms SingularityLab.Geometry.PointBudgetZero.zeroK
#print axioms SingularityLab.Geometry.PointBudgetZero.linA
#print axioms SingularityLab.Geometry.PointBudgetZero.constP
#print axioms SingularityLab.Geometry.PointBudgetZero.hasMDerivAt_linA
#print axioms SingularityLab.Geometry.PointBudgetZero.hasMDerivAt_constP
#print axioms SingularityLab.Geometry.PointBudgetZero.theta_linA
#print axioms SingularityLab.Geometry.PointBudgetZero.not_plateauFocusingBudget_zeroK

-- SG-09 new predicates: complete definitions
#print SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget
#print SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingCondition
#print SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingConditionDual

-- SG-09 headline types (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_dual
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_finiteBudget_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.exists_conjugate_qTwo
set_option pp.all true in
#check @SingularityLab.Geometry.PointBudgetZero.not_plateauFocusingBudget_zeroK

#sg_audit_local
