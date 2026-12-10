import SingularityLab

/-!
# SG-08 audit (whole library: SG-01 … SG-08 modules)

1. `#sg_audit` (code unchanged from SG-04 … SG-07): every constant of every `SingularityLab`
   module in the actual import closure of this file — public, private and generated — is
   enumerated, its axiom closure is computed and the audit **fails** on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`; public constants are printed
   with kind/type/axioms and every elision `⋯` of the default print is classified.
2. `#sg08_dep_check` — module-membership traversal through private/generated constants of the four
   SG-08 modules (`MatrixODE.PlateauBudget`, `MatrixODE.PlateauBudgetControls`,
   `Geometry.NullPlateauBudget`, `Geometry.SurfaceBudgetHP`):
   * tier A — every constant except the comparison statements and the strictness statements (whose
     types necessarily mention the SG-06 half-line conditions or the negated ones) must not reach
     the pointwise `RicciConvergence` / `TimelikeRicciConvergence` / `NullRicciConvergence`, the
     pointwise ⇒ average comparison shortcuts, the null half-line condition
     `NullHalfLinePlateauAverage` or its exit/focusing descendants
     (`exists_det_zero_of_halfAvg`, `exists_det_zero_null_halfavg_along`,
     `exit_of_trapped_normal_halfavg`, `isCompact_EFut_trapped_halfavg`,
     `hawking_penrose_halfline`, `incomplete_of_*_halfavg`) and the SG-06 half-line roots.
     The SG-08 roots legitimately need `NullPlateauAverage` and `TimelikePlateauAverage`, which are
     **not** forbidden;
   * tier B — the comparison statements may use the old half-line inputs (that is their content)
     but must not reach the pointwise convergence predicates or the pointwise ⇒ average shortcuts;
   * positive controls: the budget exit reaches the real Picone/trace/surface machinery
     (`index_eq_picone`, `tidalA_trace_null`, `exists_surfaceJacobiData`,
     `exit_of_screen_degenerate`, `isCompact_EFut_trapped_of_exit`, `exists_incomplete_end`);
     the comparison statements reach the old half-line roots; the controls reach the real matrix
     ODE; and the private-constant control of SG-06/SG-07.
3. `#print axioms` of the four new modules' results; complete `#print` of the two new predicates
   (`SpacelikePatch.HasNullFiniteBudget`, `TrappedSurfaceFiniteBudget`) and of
   `PlateauFocusingBudget`; `pp.all` of the headline types.
4. `#sg_audit_local` (audit source self-coverage).

Earlier audit files (SG-01 … SG-07) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG08Audit.lean`.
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
constant declared in a `SingularityLab` module (constants of other modules cannot refer back to
`SingularityLab`, the import graph being acyclic).  Returns the closure, the number of project
constants traversed and the number of those whose name is not under the `SingularityLab`
namespace (private / `_root_` / other generated names). -/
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

/-- The SG-05 namespace-prefix traversal (for the private-constant positive control only). -/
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


elab "#sg08_dep_check" : command => do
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
  -- the SG-06 null half-line condition and its exit / focusing / HP descendants, which the SG-08
  -- core budget-exit-incompleteness chain must not use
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
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness]
  let newMods : List Name := [`SingularityLab.MatrixODE.PlateauBudget,
    `SingularityLab.MatrixODE.PlateauBudgetControls, `SingularityLab.Geometry.NullPlateauBudget,
    `SingularityLab.Geometry.SurfaceBudgetHP]
  -- comparison statements (they legitimately consume the SG-06 half-line inputs) and the
  -- strictness statements (their types mention the negated half-line / budget predicates)
  let tierBNames : List Name := [
    ``SingularityLab.MatrixODE.plateauFocusingBudget_of_halfAvg,
    ``SingularityLab.MatrixODE.ForwardHalfPlateauAverage.plateauFocusingBudget,
    ``SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.hasNullFiniteBudget_of_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceFiniteBudget_of_halfavg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg_via_budget,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg_via_budget,
    ``SingularityLab.MatrixODE.not_forwardHalf_neg_two,
    ``SingularityLab.MatrixODE.not_twoSidedHalf_neg_two,
    ``SingularityLab.MatrixODE.not_plateauFocusingBudget_flat]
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
      throwError m!"SG-DEP FAIL: comparison/strictness statement {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep-cmp] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {pointwise.length + shortcuts.length} pointwise/shortcut constants"
  -- positive controls: the checker does see the real machinery and the old inputs
  let controls : List (Name × Name) := [
    (``SingularityLab.MatrixODE.exists_det_zero_of_indexCost, ``SingularityLab.MatrixODE.index_eq_picone),
    (``SingularityLab.MatrixODE.exists_det_zero_of_indexCost, ``SingularityLab.MatrixODE.indexForm),
    (``SingularityLab.MatrixODE.sum_indexForm_half_eq_indexCost, ``SingularityLab.MatrixODE.halfQ),
    (``SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_budget_along,
      ``SingularityLab.Geometry.LorentzSpacetime.tidalA_trace_null),
    (``SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_budget_along,
      ``SingularityLab.Geometry.LorentzSpacetime.jacobiMatA),
    (``SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.exists_det_zero_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.matA_zero),
    (``SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.exists_det_zero_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.secondFFv_symm),
    (``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.exit_of_screen_degenerate),
    (``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_witness,
      ``SingularityLab.Geometry.LorentzSpacetime.exists_incomplete_end),
    (``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg_via_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceFiniteBudget_of_halfavg),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline,
      ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg,
      ``SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg),
    (``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg_via_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceFiniteBudget_of_halfavg,
      ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage)]
  for (r, f) in controls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  let (dsOde, _, _) := sgDepsMod env ``SingularityLab.MatrixODE.exists_det_zero_budgetA
  unless dsOde.contains ``SingularityLab.MatrixODE.hasMDerivAt_budgetP do
    throwError m!"SG-DEP FAIL: positive control exists_det_zero_budgetA does not reach the real ODE"
  let (dsM, _, _) := sgDepsMod env ``SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage
  unless dsM.contains ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage do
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
  logInfo m!"SG-DEP PASS: tier A {tierA.size} constants (all constants of the 4 SG-08 modules except comparison/strictness statements) avoid {forbiddenA.length} forbidden constants; tier B {tierB.size} comparison/strictness constants avoid {pointwise.length + shortcuts.length} pointwise/shortcut constants; {offTotal} off-namespace project constants traversed; {controls.length} positive controls listed"

#sg_audit

#sg08_dep_check

-- SG-08 results: axiom closures
#print axioms SingularityLab.MatrixODE.plateauEnergy
#print axioms SingularityLab.MatrixODE.indexCost
#print axioms SingularityLab.MatrixODE.PlateauFocusingBudget
#print axioms SingularityLab.MatrixODE.plateauEnergy_eq
#print axioms SingularityLab.MatrixODE.plateauEnergy_le
#print axioms SingularityLab.MatrixODE.halfQ_congr
#print axioms SingularityLab.MatrixODE.indexCost_congr
#print axioms SingularityLab.MatrixODE.indexCost_two
#print axioms SingularityLab.MatrixODE.sum_indexForm_half_eq_indexCost
#print axioms SingularityLab.MatrixODE.neg_theta_le_indexCost
#print axioms SingularityLab.MatrixODE.exists_det_zero_of_indexCost
#print axioms SingularityLab.MatrixODE.exists_det_zero_of_plateauBudget
#print axioms SingularityLab.MatrixODE.plateauFocusingBudget_of_halfAvg
#print axioms SingularityLab.MatrixODE.indexCost_comp_affine_pos
#print axioms SingularityLab.MatrixODE.plateauFocusingBudget_comp_pos_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_budget_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.exists_det_zero_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.HasNullFiniteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.normal_cCone
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodAt_null_of_univ
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.hasNullFiniteBudget_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceFiniteBudget_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.rev
#print axioms SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.rev
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_past
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_past_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg_via_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg_via_budget
#print axioms SingularityLab.MatrixODE.budgetK
#print axioms SingularityLab.MatrixODE.budgetLambda
#print axioms SingularityLab.MatrixODE.budgetA
#print axioms SingularityLab.MatrixODE.budgetP
#print axioms SingularityLab.MatrixODE.hasMDerivAt_budgetA
#print axioms SingularityLab.MatrixODE.hasMDerivAt_budgetP
#print axioms SingularityLab.MatrixODE.neg_budgetK_mul_budgetA
#print axioms SingularityLab.MatrixODE.wronskian_budget_zero
#print axioms SingularityLab.MatrixODE.theta_budget_zero
#print axioms SingularityLab.MatrixODE.halfQ_neg_two_le
#print axioms SingularityLab.MatrixODE.halfQ_neg_two_ge
#print axioms SingularityLab.MatrixODE.indexCost_budgetK_le
#print axioms SingularityLab.MatrixODE.plateauFocusingBudget_budgetK
#print axioms SingularityLab.MatrixODE.exists_det_zero_budgetA
#print axioms SingularityLab.MatrixODE.not_forwardHalf_neg_two
#print axioms SingularityLab.MatrixODE.not_twoSidedHalf_neg_two
#print axioms SingularityLab.MatrixODE.flatA
#print axioms SingularityLab.MatrixODE.flatP
#print axioms SingularityLab.MatrixODE.hasMDerivAt_flatA
#print axioms SingularityLab.MatrixODE.hasMDerivAt_flatP
#print axioms SingularityLab.MatrixODE.det_flatA
#print axioms SingularityLab.MatrixODE.det_flatA_ne_zero
#print axioms SingularityLab.MatrixODE.wronskian_flat_zero
#print axioms SingularityLab.MatrixODE.theta_flat_zero
#print axioms SingularityLab.MatrixODE.not_plateauFocusingBudget_flat
#print axioms SingularityLab.MatrixODE.contDiff_budgetA
#print axioms SingularityLab.MatrixODE.contDiff_budgetP
#print axioms SingularityLab.MatrixODE.contDiff_flatA

-- SG-08 new predicates: complete definitions
#print SingularityLab.MatrixODE.plateauEnergy
#print SingularityLab.MatrixODE.indexCost
#print SingularityLab.MatrixODE.PlateauFocusingBudget
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.HasNullFiniteBudget
#print SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget

-- SG-08 headline types (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_past
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_surfaceBudget_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_budget
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.HasNullFiniteBudget
set_option pp.all true in
#check @SingularityLab.MatrixODE.exists_det_zero_of_indexCost
set_option pp.all true in
#check @SingularityLab.MatrixODE.PlateauFocusingBudget

#sg_audit_local
