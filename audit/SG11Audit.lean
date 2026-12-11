import SingularityLab

/-!
# SG-11 audit (whole library: SG-01 … SG-11 modules)

1. `#sg_audit` — unchanged audit: every constant of every `SingularityLab` module in the import
   closure, axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
2. `#sg11_dep_check` — dependency layering for the six SG-11 modules (`ScalarDifferential`,
   `ScalarStress`, `ScalarConvergence`, `ScalarHP`, `ScalarHessian`, `ScalarControls`):
   * tier A (11A/11B core: `ScalarDifferential`, `ScalarStress`, `ScalarConvergence`): no constant
     may reach the pointwise `RicciConvergence` / `TimelikeRicciConvergence` predicates or the
     pointwise⇒average shortcuts; they legitimately reach the real `fderiv`, the actual metric
     inverse, the full Einstein equation and the Ricci tensor;
   * tier H (`ScalarHessian`): the covariant Hessian / wave-operator layer; it may reach the real
     `Γ`, the second derivative and metric trace, and must **not** be used by the minimal root;
   * tier C (`ScalarHP`, `ScalarControls`): the roots and controls may reach the pointwise bridges
     (the scalar NCC is *proved* and pushed through the existing half-line bridge).
   * structural: `ScalarField`/`dform` must reach `fderiv` (a real differential, not a free
     covector); the scalar stress must reach the metric inverse; `ScalarTimelikePlateauAverage` must
     not reach `ricA` or any Ricci constant; `KleinGordon` must not be reachable from the minimal
     root `hawking_penrose_scalar`.
   * positive controls: dφ → fderiv; Hess → real Γ; box → metric trace; scalar contraction → full
     EFE; scalar roots → SG-06 half-line root and SG-10 matter root; q2 control → plane-wave Ricci.
3. `#print axioms` of the headline results, `#print` of the new definitions, `pp.all` of the
   headline types.
4. `#sg_audit_local` (audit source self-coverage).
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



open SingularityLab.Geometry in
elab "#sg11_dep_check" : command => do
  let env ← getEnv
  let pointwise : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike]
  let shortcuts : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.timelikePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence.null_and_average]
  let tierAMods : List Name := [`SingularityLab.Geometry.ScalarDifferential,
    `SingularityLab.Geometry.ScalarStress, `SingularityLab.Geometry.ScalarConvergence]
  let tierHMods : List Name := [`SingularityLab.Geometry.ScalarHessian]
  let tierCMods : List Name := [`SingularityLab.Geometry.ScalarHP,
    `SingularityLab.Geometry.ScalarControls]
  let mut tierA : Array Name := #[]
  let mut tierH : Array Name := #[]
  let mut tierC : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if tierAMods.contains mod then
      for n in env.header.moduleData[i]!.constNames do tierA := tierA.push n
    else if tierHMods.contains mod then
      for n in env.header.moduleData[i]!.constNames do tierH := tierH.push n
    else if tierCMods.contains mod then
      for n in env.header.moduleData[i]!.constNames do tierC := tierC.push n
  if tierA.isEmpty || tierH.isEmpty || tierC.isEmpty then
    throwError m!"SG-DEP FAIL: empty SG-11 tier (A {tierA.size}, H {tierH.size}, C {tierC.size})"
  let forbiddenA := pointwise ++ shortcuts
  let mut offTotal := 0
  for r in tierA do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbiddenA.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: tier A {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep-A] {r}: {own} project constants traversed ({off} outside the namespace); none of {forbiddenA.length} forbidden"
  for r in tierH do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbiddenA.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: tier H {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep-H] {r}: {own} project constants traversed; none forbidden"
  -- structural: the real differential, the real metric inverse, the average without Ricci
  let ricciNames : List Name := [``LorentzSpacetime.ricA, ``LorentzMetric.ricci,
    ``LorentzMetric.ricciForm, ``LorentzMetric.scalarCurvature, ``LorentzMetric.einsteinForm]
  let (dsForm, _, _) := sgDepsMod env ``SingularityLab.Geometry.ScalarField.dform
  unless dsForm.contains ``fderiv do
    throwError m!"SG-DEP FAIL: dφ is not built from fderiv"
  let (dsStress, _, _) := sgDepsMod env ``SingularityLab.Geometry.LorentzSpacetime.scalarStressChart
  unless dsStress.contains ``ContinuousLinearMap.inverse do
    throwError m!"SG-DEP FAIL: the scalar stress does not use the metric inverse"
  for r in [``SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage,
      ``SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand,
      ``SingularityLab.Geometry.ScalarField.dform,
      ``SingularityLab.Geometry.ScalarField.covector,
      ``SingularityLab.Geometry.LorentzSpacetime.scalarStressT] do
    let (ds, _, _) := sgDepsMod env r
    let hits := ricciNames.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on Ricci data {hits}"
  -- the minimal root must not consume Klein–Gordon
  let (dsRoot, _, _) := sgDepsMod env ``LorentzSpacetime.hawking_penrose_scalar
  for f in [``LorentzSpacetime.KleinGordon, ``LorentzSpacetime.EinsteinKGSystem,
      ``LorentzSpacetime.boxChart, ``LorentzSpacetime.hessChart] do
    if dsRoot.contains f then
      throwError m!"SG-DEP FAIL: the minimal root reaches {f}"
  -- positive controls
  let controls : List (Name × Name) := [
    (``SingularityLab.Geometry.ScalarField.dform, ``fderiv),
    (``SingularityLab.Geometry.ScalarField.dform_compat, ``fderiv),
    (``SingularityLab.Geometry.ScalarField.dform_compat,
      ``SingularityLab.Geometry.transition_contDiffAt),
    (``SingularityLab.Geometry.ScalarField.deriv_comp, ``SingularityLab.Geometry.hasDerivAt_chart),
    (``SingularityLab.Geometry.LorentzSpacetime.scalarDeriv_geodesic,
      ``SingularityLab.Geometry.ScalarField.deriv_comp),
    (``SingularityLab.Geometry.LorentzMetric.covectNorm, ``LorentzMetric.formTrace),
    (``SingularityLab.Geometry.LorentzMetric.potentialStressOf_pullForm,
      ``SingularityLab.Geometry.LorentzMetric.covectNorm_pullForm),
    (``SingularityLab.Geometry.LorentzMetric.covectNorm_pullForm,
      ``LorentzMetric.formTrace_pullForm),
    (``SingularityLab.Geometry.LorentzMetric.traceG_potentialStress,
      ``LorentzMetric.traceG_self_four),
    (``SingularityLab.Geometry.LorentzMetric.traceG_potentialStress,
      ``SingularityLab.Geometry.LorentzMetric.covectNorm_eq),
    (``SingularityLab.Geometry.LorentzMetric.traceReversed_potentialStress,
      ``SingularityLab.Geometry.LorentzMetric.traceG_potentialStress),
    (``SingularityLab.Geometry.LorentzSpacetime.scalarStress,
      ``SingularityLab.Geometry.LorentzMetric.potentialStressOf_pullForm),
    (``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar,
      ``LorentzSpacetime.ricci_eq_traceReversed),
    (``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar,
      ``SingularityLab.Geometry.LorentzSpacetime.scalarStress_traceReversed),
    (``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar_null,
      ``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar),
    (``SingularityLab.Geometry.LorentzSpacetime.scalar_nullRicciConvergence,
      ``LorentzSpacetime.NullRicciConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_scalarTimelikeIntegrand,
      ``SingularityLab.Geometry.LorentzSpacetime.scalarDeriv_geodesic),
    (``SingularityLab.Geometry.LorentzSpacetime.scalarTimelike_iff_timelikePlateau,
      ``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_unit),
    (``LorentzSpacetime.hawking_penrose_scalar, ``LorentzSpacetime.hawking_penrose_halfline),
    (``LorentzSpacetime.hawking_penrose_scalar,
      ``LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage),
    (``LorentzSpacetime.hawking_penrose_scalar_matter,
      ``LorentzSpacetime.hawking_penrose_matterBudget),
    (``LorentzSpacetime.hawking_penrose_scalar_matter,
      ``SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage_scalarStress),
    (``LorentzSpacetime.hawking_penrose_scalar_matter,
      ``SingularityLab.Geometry.LorentzSpacetime.nullMatterPlateauAverage_scalarStress),
    (``LorentzSpacetime.hawking_penrose_scalar_witness, ``LorentzSpacetime.exists_incomplete_end),
    (``SingularityLab.Geometry.LorentzMetric.hessForm, ``LorentzMetric.Γ),
    (``SingularityLab.Geometry.LorentzMetric.fderiv_fderiv_comp, ``fderiv),
    (``SingularityLab.Geometry.LorentzMetric.hessForm_symm,
      ``ContDiffAt.isSymmSndFDerivAt),
    (``SingularityLab.Geometry.LorentzSpacetime.hessChart_transition,
      ``SingularityLab.Geometry.LorentzMetric.fderiv_fderiv_comp),
    (``SingularityLab.Geometry.LorentzSpacetime.hessChart_transition,
      ``SingularityLab.Geometry.LorentzMetric.ChartMap.Γ_pullback_apply),
    (``SingularityLab.Geometry.LorentzSpacetime.boxChart, ``LorentzMetric.traceG),
    (``SingularityLab.Geometry.LorentzSpacetime.boxChart_transition,
      ``LorentzMetric.formTrace_pullForm),
    (``SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem,
      ``SingularityLab.Geometry.LorentzSpacetime.KleinGordon),
    (``SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem,
      ``SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation),
    (``SingularityLab.Geometry.phiU_scalarEFE,
      ``SingularityLab.Geometry.qTwo_EFE),
    (``SingularityLab.Geometry.phiU_scalarStress_chart,
      ``SingularityLab.Geometry.qTwo_traceG_du),
    (``SingularityLab.Geometry.phiU_hessChart_zero,
      ``SingularityLab.Geometry.PlaneWave.Γ_apply_zero),
    (``SingularityLab.Geometry.phiZero_scalarEFE,
      ``SingularityLab.Geometry.minkowski_EFE_gT),
    (``SingularityLab.Geometry.phiZero_KG,
      ``SingularityLab.Geometry.phiZero_box_zero),
    (``SingularityLab.Geometry.phiZero_UPlusOne_EFE_fails,
      ``SingularityLab.Geometry.phiZero_scalarStress_chart_UPlusOne)]
  for (r, f) in controls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  let (dsF, _, _) := sgDepsMod env ``SingularityLab.Geometry.LorentzSpacetime.fluxT_scalarStress_null
  unless dsF.contains ``SingularityLab.Geometry.LorentzSpacetime.scalarStress_chart_eq do
    throwError m!"SG-DEP FAIL: positive control: the scalar flux bridge is not seen"
  let (dsPriv, ownW, offW) := sgDepsMod env ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (_, ownP) := sgDepsPrefix env ``SingularityLab.Scalar.Example.hasDerivAt_W
  let priv := dsPriv.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: private-constant traversal {ownW} vs prefix {ownP}"
  logInfo m!"SG-DEP PASS: tier A {tierA.size}, tier H {tierH.size}, tier C {tierC.size} SG-11 constants; {forbiddenA.length} forbidden constants avoided by A and H; dφ→fderiv; stress→metric inverse; scalar average and dφ free of Ricci data; minimal root free of Klein–Gordon; {controls.length} positive controls; {offTotal} off-namespace project constants traversed"

#sg_audit

#sg11_dep_check

-- SG-11 results: axiom closures
#print axioms SingularityLab.Geometry.ScalarField
#print axioms SingularityLab.Geometry.ScalarField.chartRep
#print axioms SingularityLab.Geometry.ScalarField.dform
#print axioms SingularityLab.Geometry.ScalarField.value_transition
#print axioms SingularityLab.Geometry.ScalarField.dform_compat
#print axioms SingularityLab.Geometry.ScalarField.covector
#print axioms SingularityLab.Geometry.ScalarField.deriv_comp
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarDeriv_geodesic
#print axioms SingularityLab.Geometry.LorentzMetric.rankOne
#print axioms SingularityLab.Geometry.LorentzMetric.covectNorm
#print axioms SingularityLab.Geometry.LorentzMetric.covectNorm_eq
#print axioms SingularityLab.Geometry.LorentzMetric.pullForm_rankOne
#print axioms SingularityLab.Geometry.LorentzMetric.covectNorm_pullForm
#print axioms SingularityLab.Geometry.LorentzMetric.potentialStressOf
#print axioms SingularityLab.Geometry.LorentzMetric.potentialStressOf_pullForm
#print axioms SingularityLab.Geometry.LorentzMetric.potentialStress
#print axioms SingularityLab.Geometry.LorentzMetric.potentialStress_eq
#print axioms SingularityLab.Geometry.LorentzMetric.potentialStress_symm
#print axioms SingularityLab.Geometry.LorentzMetric.traceG_potentialStress
#print axioms SingularityLab.Geometry.LorentzMetric.traceReversed_potentialStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarStressChart
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarStressT
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarStress_chart_eq
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceT_scalarStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarStress_traceReversed
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalar_null_ricci_nonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalar_nullRicciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricA_eq_scalarTimelikeIntegrand
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalarTimelike_iff_timelikePlateau
#print axioms SingularityLab.Geometry.LorentzSpacetime.fluxT_scalarStress_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullMatterPlateauAverage_scalarStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand_scalarStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage_scalarStress
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalar_ricci_nonneg_of_potential_bound
#print axioms SingularityLab.Geometry.LorentzMetric.hessForm
#print axioms SingularityLab.Geometry.LorentzMetric.hessForm_apply
#print axioms SingularityLab.Geometry.LorentzMetric.hessForm_symm
#print axioms SingularityLab.Geometry.LorentzMetric.fderiv_fderiv_comp
#print axioms SingularityLab.Geometry.LorentzSpacetime.hessChart
#print axioms SingularityLab.Geometry.LorentzSpacetime.hessChart_apply
#print axioms SingularityLab.Geometry.LorentzSpacetime.hessChart_symm
#print axioms SingularityLab.Geometry.LorentzSpacetime.hessChart_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.boxChart
#print axioms SingularityLab.Geometry.LorentzSpacetime.boxChart_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.box
#print axioms SingularityLab.Geometry.LorentzSpacetime.KleinGordon
#print axioms SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem
#print axioms SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem.scalarEinstein
#print axioms SingularityLab.Geometry.phiU
#print axioms SingularityLab.Geometry.phiZero
#print axioms SingularityLab.Geometry.UZero
#print axioms SingularityLab.Geometry.UMinusOne
#print axioms SingularityLab.Geometry.UPlusOne
#print axioms SingularityLab.Geometry.deriv_UZero
#print axioms SingularityLab.Geometry.deriv_UMinusOne
#print axioms SingularityLab.Geometry.deriv_UPlusOne
#print axioms SingularityLab.Geometry.phiU_dform
#print axioms SingularityLab.Geometry.phiZero_dform
#print axioms SingularityLab.Geometry.covectNorm_proj0_qTwo
#print axioms SingularityLab.Geometry.phiU_scalarStress_chart
#print axioms SingularityLab.Geometry.phiU_scalarStress_eq_qTwoT
#print axioms SingularityLab.Geometry.phiU_scalarEFE
#print axioms SingularityLab.Geometry.phiU_hessChart_zero
#print axioms SingularityLab.Geometry.phiU_box_zero
#print axioms SingularityLab.Geometry.phiU_KG
#print axioms SingularityLab.Geometry.phiU_EinsteinKG
#print axioms SingularityLab.Geometry.phiU_deriv_gamN
#print axioms SingularityLab.Geometry.phiU_flux_eq_one
#print axioms SingularityLab.Geometry.phiU_ricA_eq_two
#print axioms SingularityLab.Geometry.phiU_control_scope
#print axioms SingularityLab.Geometry.covectNorm_zero
#print axioms SingularityLab.Geometry.mink_chart_metric
#print axioms SingularityLab.Geometry.phiZero_fderiv_fderiv
#print axioms SingularityLab.Geometry.phiZero_hessChart_zero
#print axioms SingularityLab.Geometry.phiZero_scalarStress_chart
#print axioms SingularityLab.Geometry.phiZero_scalarStress_eq_minkowskiT
#print axioms SingularityLab.Geometry.phiZero_scalarEFE
#print axioms SingularityLab.Geometry.phiZero_box_zero
#print axioms SingularityLab.Geometry.phiZero_KG
#print axioms SingularityLab.Geometry.phiZero_EinsteinKG
#print axioms SingularityLab.Geometry.phiZero_timelike_kernel
#print axioms SingularityLab.Geometry.phiZero_scalarStress_chart_UPlusOne
#print axioms SingularityLab.Geometry.phiZero_UPlusOne_EFE_fails
#print axioms SingularityLab.Geometry.phiZero_UPlusOne_residual

-- SG-11 new definitions: complete printouts
#print SingularityLab.Geometry.ScalarField
#print SingularityLab.Geometry.ScalarField.dform
#print SingularityLab.Geometry.ScalarField.covector
#print SingularityLab.Geometry.LorentzMetric.covectNorm
#print SingularityLab.Geometry.LorentzMetric.potentialStressOf
#print SingularityLab.Geometry.LorentzSpacetime.scalarStressChart
#print SingularityLab.Geometry.LorentzSpacetime.scalarStressT
#print SingularityLab.Geometry.LorentzSpacetime.scalarStress
#print SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation
#print SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand
#print SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage
#print SingularityLab.Geometry.LorentzMetric.hessForm
#print SingularityLab.Geometry.LorentzSpacetime.hessChart
#print SingularityLab.Geometry.LorentzSpacetime.boxChart
#print SingularityLab.Geometry.LorentzSpacetime.box
#print SingularityLab.Geometry.LorentzSpacetime.KleinGordon
#print SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem
#print SingularityLab.Geometry.phiU
#print SingularityLab.Geometry.phiZero

open SingularityLab.Geometry
-- SG-11 headline types (pp.all)
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_dual
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_matter
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_matter_dual
set_option pp.all true in
#check @LorentzSpacetime.ScalarEinsteinEquation
set_option pp.all true in
#check @LorentzSpacetime.ScalarTimelikePlateauAverage
set_option pp.all true in
#check @LorentzSpacetime.EinsteinKGSystem
set_option pp.all true in
#check @LorentzSpacetime.KleinGordon
set_option pp.all true in
#check @LorentzSpacetime.hessChart_transition
set_option pp.all true in
#check @LorentzSpacetime.boxChart_transition
set_option pp.all true in
#check @ScalarField.dform_compat
set_option pp.all true in
#check @ScalarField.covector
set_option pp.all true in
#check @LorentzMetric.traceG_potentialStress
set_option pp.all true in
#check @SingularityLab.Geometry.phiU_KG
set_option pp.all true in
#check @SingularityLab.Geometry.phiZero_KG
set_option pp.all true in
#check @SingularityLab.Geometry.phiZero_UPlusOne_EFE_fails

#sg_audit_local
