import SingularityLab

/-!
# SG-10 audit (whole library: SG-01 … SG-10 modules)

1. `#sg_audit` — unchanged from SG-04 … SG-09: every constant of every `SingularityLab` module in
   the actual import closure is enumerated (public, private and generated), its axiom closure is
   computed and the audit **fails** on any axiom outside `{propext, Classical.choice, Quot.sound}`
   or any declared `axiom`; every elision `⋯` is classified.
2. `#sg10_dep_check` — module-membership traversal through private/generated constants of the six
   SG-10 modules (`EinsteinTrace`, `StressTensor`, `MatterConvergence`, `MatterBudgetHP`,
   `MatterControls`, `MatterKinetic`):
   * tier A (core 10A–10C: the first four modules) and tier C (`MatterControls` except the κ = 0
     negative control): no constant may reach the pointwise `RicciConvergence` /
     `TimelikeRicciConvergence` / `NullRicciConvergence`, the pointwise ⇒ average shortcuts, the
     null half-line condition or its focusing/exit/HP descendants, nor the kinetic / κ = 0 tier.
     They legitimately reach the actual Ricci tensor, the full Einstein equation and the SG-09
     roots;
   * tier K (`MatterKinetic` and the κ = 0 negative control) is listed separately: the kinetic
     comparison to `RicciConvergence` legitimately consumes the pointwise predicates;
   * structural: the independent matter definitions (`StressTensorField`, `CovectorField`, the
     matter contractions, averages, budgets and triggers) must not reach `ricA`, `ricci`,
     `ricciForm`, `scalarCurvature` or `einsteinForm`; `EinsteinEquationAt` must reach the actual
     Ricci tensor, the scalar curvature and the stress tensor;
   * positive controls: Ricci form → actual `ricci` / `riemOp` / `trace`, metric trace → actual
     `g.inverse`, trace reversal → full Einstein equation, matter roots → SG-09 roots, matter
     point-source control → actual q ≡ 2 Ricci and the SG-09 finite-window lemma.
3. `#print axioms` of the headline results, complete `#print` of the new definitions, `pp.all` of
   the headline types.
4. `#sg_audit_local` (audit source self-coverage).

Earlier audit files (SG-01 … SG-09) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG10Audit.lean`.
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
elab "#sg10_dep_check" : command => do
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
  let newModsA : List Name := [`SingularityLab.Geometry.EinsteinTrace,
    `SingularityLab.Geometry.StressTensor, `SingularityLab.Geometry.MatterConvergence,
    `SingularityLab.Geometry.MatterBudgetHP]
  let ctlMod : Name := `SingularityLab.Geometry.MatterControls
  let kinMod : Name := `SingularityLab.Geometry.MatterKinetic
  let kappaPrefixes : List String := ["SingularityLab.Geometry.negDt",
    "SingularityLab.Geometry.negT_kN", "SingularityLab.Geometry.kappa_range"]
  let mut tierA : Array Name := #[]
  let mut tierC : Array Name := #[]
  let mut tierK : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if newModsA.contains mod then
      for n in env.header.moduleData[i]!.constNames do
        tierA := tierA.push n
    else if mod == ctlMod then
      for n in env.header.moduleData[i]!.constNames do
        if kappaPrefixes.any (fun p => n.toString.startsWith p) then
          tierK := tierK.push n
        else
          tierC := tierC.push n
    else if mod == kinMod then
      for n in env.header.moduleData[i]!.constNames do
        tierK := tierK.push n
  if tierA.isEmpty || tierC.isEmpty || tierK.isEmpty then
    throwError m!"SG-DEP FAIL: an SG-10 tier is empty (A {tierA.size}, C {tierC.size}, K {tierK.size})"
  let forbiddenA := pointwise ++ shortcuts ++ halfLine
  let mut offTotal := 0
  for r in tierA ++ tierC do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbiddenA.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on {hits}"
    let hitsK := tierK.toList.filter ds.contains
    unless hitsK.isEmpty do
      throwError m!"SG-DEP FAIL: {r} reaches the kinetic / kappa-zero tier: {hitsK}"
    unless r.isInternal do
      logInfo m!"[dep] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {forbiddenA.length} forbidden, none of the kinetic / kappa-zero tier"
  let mut kReach := 0
  for r in tierK do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := (pointwise ++ shortcuts).filter ds.contains
    if !hits.isEmpty then kReach := kReach + 1
    unless r.isInternal do
      logInfo m!"[dep-K] {r}: {own} project constants traversed; reaches {hits.length} pointwise/shortcut constants (allowed in this tier)"
  -- structural: the independent matter definitions never mention the Ricci data
  let ricciNames : List Name := [``LorentzSpacetime.ricA, ``LorentzMetric.ricci,
    ``LorentzMetric.ricciForm, ``LorentzMetric.scalarCurvature, ``LorentzMetric.einsteinForm]
  let matterDefs : List Name := [``SingularityLab.Geometry.StressTensorField,
    ``SingularityLab.Geometry.CovectorField, ``LorentzSpacetime.matterFormA,
    ``LorentzSpacetime.traceTA, ``LorentzSpacetime.fluxT, ``LorentzSpacetime.traceT,
    ``LorentzSpacetime.timelikeMatterIntegrand, ``LorentzSpacetime.TimelikeMatterPlateauAverage,
    ``LorentzSpacetime.NullMatterPlateauAverage, ``LorentzSpacetime.matterIndexCost,
    ``LorentzSpacetime.matterPlateauFocusingBudget, ``LorentzSpacetime.hasMatterNullFiniteBudget,
    ``LorentzSpacetime.TrappedSurfaceMatterBudget, ``LorentzSpacetime.ReconvergingMatterBudget,
    ``LorentzSpacetime.HPMatterBudgetTrappingCondition,
    ``LorentzSpacetime.HPMatterBudgetTrappingConditionDual, ``LorentzMetric.nGCovect,
    ``LorentzMetric.kineticStress, ``LorentzMetric.traceG, ``LorentzMetric.formTrace]
  for r in matterDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := ricciNames.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: independent matter definition {r} depends on Ricci data {hits}"
  let (dE, _, _) := sgDepsMod env ``LorentzSpacetime.EinsteinEquationAt
  for f in [``LorentzMetric.ricci, ``LorentzMetric.scalarCurvature, ``LorentzSpacetime.chartScal,
      ``SingularityLab.Geometry.StressTensorField] do
    unless dE.contains f do
      throwError m!"SG-DEP FAIL: positive control: EinsteinEquationAt does not reach {f}"
  -- positive controls: the checker does see the real machinery
  let controls : List (Name × Name) := [
    -- 10A: Ricci form is the actual Ricci tensor, scalar curvature is the metric trace
    (``LorentzMetric.scalarCurvature, ``LorentzMetric.ricciForm),
    (``LorentzMetric.ricciForm, ``LorentzMetric.ricciInner),
    (``LorentzMetric.ricciInner, ``LorentzMetric.ricci),
    (``LorentzMetric.scalarCurvature, ``LorentzMetric.riemOp),
    (``LorentzMetric.scalarCurvature, ``LorentzMetric.riem),
    (``LorentzMetric.scalarCurvature, ``LinearMap.trace),
    (``LorentzMetric.traceG, ``LorentzMetric.formTrace),
    (``LorentzMetric.traceG, ``ContinuousLinearMap.inverse),
    (``LorentzMetric.traceG, ``LorentzMetric.g),
    (``LorentzMetric.traceG_eq_pullForm, ``SingularityLab.Geometry.trace_pullForm),
    (``SingularityLab.Geometry.trace_pullForm, ``SingularityLab.Geometry.trace_conj_inv),
    (``SingularityLab.Geometry.trace_conj_inv, ``LinearMap.trace_comp_comm'),
    (``LorentzSpacetime.chartScal_transition, ``LorentzSpacetime.ricci_transition),
    (``LorentzSpacetime.chartScal_transition, ``LorentzMetric.formTrace_pullForm),
    (``LorentzSpacetime.chartEinstein_transition, ``LorentzSpacetime.chartScal_transition),
    (``LorentzSpacetime.traceT_transition, ``SingularityLab.Geometry.StressTensorField.compat),
    -- trace reversal reaches the full Einstein equation and the metric trace
    (``LorentzSpacetime.ricci_eq_traceReversed, ``LorentzSpacetime.scalar_of_einsteinAt),
    (``LorentzSpacetime.ricci_eq_traceReversed, ``LorentzSpacetime.EinsteinEquationAt),
    (``LorentzSpacetime.scalar_of_einsteinAt, ``LorentzSpacetime.einsteinForm_eq_of_at),
    (``LorentzSpacetime.scalar_of_einsteinAt, ``LorentzMetric.traceG_self_four),
    (``LorentzSpacetime.einsteinAt_of_traceReversed, ``LorentzSpacetime.EinsteinEquationAt),
    -- 10B: matter averages are tied to the geometric averages through the Einstein equation
    (``LorentzSpacetime.nullMatter_iff_nullPlateau,
      ``LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage),
    (``LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage,
      ``LorentzSpacetime.fluxT_eq_ricA_null),
    (``LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage,
      ``LorentzSpacetime.plateauAverageNonneg_pos_mul),
    (``LorentzSpacetime.timelikeMatter_iff_timelikePlateau,
      ``LorentzSpacetime.TimelikeMatterPlateauAverage.implies_timelikePlateauAverage),
    (``LorentzSpacetime.TimelikeMatterPlateauAverage.implies_timelikePlateauAverage,
      ``LorentzSpacetime.timelikePlateauAverage_iff_unit),
    (``LorentzSpacetime.ricA_eq_timelikeMatterIntegrand, ``LorentzSpacetime.ricA_eq_matterTimelike),
    (``LorentzSpacetime.ricA_eq_matterTimelike, ``LorentzSpacetime.scalar_of_einsteinAt),
    -- 10C: budget bridge, window lemma and the SG-09 finite lemma
    (``LorentzSpacetime.matterIndexCost_eq_indexCost, ``LorentzSpacetime.halfQ_fluxT_eq),
    (``LorentzSpacetime.halfQ_fluxT_eq, ``LorentzSpacetime.fluxT_eq_ricA_null_pointwise),
    (``LorentzSpacetime.fluxT_eq_ricA_null_pointwise, ``LorentzSpacetime.fluxT_eq_ricA_null),
    (``LorentzSpacetime.fluxT_eq_ricA_null, ``LorentzSpacetime.EinsteinEquationAt),
    (``LorentzSpacetime.matterIndexCost_eq_indexCost_window,
      ``LorentzSpacetime.halfQ_fluxT_eq_window),
    (``LorentzSpacetime.halfQ_fluxT_eq_window, ``LorentzSpacetime.fluxT_eq_ricA_null_at),
    (``LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along,
      ``LorentzSpacetime.conjugate_of_finiteWindow_null_along),
    (``LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along,
      ``LorentzSpacetime.matterIndexCost_eq_indexCost_window),
    (``LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along,
      ``LorentzSpacetime.exists_det_zero_null_budget_along),
    (``LorentzSpacetime.exists_conjugate_of_matterPointBudget_along,
      ``LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along),
    (``LorentzSpacetime.hasMatterNullFiniteBudget.implies, ``LorentzSpacetime.normal_cCone),
    (``LorentzSpacetime.ReconvergingMatterBudget.implies, ``LorentzSpacetime.geodAt_null_of_univ),
    (``LorentzSpacetime.trappedSurfaceMatterBudget_iff,
      ``LorentzSpacetime.HasNullFiniteBudget.implies_matter),
    (``LorentzSpacetime.reconvergingMatterBudget_iff,
      ``LorentzSpacetime.ReconvergingFiniteBudget.implies_matter),
    -- roots reach the SG-09 roots and the original compact-hypersurface root
    (``LorentzSpacetime.hawking_penrose_matterBudget, ``LorentzSpacetime.hawking_penrose_finiteBudget),
    (``LorentzSpacetime.hawking_penrose_matterBudget, ``LorentzSpacetime.nullMatter_iff_nullPlateau),
    (``LorentzSpacetime.hawking_penrose_matterBudget,
      ``LorentzSpacetime.TimelikeMatterPlateauAverage.implies_timelikePlateauAverage),
    (``LorentzSpacetime.hawking_penrose_matterBudget,
      ``LorentzSpacetime.HPMatterBudgetTrappingCondition.implies_finiteBudget),
    (``LorentzSpacetime.hawking_penrose_matterBudget,
      ``LorentzSpacetime.incomplete_of_compactHypersurface_fullavg),
    (``LorentzSpacetime.hawking_penrose_matterBudget_dual,
      ``LorentzSpacetime.hawking_penrose_finiteBudget_dual),
    (``LorentzSpacetime.hawking_penrose_matterBudget_dual,
      ``LorentzSpacetime.HPMatterBudgetTrappingConditionDual.implies_finiteBudget),
    (``LorentzSpacetime.hawking_penrose_matterBudget_witness,
      ``LorentzSpacetime.hawking_penrose_matterBudget),
    (``LorentzSpacetime.hawking_penrose_matterBudget_witness, ``LorentzSpacetime.exists_incomplete_end),
    (``LorentzSpacetime.hawking_penrose_matterBudget_dual_witness,
      ``LorentzSpacetime.hawking_penrose_matterBudget_dual),
    (``LorentzSpacetime.HPMatterBudgetTrappingCondition.implies_finiteBudget,
      ``LorentzSpacetime.ReconvergingMatterBudget.implies),
    (``LorentzSpacetime.HPMatterBudgetTrappingCondition.implies_finiteBudget,
      ``LorentzSpacetime.TrappedSurfaceMatterBudget.implies_finiteBudget),
    (``LorentzSpacetime.TrappedSurfaceMatterBudget.implies_finiteBudget,
      ``LorentzSpacetime.hasMatterNullFiniteBudget.implies),
    -- 10D control 2: the q = 2 plane wave reaches the actual connection, curvature and SG-09 lemma
    (``SingularityLab.Geometry.qTwo_matter_conjugate,
      ``LorentzSpacetime.exists_conjugate_of_matterPointBudget_along),
    (``SingularityLab.Geometry.qTwo_matter_conjugate, ``SingularityLab.Geometry.qTwo_EFE),
    (``SingularityLab.Geometry.qTwo_matter_conjugate, ``SingularityLab.Geometry.qTwo_matterBudget),
    (``SingularityLab.Geometry.qTwo_matterBudget,
      ``LorentzSpacetime.matterIndexCost_eq_indexCost_window),
    (``SingularityLab.Geometry.qTwo_matterBudget, ``PlaneWave.has_pointBudget),
    (``SingularityLab.Geometry.qTwo_matter_conjugate, ``PlaneWave.covDA_pw),
    (``SingularityLab.Geometry.qTwo_matter_conjugate, ``PlaneWave.riem_eq),
    (``SingularityLab.Geometry.qTwo_matter_conjugate,
      ``LorentzSpacetime.conjugate_of_finiteWindow_null_along),
    (``SingularityLab.Geometry.qTwo_EFE, ``PlaneWave.ricci_eq),
    (``SingularityLab.Geometry.qTwo_EFE, ``SingularityLab.Geometry.qTwo_chartScal_zero),
    (``SingularityLab.Geometry.qTwo_chartScal_zero, ``SingularityLab.Geometry.qTwo_ricciForm),
    (``SingularityLab.Geometry.qTwo_ricciForm, ``PlaneWave.ricci_eq),
    (``SingularityLab.Geometry.qTwo_traceT, ``SingularityLab.Geometry.qTwo_traceG_du),
    (``SingularityLab.Geometry.qTwo_traceG_du, ``LorentzMetric.formTrace_rankOne),
    (``SingularityLab.Geometry.qTwo_kappa_flux_eq_ricA, ``PlaneWave.ricA_gamN_two),
    -- 10D control 1: Minkowski with an independent T = eta
    (``SingularityLab.Geometry.minkowski_EFE_gT, ``Minkowski.minkowski_ricci),
    (``SingularityLab.Geometry.minkowski_EFE_gT, ``SingularityLab.Geometry.minkowski_chartScal_zero),
    (``SingularityLab.Geometry.minkowski_chartScal_zero, ``SingularityLab.Geometry.mink_ricciForm_zero),
    (``SingularityLab.Geometry.mink_ricciForm_zero, ``Minkowski.minkowski_ricci),
    (``SingularityLab.Geometry.minkowski_ricci_timelike_contraction,
      ``LorentzSpacetime.ricA_eq_matterTimelike),
    (``SingularityLab.Geometry.minkowski_ricci_timelike_contraction,
      ``SingularityLab.Geometry.minkowski_EFE_gT),
    (``SingularityLab.Geometry.minkowski_dropLambda_contraction,
      ``SingularityLab.Geometry.minkowski_traceG_eta),
    (``SingularityLab.Geometry.minkowski_traceG_eta, ``LorentzMetric.traceG_self_four),
    -- 10D control 3: metric trace sign and the non-orthogonal shear
    (``SingularityLab.Geometry.minkowski_traceG_dtdt, ``SingularityLab.Geometry.formTrace_eta_cf00),
    (``SingularityLab.Geometry.formTrace_eta_cf00, ``LorentzMetric.formTrace_rankOne),
    (``SingularityLab.Geometry.formTrace_eta_cf00, ``SingularityLab.Geometry.eta_inverse_proj0),
    (``SingularityLab.Geometry.shear_traceG_invariant, ``LorentzMetric.formTrace_pullForm),
    (``SingularityLab.Geometry.shear_traceG_invariant, ``SingularityLab.Geometry.shearL_isInvertible),
    (``SingularityLab.Geometry.shear_traceG_invariant, ``SingularityLab.Geometry.formTrace_eta_cf00),
    (``SingularityLab.Geometry.trace_neq_diagSum, ``SingularityLab.Geometry.minkowski_traceG_dtdt),
    -- 10D control 4: kappa = 0 range control (tier K)
    (``SingularityLab.Geometry.negDt_kappaZero_control, ``SingularityLab.Geometry.negDt_EFE),
    (``SingularityLab.Geometry.negDt_kappaZero_control, ``Minkowski.minkowski_ricci),
    (``SingularityLab.Geometry.negDt_kappaZero_control, ``SingularityLab.Geometry.negDt_kN_cCone),
    -- kinetic one-form algebra and space-time layer
    (``LorentzMetric.ricci_eq_kineticSquare, ``LorentzMetric.traceG_kineticStress),
    (``LorentzMetric.traceG_kineticStress, ``LorentzMetric.formTrace_rankOne),
    (``LorentzMetric.traceG_kineticStress, ``LorentzMetric.traceG_self_four),
    (``LorentzMetric.ricci_nonneg_of_kineticEFE, ``LorentzMetric.ricci_eq_kineticSquare),
    (``LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq, ``LorentzMetric.ricci_eq_kineticSquare),
    (``LorentzSpacetime.KineticEinsteinEquation.ricciConvergence, ``LorentzSpacetime.RicciConvergence),
    (``LorentzSpacetime.KineticEinsteinEquation.ricciConvergence,
      ``LorentzSpacetime.KineticEinsteinEquation.ricci_nonneg),
    (``LorentzSpacetime.KineticEinsteinEquation.null_and_average,
      ``LorentzSpacetime.RicciConvergence.null_and_average),
    (``LorentzSpacetime.KineticEinsteinEquation.average_and_halfline,
      ``LorentzSpacetime.RicciConvergence.average_and_halfline)]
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
  logInfo m!"SG-DEP PASS: tier A {tierA.size} and tier C {tierC.size} constants avoid {forbiddenA.length} forbidden constants and the kinetic / kappa-zero tier; tier K {tierK.size} constants listed separately ({kReach} reach pointwise/shortcut constants, allowed there); {matterDefs.length} independent matter definitions avoid {ricciNames.length} Ricci constants; {offTotal} off-namespace project constants traversed; {controls.length} positive controls listed"

#sg_audit

#sg10_dep_check

open SingularityLab.Geometry

-- SG-10 results: axiom closures
#print axioms SingularityLab.Geometry.LorentzMetric.formTrace
#print axioms SingularityLab.Geometry.LorentzMetric.traceG
#print axioms SingularityLab.Geometry.LorentzMetric.traceG_self_four
#print axioms SingularityLab.Geometry.LorentzMetric.traceG_eq_pullForm
#print axioms SingularityLab.Geometry.LorentzMetric.formTrace_pullForm
#print axioms SingularityLab.Geometry.LorentzMetric.ricciForm
#print axioms SingularityLab.Geometry.LorentzMetric.scalarCurvature
#print axioms SingularityLab.Geometry.LorentzMetric.einsteinForm
#print axioms SingularityLab.Geometry.LorentzMetric.formTrace_rankOne
#print axioms SingularityLab.Geometry.LorentzMetric.nGCovect
#print axioms SingularityLab.Geometry.LorentzMetric.kineticStress
#print axioms SingularityLab.Geometry.LorentzMetric.traceG_kineticStress
#print axioms SingularityLab.Geometry.LorentzMetric.traceReversed_kineticStress
#print axioms SingularityLab.Geometry.LorentzMetric.ricci_eq_kineticSquare
#print axioms SingularityLab.Geometry.LorentzMetric.ricci_nonneg_of_kineticEFE
#print axioms SingularityLab.Geometry.trace_pullForm
#print axioms SingularityLab.Geometry.StressTensorField
#print axioms SingularityLab.Geometry.CovectorField
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceT
#print axioms SingularityLab.Geometry.LorentzSpacetime.chartScal
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceT_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.chartScal_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.chartEinstein_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.EinsteinEquationAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalar_of_einsteinAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed
#print axioms SingularityLab.Geometry.LorentzSpacetime.einsteinAt_of_traceReversed
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterFormA
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceTA
#print axioms SingularityLab.Geometry.LorentzSpacetime.fluxT
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand
#print axioms SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.implies_nullMatterPlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikeMatter_iff_timelikePlateau
#print axioms SingularityLab.Geometry.LorentzSpacetime.einsteinEquation_rev_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterIndexCost
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost_window
#print axioms SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_matterPointBudget_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceMatterBudget_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_rev_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation
#print axioms SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq
#print axioms SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.null_and_average
#print axioms SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.average_and_halfline
#print axioms SingularityLab.Geometry.minkowskiT
#print axioms SingularityLab.Geometry.minkowski_EFE_gT
#print axioms SingularityLab.Geometry.minkowski_ricci_timelike_contraction
#print axioms SingularityLab.Geometry.minkowski_dropLambda_contraction
#print axioms SingularityLab.Geometry.qTwoT
#print axioms SingularityLab.Geometry.qTwo_EFE
#print axioms SingularityLab.Geometry.qTwo_fluxT_gamN
#print axioms SingularityLab.Geometry.qTwo_kappa_flux_eq_ricA
#print axioms SingularityLab.Geometry.qTwo_matterBudget
#print axioms SingularityLab.Geometry.qTwo_matter_conjugate
#print axioms SingularityLab.Geometry.qTwo_control_scope
#print axioms SingularityLab.Geometry.minkowski_traceG_dtdt
#print axioms SingularityLab.Geometry.coord_diagSum_dtdt
#print axioms SingularityLab.Geometry.trace_neq_diagSum
#print axioms SingularityLab.Geometry.shearL
#print axioms SingularityLab.Geometry.shearL_isInvertible
#print axioms SingularityLab.Geometry.shear_traceG_invariant
#print axioms SingularityLab.Geometry.shearL_pull_eta_ne
#print axioms SingularityLab.Geometry.negDtT
#print axioms SingularityLab.Geometry.negDt_EFE
#print axioms SingularityLab.Geometry.negDt_kappaZero_control

-- SG-10 new definitions: complete printouts
#print SingularityLab.Geometry.StressTensorField
#print SingularityLab.Geometry.CovectorField
#print LorentzMetric.formTrace
#print LorentzMetric.traceG
#print LorentzMetric.ricciForm
#print LorentzMetric.scalarCurvature
#print LorentzMetric.einsteinForm
#print LorentzMetric.nGCovect
#print LorentzMetric.kineticStress
#print LorentzSpacetime.traceT
#print LorentzSpacetime.EinsteinEquationAt
#print LorentzSpacetime.EinsteinEquation
#print LorentzSpacetime.matterFormA
#print LorentzSpacetime.traceTA
#print LorentzSpacetime.fluxT
#print LorentzSpacetime.timelikeMatterIntegrand
#print LorentzSpacetime.TimelikeMatterPlateauAverage
#print LorentzSpacetime.NullMatterPlateauAverage
#print LorentzSpacetime.matterIndexCost
#print LorentzSpacetime.matterPlateauFocusingBudget
#print LorentzSpacetime.hasMatterNullFiniteBudget
#print LorentzSpacetime.TrappedSurfaceMatterBudget
#print LorentzSpacetime.ReconvergingMatterBudget
#print LorentzSpacetime.HPMatterBudgetTrappingCondition
#print LorentzSpacetime.HPMatterBudgetTrappingConditionDual
#print LorentzSpacetime.KineticEinsteinEquation

-- SG-10 headline types (`pp.all`)
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_matterBudget
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_matterBudget_dual
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_matterBudget_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_matterBudget_dual_witness
set_option pp.all true in
#check @LorentzSpacetime.EinsteinEquation
set_option pp.all true in
#check @LorentzSpacetime.nullMatter_iff_nullPlateau
set_option pp.all true in
#check @LorentzSpacetime.timelikeMatter_iff_timelikePlateau
set_option pp.all true in
#check @LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along
set_option pp.all true in
#check @LorentzSpacetime.trappedSurfaceMatterBudget_iff
set_option pp.all true in
#check @LorentzSpacetime.reconvergingMatterBudget_iff
set_option pp.all true in
#check @SingularityLab.Geometry.qTwo_matter_conjugate
set_option pp.all true in
#check @SingularityLab.Geometry.minkowski_EFE_gT
set_option pp.all true in
#check @SingularityLab.Geometry.negDt_kappaZero_control
set_option pp.all true in
#check @LorentzMetric.ricci_eq_kineticSquare

#sg_audit_local
