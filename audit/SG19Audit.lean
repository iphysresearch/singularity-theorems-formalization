import SingularityLab

/-!
# SG-19 audit (whole library: SG-01 … SG-19 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg19_dep_check` — dependency layering for the eight SG-19 modules:
   * the **core** (`C2SpacetimeDefs`, `C2Spacetime`) reaches neither the smooth `LorentzMetric`
     nor the smooth `LorentzSpacetime`; its project dependencies lie in the Lorentz/Koszul algebra,
     the SG-17 `C²` layer, the SG-18 core covariance layer and itself, plus — from the frozen
     `Spacetime`/`Along`/`AlongODE` modules — only the listed metric-independent chart tools;
   * the **controls** (`C2TwoChartDefs`, `C2TwoChart`, `SG18ControlCompletion`) never reach the
     smooth space-time, chart-change, flow, HP, analysis or bridge modules;
   * no SG-19 production theorem is stored in an input definition or in a C1 target Prop;
   * `LorentzSpacetimeC2` has exactly the fields metric/domain/compat/timeField/
     timeField_timelike/timeField_cont/timeField_compat;
   * positive controls: the core calls the SG-17 IVP/uniqueness/conservation and the SG-18
     covariance theorems; the control calls the general SG-19 maximal/uniqueness/norm theorems.
3. `#sg19_regularity_inputs` — regularity/premise input audit of the core theorems.
4. `#print axioms` of every SG-19 declaration, `#print` of the input definitions, `pp.all` of the
   headline types.  The expected targets were fixed at C1 = 74730dd (`SG19Spec.lean`, before any
   main proof) and are closed by `audit/SG19Expected.lean`.
5. `#sg_audit_local`.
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
elab "#sg19_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2SpacetimeDefs,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.C2TwoChartDefs,
    `SingularityLab.Geometry.SG19Spec,
    `SingularityLab.Geometry.SG18ControlCompletion,
    `SingularityLab.Geometry.C2Spacetime,
    `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2TwoChart]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  let modOf : Name → Option Name := fun n =>
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  -- the core may reach only: the pointwise Lorentz algebra / Koszul helpers, the SG-17 `C²`
  -- layer, the SG-18 core covariance layer, its own two modules, and -- from the frozen smooth
  -- modules `Spacetime`/`Along`/`AlongODE` -- ONLY the listed metric-independent chart tools
  let coreAllowedMods : List Name := [`SingularityLab.Geometry.Lorentz,
    `SingularityLab.Geometry.LeviCivita,
    `SingularityLab.Geometry.C2Defs,
    `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature,
    `SingularityLab.Geometry.C2Geodesic,
    `SingularityLab.Geometry.C2ChartDefs,
    `SingularityLab.Geometry.C2Chart,
    `SingularityLab.Geometry.C2SpacetimeDefs,
    `SingularityLab.Geometry.C2Spacetime]
  let reuseMods : List Name := [`SingularityLab.Geometry.Spacetime,
    `SingularityLab.Geometry.Along,
    `SingularityLab.Geometry.AlongODE]
  let reuse : List Name := [``SingularityLab.Geometry.transition,
    ``SingularityLab.Geometry.transition_contDiffOn,
    ``SingularityLab.Geometry.transition_contDiffAt,
    ``SingularityLab.Geometry.transition_isInvertible,
    ``SingularityLab.Geometry.transition_apply,
    ``SingularityLab.Geometry.transition_apply_chart,
    ``SingularityLab.Geometry.mem_transition_source,
    ``SingularityLab.Geometry.transition_comp_eventuallyEq,
    ``SingularityLab.Geometry.trD,
    ``SingularityLab.Geometry.trD_comp,
    ``SingularityLab.Geometry.trD_self,
    ``SingularityLab.Geometry.trD_inv,
    ``SingularityLab.Geometry.trD_injective,
    ``SingularityLab.Geometry.rep,
    ``SingularityLab.Geometry.vel,
    ``SingularityLab.Geometry.CurveDiffAt,
    ``SingularityLab.Geometry.eventually_mem_source,
    ``SingularityLab.Geometry.chart_curve_eventuallyEq,
    ``SingularityLab.Geometry.hasDerivAt_chart,
    ``SingularityLab.Geometry.curveDiffAt_of_chart,
    ``SingularityLab.Geometry.deriv_chart,
    ``SingularityLab.Geometry.vel_congr,
    ``SingularityLab.Geometry.subset_of_open_closed,
    ``SingularityLab.Geometry.isPreconnected_inter_real]
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.met,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.metric_germ,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.mono,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_local,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart_pullback_g,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riem_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricci_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.curveDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.hasDerivAt_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_Ioo_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart_Ioo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_iff_deriv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_chart_pair,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.congr_mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.g_trD,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const]
  let bridgeAll : List Name := [``SingularityLab.Geometry.LorentzSpacetime.toC2,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_metric,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isMaximal_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_gA,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_bridge]
  let ctlAll : List Name := [``SingularityLab.Geometry.TwoChart.E4,
    ``SingularityLab.Geometry.TwoChart.Carrier,
    ``SingularityLab.Geometry.TwoChart.H,
    ``SingularityLab.Geometry.TwoChart.H_apply,
    ``SingularityLab.Geometry.TwoChart.H_symm_apply,
    ``SingularityLab.Geometry.TwoChart.P,
    ``SingularityLab.Geometry.TwoChart.Pinv,
    ``SingularityLab.Geometry.TwoChart.P_zero,
    ``SingularityLab.Geometry.TwoChart.Pinv_zero,
    ``SingularityLab.Geometry.TwoChart.P_Pinv,
    ``SingularityLab.Geometry.TwoChart.Pinv_P,
    ``SingularityLab.Geometry.TwoChart.contDiff_P,
    ``SingularityLab.Geometry.TwoChart.contDiff_Pinv,
    ``SingularityLab.Geometry.TwoChart.eMinus,
    ``SingularityLab.Geometry.TwoChart.ePlus,
    ``SingularityLab.Geometry.TwoChart.eMinus_apply,
    ``SingularityLab.Geometry.TwoChart.eMinus_symm_apply,
    ``SingularityLab.Geometry.TwoChart.ePlus_apply,
    ``SingularityLab.Geometry.TwoChart.ePlus_symm_apply,
    ``SingularityLab.Geometry.TwoChart.eMinus_source,
    ``SingularityLab.Geometry.TwoChart.eMinus_target,
    ``SingularityLab.Geometry.TwoChart.ePlus_source,
    ``SingularityLab.Geometry.TwoChart.ePlus_target,
    ``SingularityLab.Geometry.TwoChart.atlas_eq,
    ``SingularityLab.Geometry.TwoChart.chartAt_eq,
    ``SingularityLab.Geometry.TwoChart.eMinus_mem,
    ``SingularityLab.Geometry.TwoChart.ePlus_mem,
    ``SingularityLab.Geometry.TwoChart.mem_atlas_iff,
    ``SingularityLab.Geometry.TwoChart.coe_trans_mm,
    ``SingularityLab.Geometry.TwoChart.coe_trans_mp,
    ``SingularityLab.Geometry.TwoChart.coe_trans_pm,
    ``SingularityLab.Geometry.TwoChart.coe_trans_pp,
    ``SingularityLab.Geometry.TwoChart.phys,
    ``SingularityLab.Geometry.TwoChart.phys_eMinus,
    ``SingularityLab.Geometry.TwoChart.phys_ePlus,
    ``SingularityLab.Geometry.TwoChart.contDiff_phys,
    ``SingularityLab.Geometry.TwoChart.Kmap,
    ``SingularityLab.Geometry.TwoChart.Kmap_apply,
    ``SingularityLab.Geometry.TwoChart.DP,
    ``SingularityLab.Geometry.TwoChart.DPinv,
    ``SingularityLab.Geometry.TwoChart.DP_apply,
    ``SingularityLab.Geometry.TwoChart.DPinv_apply,
    ``SingularityLab.Geometry.TwoChart.hasFDerivAt_sq0,
    ``SingularityLab.Geometry.TwoChart.hasFDerivAt_P,
    ``SingularityLab.Geometry.TwoChart.hasFDerivAt_Pinv,
    ``SingularityLab.Geometry.TwoChart.fderiv_phys_eMinus,
    ``SingularityLab.Geometry.TwoChart.fderiv_phys_ePlus,
    ``SingularityLab.Geometry.TwoChart.DPinv_DP,
    ``SingularityLab.Geometry.TwoChart.DP_DPinv,
    ``SingularityLab.Geometry.TwoChart.isInvertible_DPinv,
    ``SingularityLab.Geometry.TwoChart.isInvertible_fderiv_phys,
    ``SingularityLab.Geometry.TwoChart.physChart,
    ``SingularityLab.Geometry.TwoChart.physChart_φ,
    ``SingularityLab.Geometry.TwoChart.timeF,
    ``SingularityLab.Geometry.TwoChart.fderiv_phys_timeF,
    ``SingularityLab.Geometry.TwoChart.timeF_eq,
    ``SingularityLab.Geometry.TwoChart.timeF_eMinus,
    ``SingularityLab.Geometry.TwoChart.timeF_ePlus,
    ``SingularityLab.Geometry.TwoChart.g_e0_e0,
    ``SingularityLab.Geometry.TwoChart.phys_transition,
    ``SingularityLab.Geometry.TwoChart.fderiv_phys_transition,
    ``SingularityLab.Geometry.TwoChart.S,
    ``SingularityLab.Geometry.TwoChart.gamma,
    ``SingularityLab.Geometry.TwoChart.transition_mp_coe,
    ``SingularityLab.Geometry.TwoChart.transition_pm_coe,
    ``SingularityLab.Geometry.TwoChart.transition_mp_source,
    ``SingularityLab.Geometry.TwoChart.control_atlas,
    ``SingularityLab.Geometry.TwoChart.metric_g,
    ``SingularityLab.Geometry.TwoChart.metric_eMinus_g,
    ``SingularityLab.Geometry.TwoChart.metric_ePlus_g,
    ``SingularityLab.Geometry.TwoChart.timeField_eq,
    ``SingularityLab.Geometry.TwoChart.control_metric,
    ``SingularityLab.Geometry.TwoChart.H_gamma,
    ``SingularityLab.Geometry.TwoChart.H_gamma_zero,
    ``SingularityLab.Geometry.TwoChart.eMinus_gamma,
    ``SingularityLab.Geometry.TwoChart.cPlus,
    ``SingularityLab.Geometry.TwoChart.ePlus_gamma,
    ``SingularityLab.Geometry.TwoChart.cPlus_zero,
    ``SingularityLab.Geometry.TwoChart.Pinv_cPlus,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_cPlus,
    ``SingularityLab.Geometry.TwoChart.contDiff_cPlus,
    ``SingularityLab.Geometry.TwoChart.contDiff_gam,
    ``SingularityLab.Geometry.TwoChart.gam_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.eMinus_geodesic,
    ``SingularityLab.Geometry.TwoChart.ePlus_geodesic,
    ``SingularityLab.Geometry.TwoChart.gamma_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gamma_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gamma_not_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gamma_not_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gamma_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.vel_gamma,
    ``SingularityLab.Geometry.TwoChart.fderiv_transition_mp,
    ``SingularityLab.Geometry.TwoChart.gA_gamma,
    ``SingularityLab.Geometry.TwoChart.control_curve,
    ``SingularityLab.Geometry.TwoChart.gamma_isMaximal,
    ``SingularityLab.Geometry.TwoChart.maximal_eq_gamma,
    ``SingularityLab.Geometry.TwoChart.control_maximal,
    ``SingularityLab.Geometry.TwoChart.eMinus_coord_maximal,
    ``SingularityLab.Geometry.TwoChart.control_chartBoundary,
    ``SingularityLab.Geometry.ShearStrict.g_velocity,
    ``SingularityLab.Geometry.ShearFlat.Γ_pullback_e0_ne_zero]
  let specAll : List Name := [``SingularityLab.Geometry.SG19Spec.StrictUnitNorm,
    ``SingularityLab.Geometry.SG19Spec.FlatGammaNonzero,
    ``SingularityLab.Geometry.SG19Spec.MetricGerm,
    ``SingularityLab.Geometry.SG19Spec.Transition,
    ``SingularityLab.Geometry.SG19Spec.ChartIndependence,
    ``SingularityLab.Geometry.SG19Spec.Velocity,
    ``SingularityLab.Geometry.SG19Spec.VelocityNorm,
    ``SingularityLab.Geometry.SG19Spec.LocalExistence,
    ``SingularityLab.Geometry.SG19Spec.GlobalUniqueness,
    ``SingularityLab.Geometry.SG19Spec.MaximalExtension,
    ``SingularityLab.Geometry.SG19Spec.OldBridge,
    ``SingularityLab.Geometry.SG19Spec.ControlAtlas,
    ``SingularityLab.Geometry.SG19Spec.ControlMetric,
    ``SingularityLab.Geometry.SG19Spec.ControlCurve,
    ``SingularityLab.Geometry.SG19Spec.ControlMaximal,
    ``SingularityLab.Geometry.SG19Spec.ControlChartBoundary]
  -- (1) core: no smooth metric / smooth space-time / chart-change / model / control / bridge /
  -- flow / HP constant; frozen smooth chart modules only through the reuse list
  let mut reusedCore : NameSet := {}
  let mut frozenCore : NameSet := {}
  for r in coreAll do
    let (ds, _, _) := sgDepsMod env r
    for bad in [``LorentzMetric, ``LorentzSpacetime] do
      if ds.contains bad then
        throwError m!"SG-DEP FAIL: core constant {r} reaches the smooth object {bad}"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if reuseMods.contains m then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: core constant {r} reaches non-reuse frozen {n} from {m}"
            reusedCore := reusedCore.insert n
          else
            unless coreAllowedMods.contains m do
              throwError m!"SG-DEP FAIL: core constant {r} reaches {n} from {m}"
            if m == `SingularityLab.Geometry.Lorentz || m == `SingularityLab.Geometry.LeviCivita then frozenCore := frozenCore.insert n
        | none => throwError m!"SG-DEP FAIL: core constant {r} reaches audit-local {n}"
  -- (2) controls: core + SG-17/SG-18 layers + their declared targets (StrictC2; Minkowski for the
  -- SG-18 flat completion) + the reuse list; never the smooth space-time, chart-change theorem
  -- layer, flow, HP or analysis modules, and never the bridge
  let ctlBannedMods : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.FlowSmooth,
    `SingularityLab.Geometry.ExpMap,
    `SingularityLab.Geometry.Jacobi,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP,
    `SingularityLab.Analysis]
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzSpacetime then
      throwError m!"SG-DEP FAIL: control constant {r} reaches the smooth LorentzSpacetime"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBannedMods.contains m then
            throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
          if reuseMods.contains m then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: control constant {r} reaches non-reuse frozen {n} from {m}"
          let ok := coreAllowedMods.contains m || reuseMods.contains m
            || m == `SingularityLab.Geometry.C2TwoChartDefs || m == `SingularityLab.Geometry.C2TwoChart
            || m == `SingularityLab.Geometry.SG18ControlCompletion || m == `SingularityLab.Geometry.C3ShearDefs
            || m == `SingularityLab.Geometry.C3ShearFlat || m == `SingularityLab.Geometry.C3ShearStrict
            || m == `SingularityLab.Geometry.C2ExampleDefs || m == `SingularityLab.Geometry.C2Example || m == `SingularityLab.Geometry.C2Bridge
            || m == `SingularityLab.Geometry.Minkowski || m == `SingularityLab.Geometry.Curvature || m == `SingularityLab.Geometry.Curve
          unless ok do throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: control constant {r} reaches audit-local {n}"
  -- (3) no SG-19 production theorem is stored in an input definition or in a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.Γ_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.metric_germ,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.mono,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_local,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart_pullback_g,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riem_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricci_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.curveDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.hasDerivAt_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_Ioo_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart_Ioo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_iff_deriv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_chart_pair,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.congr_mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.g_trD,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_metric,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isMaximal_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_gA,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_bridge,
    ``SingularityLab.Geometry.ShearStrict.g_velocity,
    ``SingularityLab.Geometry.ShearFlat.Γ_pullback_e0_ne_zero,
    ``SingularityLab.Geometry.TwoChart.control_atlas,
    ``SingularityLab.Geometry.TwoChart.control_metric,
    ``SingularityLab.Geometry.TwoChart.control_curve,
    ``SingularityLab.Geometry.TwoChart.control_maximal,
    ``SingularityLab.Geometry.TwoChart.control_chartBoundary,
    ``SingularityLab.Geometry.TwoChart.gamma_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.gA_gamma,
    ``SingularityLab.Geometry.TwoChart.eMinus_geodesic,
    ``SingularityLab.Geometry.TwoChart.ePlus_geodesic,
    ``SingularityLab.Geometry.TwoChart.eMinus_coord_maximal,
    ``SingularityLab.Geometry.TwoChart.maximal_eq_gamma,
    ``SingularityLab.Geometry.TwoChart.vel_gamma,
    ``SingularityLab.Geometry.TwoChart.metric_eMinus_g,
    ``SingularityLab.Geometry.TwoChart.metric_ePlus_g]
  for r in [``SingularityLab.Geometry.LorentzSpacetimeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.met,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2,
    ``SingularityLab.Geometry.TwoChart.Carrier,
    ``SingularityLab.Geometry.TwoChart.H,
    ``SingularityLab.Geometry.TwoChart.P,
    ``SingularityLab.Geometry.TwoChart.Pinv,
    ``SingularityLab.Geometry.TwoChart.eMinus,
    ``SingularityLab.Geometry.TwoChart.ePlus,
    ``SingularityLab.Geometry.TwoChart.phys,
    ``SingularityLab.Geometry.TwoChart.Kmap,
    ``SingularityLab.Geometry.TwoChart.DP,
    ``SingularityLab.Geometry.TwoChart.DPinv,
    ``SingularityLab.Geometry.TwoChart.physChart,
    ``SingularityLab.Geometry.TwoChart.timeF,
    ``SingularityLab.Geometry.TwoChart.S,
    ``SingularityLab.Geometry.TwoChart.gamma,
    ``SingularityLab.Geometry.TwoChart.cPlus] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs: exactly the seven geometric fields (no Γ/curvature law, solution,
  -- uniqueness, maximal domain, flow or completeness field)
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  let some mi := env.find? ``LorentzSpacetimeC2.metric | throwError "SG-DEP FAIL: no metric field"
  let ms := toString (← liftTermElabM <| ppExpr mi.type)
  unless ms.endsWith "LorentzMetricC2 E" do
    throwError m!"SG-DEP FAIL: metric field type {ms}"
  -- (5) positive controls: the core really uses SG-17/SG-18, the controls the general SG-19 core
  let pos : List (Name × Name) := [
    (``LorentzSpacetimeC2.exists_spacetimeGeodesic, ``LorentzMetricC2.exists_geodesic),
    (``LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn, ``LorentzMetricC2.IsGeodesic.eqOn),
    (``LorentzSpacetimeC2.geodesic_transition, ``LorentzMetricC2.ChartMapC3.isGeodesic_comp),
    (``LorentzSpacetimeC2.Γ_transition, ``LorentzMetricC2.ChartMapC3.Γ_pullback_apply),
    (``LorentzSpacetimeC2.riem_transition, ``LorentzMetricC2.ChartMapC3.riem_pullback),
    (``LorentzSpacetimeC2.ricci_transition, ``LorentzMetricC2.ChartMapC3.ricci_pullback),
    (``LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const, ``LorentzMetricC2.IsGeodesic.g_velocity_const),
    (``LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn),
    (``TwoChart.control_maximal, ``LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic),
    (``TwoChart.control_maximal, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn),
    (``TwoChart.gA_gamma, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const),
    (``TwoChart.gA_gamma, ``LorentzSpacetimeC2.gA_vel_chart),
    (``TwoChart.eMinus_geodesic, ``LorentzMetricC2.ChartMapC3.isGeodesic_iff),
    (``TwoChart.ePlus_geodesic, ``LorentzMetricC2.ChartMapC3.isGeodesic_iff),
    (``TwoChart.eMinus_coord_maximal, ``LorentzMetricC2.IsGeodesic.eqOn),
    (``TwoChart.S, ``LorentzMetricC2.ChartMapC3.pullback),
    (``ShearStrict.g_velocity, ``ShearStrict.pullback_g_apply),
    (``ShearFlat.Γ_pullback_e0_ne_zero, ``ShearFlat.Γ_pullback_e0)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: {r} does not call the general theorem {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"[dep-reuse] frozen metric-independent chart tools reached by the core: {reusedCore.toList}"
  logInfo m!"[dep-frozen] Lorentz/LeviCivita constants reached by the core: {frozenCore.toList}"
  logInfo m!"[dep-fields] LorentzSpacetimeC2 fields {fs}; metric : {ms}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module traversal {ownW} / prefix {ownP}"
  logInfo m!"SG-DEP PASS: SG-19 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / chart-change / model / control / bridge / flow / HP / analysis constant (frozen metric-independent chart tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants stay inside core + SG-17/18 layers + their targets + reuse list; 22 input definitions and {specAll.length} C1 targets store no SG-19 production theorem; LorentzSpacetimeC2 fields exactly metric/domain/compat/timeField/timeField_timelike/timeField_cont/timeField_compat; {pos.length} positive calls of the general theorems"


open SingularityLab.Geometry in
elab "#sg19_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Module.finrank, ``Fin, ``Fact,
    ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis, `SingularityLab.Geometry.ChartChange]
  let core : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart_pullback_g,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riem_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricci_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.hasDerivAt_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_iff_deriv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic]
  let bridge : List Name := [``SingularityLab.Geometry.LorentzSpacetime.toC2_bridge,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isMaximal_iff]
  let ex : List Name := [``SingularityLab.Geometry.TwoChart.control_curve,
    ``SingularityLab.Geometry.TwoChart.control_maximal,
    ``SingularityLab.Geometry.TwoChart.control_chartBoundary]
  let mut nBind := 0
  let mut nTest := 0
  for r in core do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    let (ls, nb, nt) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      let mut nt := 0
      unless (← inferType xs[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {r} does not quantify over the model space first"
      for x in xs do
        let t ← inferType x
        let cs := t.getUsedConstants
        for c in cs do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} mentions {c}"
          if bannedBinder.contains c then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} mentions {c}"
        let hd := t.getAppFn.constName?.getD .anonymous
        let mut cls := "data"
        if t.isSort then cls := "type"
        else if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then cls := "instance"
        else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
        else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
          cls := "given space-time geodesic (data, not existence)"
        else if hd == ``LorentzMetricC2.IsGeodesic then cls := "given chart geodesic (data)"
        else if hd == ``CurveDiffAt then
          cls := "regularity of a test curve (continuity + order-1 chart derivative)"
          nt := nt + 1
        else if hd == ``Membership.mem then cls := "membership"
        else if hd == ``Eq then cls := "equality of data at one point"
        if regFamily.contains hd then
          throwError m!"SG-REG-INPUT FAIL: {r} binder {x} is a regularity premise"
        out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
      for c in body.getUsedConstants do
        if smoothPre.any (·.isPrefixOf c) then
          throwError m!"SG-REG-INPUT FAIL: {r} conclusion mentions {c}"
      return (out, xs.size, nt)
    nBind := nBind + nb
    nTest := nTest + nt
    logInfo m!"[reg-input] core {r}\n{"\n".intercalate ls.toList}"
  for r in bridge do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    unless ci.type.getUsedConstants.contains ``LorentzSpacetime do
      throwError m!"SG-REG-INPUT FAIL: bridge {r} does not take a smooth LorentzSpacetime"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    logInfo m!"[reg-input] control {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  logInfo m!"SG-REG-INPUT PASS: {core.length} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, the control, Fact or a fixed dimension; no binder is an existence/uniqueness/EqOn/maximality/Lipschitz premise or a regularity premise on a constructed object; {nTest} CurveDiffAt binders concern test curves only (order 1); {bridge.length} bridge theorems are smooth-lowering consistency statements"

#sg_audit

#sg19_dep_check

#sg19_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzSpacetimeC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.met
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2
#print axioms SingularityLab.Geometry.TwoChart.E4
#print axioms SingularityLab.Geometry.TwoChart.Carrier
#print axioms SingularityLab.Geometry.TwoChart.H
#print axioms SingularityLab.Geometry.TwoChart.H_apply
#print axioms SingularityLab.Geometry.TwoChart.H_symm_apply
#print axioms SingularityLab.Geometry.TwoChart.P
#print axioms SingularityLab.Geometry.TwoChart.Pinv
#print axioms SingularityLab.Geometry.TwoChart.P_zero
#print axioms SingularityLab.Geometry.TwoChart.Pinv_zero
#print axioms SingularityLab.Geometry.TwoChart.P_Pinv
#print axioms SingularityLab.Geometry.TwoChart.Pinv_P
#print axioms SingularityLab.Geometry.TwoChart.contDiff_P
#print axioms SingularityLab.Geometry.TwoChart.contDiff_Pinv
#print axioms SingularityLab.Geometry.TwoChart.eMinus
#print axioms SingularityLab.Geometry.TwoChart.ePlus
#print axioms SingularityLab.Geometry.TwoChart.eMinus_apply
#print axioms SingularityLab.Geometry.TwoChart.eMinus_symm_apply
#print axioms SingularityLab.Geometry.TwoChart.ePlus_apply
#print axioms SingularityLab.Geometry.TwoChart.ePlus_symm_apply
#print axioms SingularityLab.Geometry.TwoChart.eMinus_source
#print axioms SingularityLab.Geometry.TwoChart.eMinus_target
#print axioms SingularityLab.Geometry.TwoChart.ePlus_source
#print axioms SingularityLab.Geometry.TwoChart.ePlus_target
#print axioms SingularityLab.Geometry.TwoChart.atlas_eq
#print axioms SingularityLab.Geometry.TwoChart.chartAt_eq
#print axioms SingularityLab.Geometry.TwoChart.eMinus_mem
#print axioms SingularityLab.Geometry.TwoChart.ePlus_mem
#print axioms SingularityLab.Geometry.TwoChart.mem_atlas_iff
#print axioms SingularityLab.Geometry.TwoChart.coe_trans_mm
#print axioms SingularityLab.Geometry.TwoChart.coe_trans_mp
#print axioms SingularityLab.Geometry.TwoChart.coe_trans_pm
#print axioms SingularityLab.Geometry.TwoChart.coe_trans_pp
#print axioms SingularityLab.Geometry.TwoChart.phys
#print axioms SingularityLab.Geometry.TwoChart.phys_eMinus
#print axioms SingularityLab.Geometry.TwoChart.phys_ePlus
#print axioms SingularityLab.Geometry.TwoChart.contDiff_phys
#print axioms SingularityLab.Geometry.TwoChart.Kmap
#print axioms SingularityLab.Geometry.TwoChart.Kmap_apply
#print axioms SingularityLab.Geometry.TwoChart.DP
#print axioms SingularityLab.Geometry.TwoChart.DPinv
#print axioms SingularityLab.Geometry.TwoChart.DP_apply
#print axioms SingularityLab.Geometry.TwoChart.DPinv_apply
#print axioms SingularityLab.Geometry.TwoChart.hasFDerivAt_sq0
#print axioms SingularityLab.Geometry.TwoChart.hasFDerivAt_P
#print axioms SingularityLab.Geometry.TwoChart.hasFDerivAt_Pinv
#print axioms SingularityLab.Geometry.TwoChart.fderiv_phys_eMinus
#print axioms SingularityLab.Geometry.TwoChart.fderiv_phys_ePlus
#print axioms SingularityLab.Geometry.TwoChart.DPinv_DP
#print axioms SingularityLab.Geometry.TwoChart.DP_DPinv
#print axioms SingularityLab.Geometry.TwoChart.isInvertible_DPinv
#print axioms SingularityLab.Geometry.TwoChart.isInvertible_fderiv_phys
#print axioms SingularityLab.Geometry.TwoChart.physChart
#print axioms SingularityLab.Geometry.TwoChart.physChart_φ
#print axioms SingularityLab.Geometry.TwoChart.timeF
#print axioms SingularityLab.Geometry.TwoChart.fderiv_phys_timeF
#print axioms SingularityLab.Geometry.TwoChart.timeF_eq
#print axioms SingularityLab.Geometry.TwoChart.timeF_eMinus
#print axioms SingularityLab.Geometry.TwoChart.timeF_ePlus
#print axioms SingularityLab.Geometry.TwoChart.g_e0_e0
#print axioms SingularityLab.Geometry.TwoChart.phys_transition
#print axioms SingularityLab.Geometry.TwoChart.fderiv_phys_transition
#print axioms SingularityLab.Geometry.TwoChart.S
#print axioms SingularityLab.Geometry.TwoChart.gamma
#print axioms SingularityLab.Geometry.SG19Spec.StrictUnitNorm
#print axioms SingularityLab.Geometry.SG19Spec.FlatGammaNonzero
#print axioms SingularityLab.Geometry.SG19Spec.MetricGerm
#print axioms SingularityLab.Geometry.SG19Spec.Transition
#print axioms SingularityLab.Geometry.SG19Spec.ChartIndependence
#print axioms SingularityLab.Geometry.SG19Spec.Velocity
#print axioms SingularityLab.Geometry.SG19Spec.VelocityNorm
#print axioms SingularityLab.Geometry.SG19Spec.LocalExistence
#print axioms SingularityLab.Geometry.SG19Spec.GlobalUniqueness
#print axioms SingularityLab.Geometry.SG19Spec.MaximalExtension
#print axioms SingularityLab.Geometry.SG19Spec.OldBridge
#print axioms SingularityLab.Geometry.SG19Spec.ControlAtlas
#print axioms SingularityLab.Geometry.SG19Spec.ControlMetric
#print axioms SingularityLab.Geometry.SG19Spec.ControlCurve
#print axioms SingularityLab.Geometry.SG19Spec.ControlMaximal
#print axioms SingularityLab.Geometry.SG19Spec.ControlChartBoundary
#print axioms SingularityLab.Geometry.ShearStrict.g_velocity
#print axioms SingularityLab.Geometry.ShearFlat.Γ_pullback_e0_ne_zero
#print axioms SingularityLab.Geometry.LorentzMetricC2.Γ_eq_of_eqOn
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_eq_of_eqOn
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_eq_of_eqOn
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_eqOn
#print axioms SingularityLab.Geometry.LorentzMetricC2.metric_germ
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.mono
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.of_local
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart_pullback_g
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_transition
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riem_transition
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ricci_transition
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.continuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.curveDiffAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.hasDerivAt_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_Ioo_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart_Ioo
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_iff_deriv
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_chart_pair
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.congr_mono
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.g_trD
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_metric
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_isMaximal_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_gA
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_bridge
#print axioms SingularityLab.Geometry.TwoChart.transition_mp_coe
#print axioms SingularityLab.Geometry.TwoChart.transition_pm_coe
#print axioms SingularityLab.Geometry.TwoChart.transition_mp_source
#print axioms SingularityLab.Geometry.TwoChart.control_atlas
#print axioms SingularityLab.Geometry.TwoChart.metric_g
#print axioms SingularityLab.Geometry.TwoChart.metric_eMinus_g
#print axioms SingularityLab.Geometry.TwoChart.metric_ePlus_g
#print axioms SingularityLab.Geometry.TwoChart.timeField_eq
#print axioms SingularityLab.Geometry.TwoChart.control_metric
#print axioms SingularityLab.Geometry.TwoChart.H_gamma
#print axioms SingularityLab.Geometry.TwoChart.H_gamma_zero
#print axioms SingularityLab.Geometry.TwoChart.eMinus_gamma
#print axioms SingularityLab.Geometry.TwoChart.cPlus
#print axioms SingularityLab.Geometry.TwoChart.ePlus_gamma
#print axioms SingularityLab.Geometry.TwoChart.cPlus_zero
#print axioms SingularityLab.Geometry.TwoChart.Pinv_cPlus
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_cPlus
#print axioms SingularityLab.Geometry.TwoChart.contDiff_cPlus
#print axioms SingularityLab.Geometry.TwoChart.contDiff_gam
#print axioms SingularityLab.Geometry.TwoChart.gam_isGeodesic
#print axioms SingularityLab.Geometry.TwoChart.eMinus_geodesic
#print axioms SingularityLab.Geometry.TwoChart.ePlus_geodesic
#print axioms SingularityLab.Geometry.TwoChart.gamma_mem_eMinus
#print axioms SingularityLab.Geometry.TwoChart.gamma_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.gamma_not_mem_eMinus
#print axioms SingularityLab.Geometry.TwoChart.gamma_not_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.gamma_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.TwoChart.vel_gamma
#print axioms SingularityLab.Geometry.TwoChart.fderiv_transition_mp
#print axioms SingularityLab.Geometry.TwoChart.gA_gamma
#print axioms SingularityLab.Geometry.TwoChart.control_curve
#print axioms SingularityLab.Geometry.TwoChart.gamma_isMaximal
#print axioms SingularityLab.Geometry.TwoChart.maximal_eq_gamma
#print axioms SingularityLab.Geometry.TwoChart.control_maximal
#print axioms SingularityLab.Geometry.TwoChart.eMinus_coord_maximal
#print axioms SingularityLab.Geometry.TwoChart.control_chartBoundary

#print SingularityLab.Geometry.LorentzSpacetimeC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetimeC2.met
#print SingularityLab.Geometry.LorentzSpacetimeC2.gA
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.toC2
#print SingularityLab.Geometry.SG19Spec.StrictUnitNorm
#print SingularityLab.Geometry.SG19Spec.FlatGammaNonzero
#print SingularityLab.Geometry.SG19Spec.MetricGerm
#print SingularityLab.Geometry.SG19Spec.Transition
#print SingularityLab.Geometry.SG19Spec.ChartIndependence
#print SingularityLab.Geometry.SG19Spec.Velocity
#print SingularityLab.Geometry.SG19Spec.VelocityNorm
#print SingularityLab.Geometry.SG19Spec.LocalExistence
#print SingularityLab.Geometry.SG19Spec.GlobalUniqueness
#print SingularityLab.Geometry.SG19Spec.MaximalExtension
#print SingularityLab.Geometry.SG19Spec.OldBridge
#print SingularityLab.Geometry.SG19Spec.ControlAtlas
#print SingularityLab.Geometry.SG19Spec.ControlMetric
#print SingularityLab.Geometry.SG19Spec.ControlCurve
#print SingularityLab.Geometry.SG19Spec.ControlMaximal
#print SingularityLab.Geometry.SG19Spec.ControlChartBoundary

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.metric_germ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.transitionChart_pullback_g
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_transition
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.riem_transition
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.ricci_transition
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.continuousAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.hasDerivAt_chart
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_iff_deriv
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.toC2_bridge
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.toC2_isMaximal_iff
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.g_velocity
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.Γ_pullback_e0_ne_zero
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_atlas
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_metric
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_curve
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_maximal
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_chartBoundary
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.gamma_isSpacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.gA_gamma
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.eMinus_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.ePlus_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.eMinus_coord_maximal
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.maximal_eq_gamma

#sg_audit_local
