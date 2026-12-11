import SingularityLab

/-!
# SG-21 audit (whole library: SG-01 … SG-21 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg21_dep_check` — dependency layering for the sixteen SG-21 modules:
   * the **analysis layer** (`C1FlowGronwall`, `C1FlowLocal`, `C1FlowVar`, `C1Flow`) reaches no
     geometry (only the continuous-coefficient linear ODE and itself);
   * the **core** (analysis + `C2FlowDefs` + `C2PhaseFlow`, `C2PhaseSpacetime`, `C2PhaseVariation`,
     `C2JacobiRealize`, `C2PhaseMain`) reaches neither the smooth `LorentzMetric` nor the smooth
     `LorentzSpacetime`; its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 `C²`
     layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the SG-21 inputs,
     core and analysis layer, the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/
     `AlongODE`/`Frame` modules — only the listed metric-independent tools (never `FlowSmooth`,
     `Nemytskii`, `GeodesicFlow`, the old smooth or `C³` Jacobi variation, `ExpMap`);
   * the **controls** (`C2TwoChartFlow*`) never reach the smooth layer, chart-change, the old smooth
     Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or any bridge module;
   * no SG-21 production theorem is stored in an input definition or in a C1 target Prop;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the general theorems call the C¹ flow, Grönwall first-variation, SG-20
     Jacobi system / chart dictionary and the SG-19/SG-20 uniqueness theorems; the controls call the
     general SG-21 theorems.
3. `#sg21_regularity_inputs` — premise input audit of the general headline theorems (no
   `IsC1PhaseFlow`/`initDeriv`/variation premise, no regularity premise on a constructed object).
4. `#print axioms` of every SG-21 declaration whose name has no apostrophe (the frozen structure
   checker cannot parse apostrophe names; such names, if any, are listed in comments and keep their
   per-constant `#sg_audit` axiom entry), `#print` of the input definitions and C1 targets,
   `pp.all` of the headline types.  The expected targets were fixed at C1 = ad7a91d
   (`SG21Spec.lean`, before any main proof) and are closed by `audit/SG21Expected.lean`.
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
elab "#sg21_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Analysis.C1FlowGronwall,
    `SingularityLab.Analysis.C1FlowLocal,
    `SingularityLab.Analysis.C1FlowVar,
    `SingularityLab.Analysis.C1Flow,
    `SingularityLab.Geometry.C2FlowDefs,
    `SingularityLab.Geometry.C2PhaseFlow,
    `SingularityLab.Geometry.C2PhaseSpacetime,
    `SingularityLab.Geometry.C2PhaseVariation,
    `SingularityLab.Geometry.C2JacobiRealize,
    `SingularityLab.Geometry.C2PhaseMain,
    `SingularityLab.Geometry.C2TwoChartFlowDefs,
    `SingularityLab.Geometry.C2TwoChartFlowCtl,
    `SingularityLab.Geometry.C2TwoChartFlowPos,
    `SingularityLab.Geometry.C2TwoChartFlowVel,
    `SingularityLab.Geometry.C2TwoChartFlowNeg,
    `SingularityLab.Geometry.SG21Spec]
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
  -- (1a) the analysis layer (C1Flow*) reaches no geometry at all: project dependencies only
  -- inside the continuous-coefficient linear ODE and its own four modules
  let anaAllowedMods : List Name := [`SingularityLab.Analysis.LinearODE,
    `SingularityLab.Analysis.C1FlowGronwall,
    `SingularityLab.Analysis.C1FlowLocal,
    `SingularityLab.Analysis.C1FlowVar,
    `SingularityLab.Analysis.C1Flow]
  let anaAll : List Name := [``SingularityLab.Analysis.gronwallBound_le_simple,
    ``SingularityLab.Analysis.norm_le_fwd,
    ``SingularityLab.Analysis.norm_le_sym,
    ``SingularityLab.Analysis.exists_flow_mem_closedBall,
    ``SingularityLab.Analysis.exists_local_setup,
    ``SingularityLab.Analysis.LocalFlowData,
    ``SingularityLab.Analysis.exists_localFlowData,
    ``SingularityLab.Analysis.LocalFlowData.mem_W,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_f,
    ``SingularityLab.Analysis.LocalFlowData.norm_Y_le,
    ``SingularityLab.Analysis.LocalFlowData.unif_Df,
    ``SingularityLab.Analysis.LocalFlowData.remainder_le,
    ``SingularityLab.Analysis.LocalFlowData.deriv_estimate,
    ``SingularityLab.Analysis.LocalFlowData.Y_estimate,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_alpha,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_Y,
    ``SingularityLab.Analysis.LocalFlowData.hasDerivAt_alpha,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint,
    ``SingularityLab.Analysis.LocalFlowData.contDiffOn_flow,
    ``SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution,
    ``SingularityLab.Analysis.LocalFlowData.eqOn_of_solution,
    ``SingularityLab.Analysis.exists_c1_flow]
  for r in anaAll do
    let (ds, _, _) := sgDepsMod env r
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          unless anaAllowedMods.contains m do
            throwError m!"SG-DEP FAIL: analysis constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: analysis constant {r} reaches audit-local {n}"
  -- (1b) the geometric core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions and core, the analysis layer, the matrix-ODE vocabulary, and -- from the
  -- frozen smooth modules `Spacetime`/`Along`/`AlongODE`/`Frame` -- ONLY the listed
  -- metric-independent tools (never the smooth flow, Nemytskii, old smooth/C³ Jacobi variations)
  let coreAllowedMods : List Name := [`SingularityLab.Geometry.Lorentz,
    `SingularityLab.Geometry.LeviCivita,
    `SingularityLab.Geometry.C2Defs,
    `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature,
    `SingularityLab.Geometry.C2Geodesic,
    `SingularityLab.Geometry.C2ChartDefs,
    `SingularityLab.Geometry.C2Chart,
    `SingularityLab.Geometry.C2SpacetimeDefs,
    `SingularityLab.Geometry.C2Spacetime,
    `SingularityLab.Geometry.C2AlongDefs,
    `SingularityLab.Geometry.C2AlongLocal,
    `SingularityLab.Geometry.LorentzFrameAlg,
    `SingularityLab.Geometry.C2Along,
    `SingularityLab.Geometry.C2AlongFrame,
    `SingularityLab.Geometry.C2AlongMain,
    `SingularityLab.Geometry.C2FlowDefs,
    `SingularityLab.Geometry.C2PhaseFlow,
    `SingularityLab.Geometry.C2PhaseSpacetime,
    `SingularityLab.Geometry.C2PhaseVariation,
    `SingularityLab.Geometry.C2JacobiRealize,
    `SingularityLab.Geometry.C2PhaseMain,
    `SingularityLab.Analysis.LinearODE,
    `SingularityLab.Analysis.C1FlowGronwall,
    `SingularityLab.Analysis.C1FlowLocal,
    `SingularityLab.Analysis.C1FlowVar,
    `SingularityLab.Analysis.C1Flow,
    `SingularityLab.MatrixODE.Calculus,
    `SingularityLab.MatrixODE.Riccati]
  let reuseMods : List Name := [`SingularityLab.Geometry.Spacetime,
    `SingularityLab.Geometry.Along,
    `SingularityLab.Geometry.AlongODE,
    `SingularityLab.Geometry.Frame]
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
    ``SingularityLab.Geometry.pref,
    ``SingularityLab.Geometry.rep_pref,
    ``SingularityLab.Geometry.pref_rep,
    ``SingularityLab.Geometry.rep_chartAt,
    ``SingularityLab.Geometry.rep_add,
    ``SingularityLab.Geometry.rep_smul,
    ``SingularityLab.Geometry.rep_eventuallyEq,
    ``SingularityLab.Geometry.differentiableAt_rep,
    ``SingularityLab.Geometry.differentiableAt_fderiv_transition,
    ``SingularityLab.Geometry.continuousAt_rep,
    ``SingularityLab.Geometry.vel,
    ``SingularityLab.Geometry.CurveDiffAt,
    ``SingularityLab.Geometry.eventually_mem_source,
    ``SingularityLab.Geometry.chart_curve_eventuallyEq,
    ``SingularityLab.Geometry.hasDerivAt_chart,
    ``SingularityLab.Geometry.differentiableAt_chart,
    ``SingularityLab.Geometry.curveDiffAt_of_chart,
    ``SingularityLab.Geometry.deriv_chart,
    ``SingularityLab.Geometry.vel_congr,
    ``SingularityLab.Geometry.rep_congr,
    ``SingularityLab.Geometry.subset_of_open_closed,
    ``SingularityLab.Geometry.isPreconnected_inter_real,
    ``SingularityLab.Geometry.glue_exists,
    ``SingularityLab.Geometry.linear_eventuallyEq,
    ``SingularityLab.Geometry.dual_linearIndependent,
    ``SingularityLab.Geometry.dualBasis,
    ``SingularityLab.Geometry.dualBasis_apply,
    ``SingularityLab.Geometry.dual_repr,
    ``SingularityLab.Geometry.dual_expand,
    ``SingularityLab.Geometry.dual_trace]
  let coreAll : List Name := [``SingularityLab.Analysis.gronwallBound_le_simple,
    ``SingularityLab.Analysis.norm_le_fwd,
    ``SingularityLab.Analysis.norm_le_sym,
    ``SingularityLab.Analysis.exists_flow_mem_closedBall,
    ``SingularityLab.Analysis.exists_local_setup,
    ``SingularityLab.Analysis.LocalFlowData,
    ``SingularityLab.Analysis.exists_localFlowData,
    ``SingularityLab.Analysis.LocalFlowData.mem_W,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_f,
    ``SingularityLab.Analysis.LocalFlowData.norm_Y_le,
    ``SingularityLab.Analysis.LocalFlowData.unif_Df,
    ``SingularityLab.Analysis.LocalFlowData.remainder_le,
    ``SingularityLab.Analysis.LocalFlowData.deriv_estimate,
    ``SingularityLab.Analysis.LocalFlowData.Y_estimate,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_alpha,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_Y,
    ``SingularityLab.Analysis.LocalFlowData.hasDerivAt_alpha,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint,
    ``SingularityLab.Analysis.LocalFlowData.contDiffOn_flow,
    ``SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution,
    ``SingularityLab.Analysis.LocalFlowData.eqOn_of_solution,
    ``SingularityLab.Analysis.exists_c1_flow,
    ``SingularityLab.Geometry.LorentzMetricC2.phaseDom,
    ``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow,
    ``SingularityLab.Geometry.initDeriv,
    ``SingularityLab.Geometry.varPos,
    ``SingularityLab.Geometry.varVel,
    ``SingularityLab.Geometry.phaseCurve,
    ``SingularityLab.Geometry.phaseRead,
    ``SingularityLab.Geometry.varField,
    ``SingularityLab.Geometry.hasDerivAt_prod_fst,
    ``SingularityLab.Geometry.hasDerivAt_prod_snd,
    ``SingularityLab.Geometry.LorentzMetricC2.isOpen_phaseDom,
    ``SingularityLab.Geometry.LorentzMetricC2.sprayDeriv,
    ``SingularityLab.Geometry.LorentzMetricC2.isGeodesic_of_spray,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow,
    ``SingularityLab.Geometry.LorentzMetricC2.jacobi_algebra,
    ``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_eq_trD_rep,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.mem_target_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseCurve_mem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_chart_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_phaseCurve_init,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization,
    ``SingularityLab.Geometry.spray_derivative,
    ``SingularityLab.Geometry.local_phase_flow,
    ``SingularityLab.Geometry.chart_variation,
    ``SingularityLab.Geometry.phase_chart,
    ``SingularityLab.Geometry.variation_jacobi,
    ``SingularityLab.Geometry.jacobi_realization]
  let ctlAll : List Name := [``SingularityLab.Geometry.TwoChart.famT,
    ``SingularityLab.Geometry.TwoChart.famN,
    ``SingularityLab.Geometry.TwoChart.zT,
    ``SingularityLab.Geometry.TwoChart.zN,
    ``SingularityLab.Geometry.TwoChart.zV,
    ``SingularityLab.Geometry.TwoChart.Bint,
    ``SingularityLab.Geometry.TwoChart.famL,
    ``SingularityLab.Geometry.TwoChart.H_H_symm,
    ``SingularityLab.Geometry.TwoChart.vel_H_symm,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_line,
    ``SingularityLab.Geometry.TwoChart.line_zero,
    ``SingularityLab.Geometry.TwoChart.line_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.contDiff_line,
    ``SingularityLab.Geometry.TwoChart.physLine_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.vel_physLine,
    ``SingularityLab.Geometry.TwoChart.Γ_eMinus,
    ``SingularityLab.Geometry.TwoChart.geodesicField_eMinus,
    ``SingularityLab.Geometry.TwoChart.continuous_aInvSq,
    ``SingularityLab.Geometry.TwoChart.Bint_zero,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Bint,
    ``SingularityLab.Geometry.TwoChart.continuous_Bint,
    ``SingularityLab.Geometry.TwoChart.intervalIntegrable_aInvSq,
    ``SingularityLab.Geometry.TwoChart.Bint_pos,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_aInvSq,
    ``SingularityLab.Geometry.TwoChart.gB,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_gB,
    ``SingularityLab.Geometry.TwoChart.gB_identity,
    ``SingularityLab.Geometry.TwoChart.covD_gam_B,
    ``SingularityLab.Geometry.TwoChart.covD_gam_gB,
    ``SingularityLab.Geometry.TwoChart.covDA_bField,
    ``SingularityLab.Geometry.TwoChart.covDA_gField,
    ``SingularityLab.Geometry.TwoChart.riemA_bField,
    ``SingularityLab.Geometry.TwoChart.bField_isJacobi,
    ``SingularityLab.Geometry.TwoChart.ev00,
    ``SingularityLab.Geometry.TwoChart.ev01,
    ``SingularityLab.Geometry.TwoChart.ev10,
    ``SingularityLab.Geometry.TwoChart.ev11,
    ``SingularityLab.Geometry.TwoChart.famT_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.famN_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.famT_zero,
    ``SingularityLab.Geometry.TwoChart.famN_zero,
    ``SingularityLab.Geometry.TwoChart.gA_famT,
    ``SingularityLab.Geometry.TwoChart.gA_famN,
    ``SingularityLab.Geometry.TwoChart.varField_famT,
    ``SingularityLab.Geometry.TwoChart.varField_famN,
    ``SingularityLab.Geometry.TwoChart.phaseRead_eMinus_line,
    ``SingularityLab.Geometry.TwoChart.phaseRead_ePlus_line,
    ``SingularityLab.Geometry.TwoChart.phaseRead_transition,
    ``SingularityLab.Geometry.TwoChart.flow_line_eMinus,
    ``SingularityLab.Geometry.TwoChart.zero_mem_eMinus_target,
    ``SingularityLab.Geometry.TwoChart.flow_translation,
    ``SingularityLab.Geometry.TwoChart.vel_eventually,
    ``SingularityLab.Geometry.TwoChart.control_position,
    ``SingularityLab.Geometry.TwoChart.chartAt_gamma_one,
    ``SingularityLab.Geometry.TwoChart.control_correction,
    ``SingularityLab.Geometry.TwoChart.rep_injective_at,
    ``SingularityLab.Geometry.TwoChart.rep_congr_point,
    ``SingularityLab.Geometry.TwoChart.gB_zero,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_zero,
    ``SingularityLab.Geometry.TwoChart.zV_zero,
    ``SingularityLab.Geometry.TwoChart.control_velocity,
    ``SingularityLab.Geometry.TwoChart.abs_pow_four,
    ``SingularityLab.Geometry.TwoChart.spray_time,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_spray_time,
    ``SingularityLab.Geometry.TwoChart.not_differentiableAt_sprayDeriv,
    ``SingularityLab.Geometry.TwoChart.zero_mem_eMinus_U,
    ``SingularityLab.Geometry.TwoChart.negative_spray,
    ``SingularityLab.Geometry.TwoChart.famL_zero,
    ``SingularityLab.Geometry.TwoChart.varField_famL,
    ``SingularityLab.Geometry.TwoChart.eMinus_famL,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_famL_read,
    ``SingularityLab.Geometry.TwoChart.residual,
    ``SingularityLab.Geometry.TwoChart.residual_pos,
    ``SingularityLab.Geometry.TwoChart.famL_not_geodesic,
    ``SingularityLab.Geometry.TwoChart.negative_linear]
  let specAll : List Name := [``SingularityLab.Geometry.SG21Spec.SprayDerivative,
    ``SingularityLab.Geometry.SG21Spec.LocalPhaseFlow,
    ``SingularityLab.Geometry.SG21Spec.ChartVariation,
    ``SingularityLab.Geometry.SG21Spec.PhaseChart,
    ``SingularityLab.Geometry.SG21Spec.VariationJacobi,
    ``SingularityLab.Geometry.SG21Spec.JacobiRealization,
    ``SingularityLab.Geometry.SG21Spec.ControlPosition,
    ``SingularityLab.Geometry.SG21Spec.ControlCorrection,
    ``SingularityLab.Geometry.SG21Spec.ControlVelocity,
    ``SingularityLab.Geometry.SG21Spec.NegativeSpray,
    ``SingularityLab.Geometry.SG21Spec.NegativeLinear]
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
  -- (2) controls: core + SG-17/18/19/20 layers + their targets (StrictC2, TwoChart, SG-20 two-chart
  -- control modules) + reuse list; never the smooth space-time, chart-change, old smooth/C³
  -- Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or bridge
  let ctlBannedMods : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.GeodesicFamily,
    `SingularityLab.Geometry.GeodesicFamilyP,
    `SingularityLab.Geometry.ExpMap,
    `SingularityLab.Geometry.Jacobi,
    `SingularityLab.Geometry.AlongFrame,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.C2AlongBridge,
    `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP,
    `SingularityLab.Analysis.FlowSmooth,
    `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Analysis.ParamIntegral]
  let ctlExtraMods : List Name := [`SingularityLab.Geometry.C2TwoChartDefs,
    `SingularityLab.Geometry.C2TwoChart,
    `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2Example,
    `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartPhys,
    `SingularityLab.Geometry.C2TwoChartPara,
    `SingularityLab.Geometry.C2TwoChartCov,
    `SingularityLab.Geometry.C2TwoChartNull,
    `SingularityLab.Geometry.C2TwoChartPair,
    `SingularityLab.Geometry.C2TwoChartTFrame,
    `SingularityLab.Geometry.C2TwoChartNFrame,
    `SingularityLab.Geometry.C2TwoChartJField,
    `SingularityLab.Geometry.C2TwoChartJacobi,
    `SingularityLab.Geometry.C2TwoChartMatrix,
    `SingularityLab.Geometry.C2TwoChartControl,
    `SingularityLab.Geometry.C2TwoChartFlowDefs,
    `SingularityLab.Geometry.C2TwoChartFlowCtl,
    `SingularityLab.Geometry.C2TwoChartFlowPos,
    `SingularityLab.Geometry.C2TwoChartFlowVel,
    `SingularityLab.Geometry.C2TwoChartFlowNeg]
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzSpacetime || ds.contains ``LorentzMetric then
      throwError m!"SG-DEP FAIL: control constant {r} reaches the smooth layer"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBannedMods.contains m then
            throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
          if reuseMods.contains m then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: control constant {r} reaches non-reuse frozen {n} from {m}"
          let ok := coreAllowedMods.contains m || reuseMods.contains m || ctlExtraMods.contains m
          unless ok do throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: control constant {r} reaches audit-local {n}"
  -- (3) no SG-21 production theorem is stored in an input definition or in a C1 target
  let prodThms : List Name := [``SingularityLab.Analysis.gronwallBound_le_simple,
    ``SingularityLab.Analysis.norm_le_fwd,
    ``SingularityLab.Analysis.norm_le_sym,
    ``SingularityLab.Analysis.exists_flow_mem_closedBall,
    ``SingularityLab.Analysis.exists_local_setup,
    ``SingularityLab.Analysis.exists_localFlowData,
    ``SingularityLab.Analysis.LocalFlowData.mem_W,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_f,
    ``SingularityLab.Analysis.LocalFlowData.norm_Y_le,
    ``SingularityLab.Analysis.LocalFlowData.unif_Df,
    ``SingularityLab.Analysis.LocalFlowData.remainder_le,
    ``SingularityLab.Analysis.LocalFlowData.deriv_estimate,
    ``SingularityLab.Analysis.LocalFlowData.Y_estimate,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_alpha,
    ``SingularityLab.Analysis.LocalFlowData.continuousOn_Y,
    ``SingularityLab.Analysis.LocalFlowData.hasDerivAt_alpha,
    ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint,
    ``SingularityLab.Analysis.LocalFlowData.contDiffOn_flow,
    ``SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution,
    ``SingularityLab.Analysis.LocalFlowData.eqOn_of_solution,
    ``SingularityLab.Analysis.exists_c1_flow,
    ``SingularityLab.Geometry.hasDerivAt_prod_fst,
    ``SingularityLab.Geometry.hasDerivAt_prod_snd,
    ``SingularityLab.Geometry.LorentzMetricC2.isOpen_phaseDom,
    ``SingularityLab.Geometry.LorentzMetricC2.sprayDeriv,
    ``SingularityLab.Geometry.LorentzMetricC2.isGeodesic_of_spray,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow,
    ``SingularityLab.Geometry.LorentzMetricC2.jacobi_algebra,
    ``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_congr_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_eq_trD_rep,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_transition,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.mem_target_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseCurve_mem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_chart_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_phaseCurve_init,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization,
    ``SingularityLab.Geometry.spray_derivative,
    ``SingularityLab.Geometry.local_phase_flow,
    ``SingularityLab.Geometry.chart_variation,
    ``SingularityLab.Geometry.phase_chart,
    ``SingularityLab.Geometry.variation_jacobi,
    ``SingularityLab.Geometry.jacobi_realization,
    ``SingularityLab.Geometry.TwoChart.H_H_symm,
    ``SingularityLab.Geometry.TwoChart.vel_H_symm,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_line,
    ``SingularityLab.Geometry.TwoChart.line_zero,
    ``SingularityLab.Geometry.TwoChart.line_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.contDiff_line,
    ``SingularityLab.Geometry.TwoChart.physLine_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.vel_physLine,
    ``SingularityLab.Geometry.TwoChart.Γ_eMinus,
    ``SingularityLab.Geometry.TwoChart.geodesicField_eMinus,
    ``SingularityLab.Geometry.TwoChart.continuous_aInvSq,
    ``SingularityLab.Geometry.TwoChart.Bint_zero,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Bint,
    ``SingularityLab.Geometry.TwoChart.continuous_Bint,
    ``SingularityLab.Geometry.TwoChart.intervalIntegrable_aInvSq,
    ``SingularityLab.Geometry.TwoChart.Bint_pos,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_aInvSq,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_gB,
    ``SingularityLab.Geometry.TwoChart.gB_identity,
    ``SingularityLab.Geometry.TwoChart.covD_gam_B,
    ``SingularityLab.Geometry.TwoChart.covD_gam_gB,
    ``SingularityLab.Geometry.TwoChart.covDA_bField,
    ``SingularityLab.Geometry.TwoChart.covDA_gField,
    ``SingularityLab.Geometry.TwoChart.riemA_bField,
    ``SingularityLab.Geometry.TwoChart.bField_isJacobi,
    ``SingularityLab.Geometry.TwoChart.ev00,
    ``SingularityLab.Geometry.TwoChart.ev01,
    ``SingularityLab.Geometry.TwoChart.ev10,
    ``SingularityLab.Geometry.TwoChart.ev11,
    ``SingularityLab.Geometry.TwoChart.famT_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.famN_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.famT_zero,
    ``SingularityLab.Geometry.TwoChart.famN_zero,
    ``SingularityLab.Geometry.TwoChart.gA_famT,
    ``SingularityLab.Geometry.TwoChart.gA_famN,
    ``SingularityLab.Geometry.TwoChart.varField_famT,
    ``SingularityLab.Geometry.TwoChart.varField_famN,
    ``SingularityLab.Geometry.TwoChart.phaseRead_eMinus_line,
    ``SingularityLab.Geometry.TwoChart.phaseRead_ePlus_line,
    ``SingularityLab.Geometry.TwoChart.phaseRead_transition,
    ``SingularityLab.Geometry.TwoChart.flow_line_eMinus,
    ``SingularityLab.Geometry.TwoChart.zero_mem_eMinus_target,
    ``SingularityLab.Geometry.TwoChart.flow_translation,
    ``SingularityLab.Geometry.TwoChart.vel_eventually,
    ``SingularityLab.Geometry.TwoChart.control_position,
    ``SingularityLab.Geometry.TwoChart.chartAt_gamma_one,
    ``SingularityLab.Geometry.TwoChart.control_correction,
    ``SingularityLab.Geometry.TwoChart.rep_injective_at,
    ``SingularityLab.Geometry.TwoChart.rep_congr_point,
    ``SingularityLab.Geometry.TwoChart.gB_zero,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_zero,
    ``SingularityLab.Geometry.TwoChart.zV_zero,
    ``SingularityLab.Geometry.TwoChart.control_velocity,
    ``SingularityLab.Geometry.TwoChart.abs_pow_four,
    ``SingularityLab.Geometry.TwoChart.spray_time,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_spray_time,
    ``SingularityLab.Geometry.TwoChart.not_differentiableAt_sprayDeriv,
    ``SingularityLab.Geometry.TwoChart.zero_mem_eMinus_U,
    ``SingularityLab.Geometry.TwoChart.negative_spray,
    ``SingularityLab.Geometry.TwoChart.famL_zero,
    ``SingularityLab.Geometry.TwoChart.varField_famL,
    ``SingularityLab.Geometry.TwoChart.eMinus_famL,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_famL_read,
    ``SingularityLab.Geometry.TwoChart.residual,
    ``SingularityLab.Geometry.TwoChart.residual_pos,
    ``SingularityLab.Geometry.TwoChart.famL_not_geodesic,
    ``SingularityLab.Geometry.TwoChart.negative_linear]
  for r in [``SingularityLab.Geometry.LorentzMetricC2.phaseDom,
    ``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow,
    ``SingularityLab.Geometry.initDeriv,
    ``SingularityLab.Geometry.varPos,
    ``SingularityLab.Geometry.varVel,
    ``SingularityLab.Geometry.phaseCurve,
    ``SingularityLab.Geometry.phaseRead,
    ``SingularityLab.Geometry.varField,
    ``SingularityLab.Geometry.TwoChart.famT,
    ``SingularityLab.Geometry.TwoChart.famN,
    ``SingularityLab.Geometry.TwoChart.zT,
    ``SingularityLab.Geometry.TwoChart.zN,
    ``SingularityLab.Geometry.TwoChart.zV,
    ``SingularityLab.Geometry.TwoChart.Bint,
    ``SingularityLab.Geometry.TwoChart.famL] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the general theorems really call the C¹ flow / Grönwall / first
  -- variation layers and the SG-19/SG-20 uniqueness and chart dictionary; the controls call the
  -- general SG-21 theorems
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.local_phase_flow, ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow, ``SingularityLab.Analysis.exists_c1_flow),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow, ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField),
    (``SingularityLab.Analysis.exists_c1_flow, ``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data),
    (``SingularityLab.Analysis.exists_c1_flow, ``SingularityLab.Analysis.LocalFlowData.contDiffOn_flow),
    (``SingularityLab.Analysis.exists_c1_flow, ``SingularityLab.Analysis.LocalFlowData.eqOn_of_solution),
    (``SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data, ``SingularityLab.Analysis.LocalFlowData.deriv_estimate),
    (``SingularityLab.Analysis.LocalFlowData.deriv_estimate, ``SingularityLab.Analysis.norm_le_sym),
    (``SingularityLab.Analysis.LocalFlowData.Y_estimate, ``SingularityLab.Analysis.norm_le_sym),
    (``SingularityLab.Analysis.exists_localFlowData, ``SingularityLab.Analysis.exists_linearODE_Icc),
    (``SingularityLab.Analysis.exists_localFlowData, ``SingularityLab.Analysis.exists_local_setup),
    (``SingularityLab.Analysis.exists_local_setup, ``SingularityLab.Analysis.exists_flow_mem_closedBall),
    (``SingularityLab.Geometry.chart_variation, ``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow),
    (``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow, ``SingularityLab.Geometry.LorentzMetricC2.isJacobiField_of_sys),
    (``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow, ``SingularityLab.Geometry.LorentzMetricC2.jacobi_algebra),
    (``SingularityLab.Geometry.LorentzMetricC2.variation_of_flow, ``SingularityLab.Geometry.LorentzMetricC2.sprayDeriv),
    (``SingularityLab.Geometry.variation_jacobi, ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow, ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow, ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA),
    (``SingularityLab.Geometry.phase_chart, ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt),
    (``SingularityLab.Geometry.jacobi_realization, ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization, ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow),
    (``SingularityLab.Geometry.TwoChart.control_position, ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow),
    (``SingularityLab.Geometry.TwoChart.control_position, ``SingularityLab.Geometry.TwoChart.tJ_isJacobi),
    (``SingularityLab.Geometry.TwoChart.control_correction, ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA),
    (``SingularityLab.Geometry.TwoChart.control_velocity, ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow),
    (``SingularityLab.Geometry.TwoChart.control_velocity, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.TwoChart.control_velocity, ``SingularityLab.Geometry.TwoChart.bField_isJacobi),
    (``SingularityLab.Geometry.TwoChart.negative_spray, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField),
    (``SingularityLab.Geometry.TwoChart.negative_linear, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart_Ioo),
    (``SingularityLab.Geometry.LorentzMetricC2.sprayDeriv, ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_Γ)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: {r} does not call the general theorem {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"[dep-reuse] frozen metric-independent tools reached by the core: {reusedCore.toList}"
  logInfo m!"[dep-frozen] Lorentz/LeviCivita constants reached by the core: {frozenCore.toList}"
  logInfo m!"[dep-fields] LorentzSpacetimeC2 fields {fs}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module traversal {ownW} / prefix {ownP}"
  logInfo m!"SG-DEP PASS: SG-21 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {anaAll.length} analysis constants reach no geometry (only LinearODE and the four C1Flow modules); {coreAll.length} core constants (analysis + input definitions + geometric core) reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants stay inside core + SG-17/18/19/20 layers + their targets + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); 15 input definitions and {specAll.length} C1 targets store no SG-21 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls of the general theorems"


open SingularityLab.Geometry in
elab "#sg21_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap]
  let core : List Name := [``SingularityLab.Geometry.spray_derivative,
    ``SingularityLab.Geometry.local_phase_flow,
    ``SingularityLab.Geometry.chart_variation,
    ``SingularityLab.Geometry.phase_chart,
    ``SingularityLab.Geometry.variation_jacobi,
    ``SingularityLab.Geometry.jacobi_realization,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization]
  let bridge : List Name := []
  let ex : List Name := [``SingularityLab.Geometry.TwoChart.control_position,
    ``SingularityLab.Geometry.TwoChart.control_correction,
    ``SingularityLab.Geometry.TwoChart.control_velocity,
    ``SingularityLab.Geometry.TwoChart.negative_spray,
    ``SingularityLab.Geometry.TwoChart.negative_linear]
  let mut nBind := 0
  let mut nTest := 0
  let mut nDim := 0
  for r in core do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    let (ls, nb, nt, nd) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      let mut nt := 0
      let mut nd := 0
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
        else if hd == ``LorentzMetricC2 then cls := "actual C² chart metric input"
        else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
          cls := "given space-time geodesic (data, not existence)"
        else if hd == ``LorentzMetricC2.IsGeodesic then cls := "given chart geodesic (data)"
        else if hd == ``LorentzSpacetimeC2.IsTimelikeFrameAlong ||
            hd == ``LorentzSpacetimeC2.IsNullFrameAlong then
          cls := "given parallel frame predicate (contract §4.4: any frame satisfying it)"
        else if hd == ``LorentzSpacetimeC2.IsParallelAlong || hd == ``LorentzSpacetimeC2.IsJacobiAlong then
          cls := "given field predicate (data)"
        else if hd == ``CurveDiffAt then
          cls := "regularity of a test curve (continuity + order-1 chart derivative)"
          nt := nt + 1
        else if hd == ``AlongDiffAt then
          cls := "fixed-chart order-1 regularity of a test field"
          nt := nt + 1
        else if hd == ``Membership.mem then cls := "membership"
        else if hd == ``Eq then
          if cs.contains ``Module.finrank then
            cls := "dimension equation (contract §4.4, kept explicit)"
            nd := nd + 1
          else cls := "equality of data at one point"
        if regFamily.contains hd then
          throwError m!"SG-REG-INPUT FAIL: {r} binder {x} is a regularity premise"
        out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
      for c in body.getUsedConstants do
        if smoothPre.any (·.isPrefixOf c) then
          throwError m!"SG-REG-INPUT FAIL: {r} conclusion mentions {c}"
      return (out, xs.size, nt, nd)
    nBind := nBind + nb
    nTest := nTest + nt
    nDim := nDim + nd
    logInfo m!"[reg-input] core {r}\n{"\n".intercalate ls.toList}"
  for r in bridge do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    unless ci.type.getUsedConstants.contains ``LorentzSpacetime do
      throwError m!"SG-REG-INPUT FAIL: bridge {r} does not take a smooth LorentzSpacetime"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    logInfo m!"[reg-input] control {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  logInfo m!"SG-REG-INPUT PASS: {core.length} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 (or C² chart metric) with {nBind} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, the control, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / varPos / varVel / varField premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; {nTest} CurveDiffAt/AlongDiffAt binders; {nDim} explicit dimension equations; no bridge theorem"

#sg_audit

#sg21_dep_check

#sg21_regularity_inputs

#print axioms SingularityLab.Analysis.gronwallBound_le_simple
#print axioms SingularityLab.Analysis.norm_le_fwd
#print axioms SingularityLab.Analysis.norm_le_sym
#print axioms SingularityLab.Analysis.exists_flow_mem_closedBall
#print axioms SingularityLab.Analysis.exists_local_setup
#print axioms SingularityLab.Analysis.LocalFlowData
#print axioms SingularityLab.Analysis.exists_localFlowData
#print axioms SingularityLab.Analysis.LocalFlowData.mem_W
#print axioms SingularityLab.Analysis.LocalFlowData.hasFDerivAt_f
#print axioms SingularityLab.Analysis.LocalFlowData.norm_Y_le
#print axioms SingularityLab.Analysis.LocalFlowData.unif_Df
#print axioms SingularityLab.Analysis.LocalFlowData.remainder_le
#print axioms SingularityLab.Analysis.LocalFlowData.deriv_estimate
#print axioms SingularityLab.Analysis.LocalFlowData.Y_estimate
#print axioms SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data
#print axioms SingularityLab.Analysis.LocalFlowData.continuousOn_alpha
#print axioms SingularityLab.Analysis.LocalFlowData.continuousOn_Y
#print axioms SingularityLab.Analysis.LocalFlowData.hasDerivAt_alpha
#print axioms SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint
#print axioms SingularityLab.Analysis.LocalFlowData.contDiffOn_flow
#print axioms SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution
#print axioms SingularityLab.Analysis.LocalFlowData.eqOn_of_solution
#print axioms SingularityLab.Analysis.exists_c1_flow
#print axioms SingularityLab.Geometry.LorentzMetricC2.phaseDom
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
#print axioms SingularityLab.Geometry.initDeriv
#print axioms SingularityLab.Geometry.varPos
#print axioms SingularityLab.Geometry.varVel
#print axioms SingularityLab.Geometry.phaseCurve
#print axioms SingularityLab.Geometry.phaseRead
#print axioms SingularityLab.Geometry.varField
#print axioms SingularityLab.Geometry.hasDerivAt_prod_fst
#print axioms SingularityLab.Geometry.hasDerivAt_prod_snd
#print axioms SingularityLab.Geometry.LorentzMetricC2.isOpen_phaseDom
#print axioms SingularityLab.Geometry.LorentzMetricC2.sprayDeriv
#print axioms SingularityLab.Geometry.LorentzMetricC2.isGeodesic_of_spray
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow
#print axioms SingularityLab.Geometry.LorentzMetricC2.jacobi_algebra
#print axioms SingularityLab.Geometry.LorentzMetricC2.variation_of_flow
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_congr_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_congr_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_eq_trD_rep
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_transition
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.mem_target_of_flow
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseCurve_mem
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_phaseCurve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_chart_phaseCurve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_phaseCurve_init
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization
#print axioms SingularityLab.Geometry.spray_derivative
#print axioms SingularityLab.Geometry.local_phase_flow
#print axioms SingularityLab.Geometry.chart_variation
#print axioms SingularityLab.Geometry.phase_chart
#print axioms SingularityLab.Geometry.variation_jacobi
#print axioms SingularityLab.Geometry.jacobi_realization
#print axioms SingularityLab.Geometry.TwoChart.famT
#print axioms SingularityLab.Geometry.TwoChart.famN
#print axioms SingularityLab.Geometry.TwoChart.zT
#print axioms SingularityLab.Geometry.TwoChart.zN
#print axioms SingularityLab.Geometry.TwoChart.zV
#print axioms SingularityLab.Geometry.TwoChart.Bint
#print axioms SingularityLab.Geometry.TwoChart.famL
#print axioms SingularityLab.Geometry.TwoChart.H_H_symm
#print axioms SingularityLab.Geometry.TwoChart.vel_H_symm
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_line
#print axioms SingularityLab.Geometry.TwoChart.line_zero
#print axioms SingularityLab.Geometry.TwoChart.line_isGeodesic
#print axioms SingularityLab.Geometry.TwoChart.contDiff_line
#print axioms SingularityLab.Geometry.TwoChart.physLine_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.TwoChart.vel_physLine
#print axioms SingularityLab.Geometry.TwoChart.Γ_eMinus
#print axioms SingularityLab.Geometry.TwoChart.geodesicField_eMinus
#print axioms SingularityLab.Geometry.TwoChart.continuous_aInvSq
#print axioms SingularityLab.Geometry.TwoChart.Bint_zero
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_Bint
#print axioms SingularityLab.Geometry.TwoChart.continuous_Bint
#print axioms SingularityLab.Geometry.TwoChart.intervalIntegrable_aInvSq
#print axioms SingularityLab.Geometry.TwoChart.Bint_pos
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_aInvSq
#print axioms SingularityLab.Geometry.TwoChart.gB
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_gB
#print axioms SingularityLab.Geometry.TwoChart.gB_identity
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_B
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_gB
#print axioms SingularityLab.Geometry.TwoChart.covDA_bField
#print axioms SingularityLab.Geometry.TwoChart.covDA_gField
#print axioms SingularityLab.Geometry.TwoChart.riemA_bField
#print axioms SingularityLab.Geometry.TwoChart.bField_isJacobi
#print axioms SingularityLab.Geometry.TwoChart.ev00
#print axioms SingularityLab.Geometry.TwoChart.ev01
#print axioms SingularityLab.Geometry.TwoChart.ev10
#print axioms SingularityLab.Geometry.TwoChart.ev11
#print axioms SingularityLab.Geometry.TwoChart.famT_isGeodesic
#print axioms SingularityLab.Geometry.TwoChart.famN_isGeodesic
#print axioms SingularityLab.Geometry.TwoChart.famT_zero
#print axioms SingularityLab.Geometry.TwoChart.famN_zero
#print axioms SingularityLab.Geometry.TwoChart.gA_famT
#print axioms SingularityLab.Geometry.TwoChart.gA_famN
#print axioms SingularityLab.Geometry.TwoChart.varField_famT
#print axioms SingularityLab.Geometry.TwoChart.varField_famN
#print axioms SingularityLab.Geometry.TwoChart.phaseRead_eMinus_line
#print axioms SingularityLab.Geometry.TwoChart.phaseRead_ePlus_line
#print axioms SingularityLab.Geometry.TwoChart.phaseRead_transition
#print axioms SingularityLab.Geometry.TwoChart.flow_line_eMinus
#print axioms SingularityLab.Geometry.TwoChart.zero_mem_eMinus_target
#print axioms SingularityLab.Geometry.TwoChart.flow_translation
#print axioms SingularityLab.Geometry.TwoChart.vel_eventually
#print axioms SingularityLab.Geometry.TwoChart.control_position
#print axioms SingularityLab.Geometry.TwoChart.chartAt_gamma_one
#print axioms SingularityLab.Geometry.TwoChart.control_correction
#print axioms SingularityLab.Geometry.TwoChart.rep_injective_at
#print axioms SingularityLab.Geometry.TwoChart.rep_congr_point
#print axioms SingularityLab.Geometry.TwoChart.gB_zero
#print axioms SingularityLab.Geometry.TwoChart.physField_gamma_zero
#print axioms SingularityLab.Geometry.TwoChart.zV_zero
#print axioms SingularityLab.Geometry.TwoChart.control_velocity
#print axioms SingularityLab.Geometry.TwoChart.abs_pow_four
#print axioms SingularityLab.Geometry.TwoChart.spray_time
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_spray_time
#print axioms SingularityLab.Geometry.TwoChart.not_differentiableAt_sprayDeriv
#print axioms SingularityLab.Geometry.TwoChart.zero_mem_eMinus_U
#print axioms SingularityLab.Geometry.TwoChart.negative_spray
#print axioms SingularityLab.Geometry.TwoChart.famL_zero
#print axioms SingularityLab.Geometry.TwoChart.varField_famL
#print axioms SingularityLab.Geometry.TwoChart.eMinus_famL
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_famL_read
#print axioms SingularityLab.Geometry.TwoChart.residual
#print axioms SingularityLab.Geometry.TwoChart.residual_pos
#print axioms SingularityLab.Geometry.TwoChart.famL_not_geodesic
#print axioms SingularityLab.Geometry.TwoChart.negative_linear
#print axioms SingularityLab.Geometry.SG21Spec.SprayDerivative
#print axioms SingularityLab.Geometry.SG21Spec.LocalPhaseFlow
#print axioms SingularityLab.Geometry.SG21Spec.ChartVariation
#print axioms SingularityLab.Geometry.SG21Spec.PhaseChart
#print axioms SingularityLab.Geometry.SG21Spec.VariationJacobi
#print axioms SingularityLab.Geometry.SG21Spec.JacobiRealization
#print axioms SingularityLab.Geometry.SG21Spec.ControlPosition
#print axioms SingularityLab.Geometry.SG21Spec.ControlCorrection
#print axioms SingularityLab.Geometry.SG21Spec.ControlVelocity
#print axioms SingularityLab.Geometry.SG21Spec.NegativeSpray
#print axioms SingularityLab.Geometry.SG21Spec.NegativeLinear


#print SingularityLab.Geometry.LorentzMetricC2.phaseDom
#print SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
#print SingularityLab.Geometry.initDeriv
#print SingularityLab.Geometry.varPos
#print SingularityLab.Geometry.varVel
#print SingularityLab.Geometry.phaseCurve
#print SingularityLab.Geometry.phaseRead
#print SingularityLab.Geometry.varField
#print SingularityLab.Geometry.TwoChart.famT
#print SingularityLab.Geometry.TwoChart.famN
#print SingularityLab.Geometry.TwoChart.zT
#print SingularityLab.Geometry.TwoChart.zN
#print SingularityLab.Geometry.TwoChart.zV
#print SingularityLab.Geometry.TwoChart.Bint
#print SingularityLab.Geometry.TwoChart.famL
#print SingularityLab.Geometry.SG21Spec.SprayDerivative
#print SingularityLab.Geometry.SG21Spec.LocalPhaseFlow
#print SingularityLab.Geometry.SG21Spec.ChartVariation
#print SingularityLab.Geometry.SG21Spec.PhaseChart
#print SingularityLab.Geometry.SG21Spec.VariationJacobi
#print SingularityLab.Geometry.SG21Spec.JacobiRealization
#print SingularityLab.Geometry.SG21Spec.ControlPosition
#print SingularityLab.Geometry.SG21Spec.ControlCorrection
#print SingularityLab.Geometry.SG21Spec.ControlVelocity
#print SingularityLab.Geometry.SG21Spec.NegativeSpray
#print SingularityLab.Geometry.SG21Spec.NegativeLinear

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.spray_derivative
set_option pp.all true in
#check @SingularityLab.Geometry.local_phase_flow
set_option pp.all true in
#check @SingularityLab.Geometry.chart_variation
set_option pp.all true in
#check @SingularityLab.Geometry.phase_chart
set_option pp.all true in
#check @SingularityLab.Geometry.variation_jacobi
set_option pp.all true in
#check @SingularityLab.Geometry.jacobi_realization
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization
set_option pp.all true in
#check @SingularityLab.Analysis.exists_c1_flow
set_option pp.all true in
#check @SingularityLab.Analysis.exists_localFlowData
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.hasFDerivAt_data
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.deriv_estimate
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.contDiffOn_flow
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.continuousOn_Y
set_option pp.all true in
#check @SingularityLab.Analysis.LocalFlowData.eqOn_of_solution
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.sprayDeriv
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.variation_of_flow
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.jacobi_algebra
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_phaseCurve_init
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_congr_curve
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_position
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_correction
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_velocity
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.negative_spray
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.negative_linear
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.bField_isJacobi
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.physLine_isSpacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.flow_line_eMinus
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.flow_translation
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.famL_not_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.residual
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.spray_time
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.vel_H_symm

#sg_audit_local
