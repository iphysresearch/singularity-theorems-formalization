import SingularityLab

/-!
# SG-20 audit (whole library: SG-01 … SG-20 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg20_dep_check` — dependency layering for the twenty SG-20 modules:
   * the **core** (`C2AlongDefs`, `C2AlongLocal`, `LorentzFrameAlg`, `C2Along`, `C2AlongFrame`,
     `C2AlongMain`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`;
     its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 `C²` layer, the SG-18
     covariance layer, the SG-19 space-time core, the continuous-coefficient linear ODE, the
     matrix-ODE vocabulary and itself, plus — from the frozen `Spacetime`/`Along`/`AlongODE`/
     `Frame` modules — only the listed metric-independent tools;
   * the **controls** (`C2TwoChart*` SG-20 modules) never reach the smooth layer, chart-change,
     the old smooth Jacobi/AlongFrame, flow, HP or any bridge module;
   * no SG-20 production theorem is stored in an input definition or in a C1 target Prop;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields (no frame/solution/curvature field);
   * positive controls: the general theorems call the chart ODE, gluing, covariance and frame
     algebra; the controls call the general SG-20 theorems.
3. `#sg20_regularity_inputs` — regularity/premise input audit of the core theorems.
4. `#print axioms` of every SG-20 declaration whose name has no apostrophe (the frozen structure
   checker cannot parse apostrophe names; those are listed in comments and keep their per-constant
   `#sg_audit` axiom entry), `#print` of the input definitions and C1 targets,
   `pp.all` of the headline types.  The expected targets were fixed at C1 = a3eb00d
   (`SG20Spec.lean`, before any main proof) and are closed by `audit/SG20Expected.lean`.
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
elab "#sg20_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2AlongDefs,
    `SingularityLab.Geometry.C2AlongLocal,
    `SingularityLab.Geometry.LorentzFrameAlg,
    `SingularityLab.Geometry.C2Along,
    `SingularityLab.Geometry.C2AlongFrame,
    `SingularityLab.Geometry.C2AlongMain,
    `SingularityLab.Geometry.C2AlongBridge,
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
    `SingularityLab.Geometry.SG20Spec]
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
  -- layer, the SG-18 covariance layer, the SG-19 space-time core, its own six modules, the
  -- continuous-coefficient linear ODE and the matrix-ODE vocabulary, and -- from the frozen smooth
  -- modules `Spacetime`/`Along`/`AlongODE`/`Frame` -- ONLY the listed metric-independent tools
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
    `SingularityLab.Analysis.LinearODE,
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
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField,
    ``SingularityLab.Geometry.AlongDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CovDiff2At,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_antisymm,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_self,
    ``SingularityLab.Geometry.LorentzMetricC2.DΓ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.bianchi,
    ``SingularityLab.Geometry.LorentzMetricC2.compat_deriv,
    ``SingularityLab.Geometry.LorentzMetricC2.g_riem_antisymm,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_pair,
    ``SingularityLab.Geometry.LorentzMetricC2.g_riem_tangent,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_sum,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_riem_along,
    ``SingularityLab.Geometry.LorentzMetricC2.riemL,
    ``SingularityLab.Geometry.LorentzMetricC2.riemL_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.jacobiSys,
    ``SingularityLab.Geometry.LorentzMetricC2.jacobiSys_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_jacobiSys,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_jacobiSys_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.hasDerivAt_sys,
    ``SingularityLab.Geometry.LorentzMetricC2.isJacobiField_of_sys,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.eventuallyEq,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.mono,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_sum,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.sum,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_parallel,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_eq_zero_of_parallel,
    ``SingularityLab.Geometry.FormAlg.exists_orthonormal_of_posDef,
    ``SingularityLab.Geometry.FormAlg.exists_orthonormal_perp_timelike,
    ``SingularityLab.Geometry.FormAlg.exists_null_frame,
    ``SingularityLab.Geometry.FormAlg.timelike_dual,
    ``SingularityLab.Geometry.FormAlg.timelike_expand,
    ``SingularityLab.Geometry.FormAlg.null_dual,
    ``SingularityLab.Geometry.FormAlg.null_expand,
    ``SingularityLab.Geometry.LorentzMetricC2.isSymmForm_g,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_null,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_form_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_congr₂,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.met_mem_U,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.metric_mem_U,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riem_trD,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_add_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_smul_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.covDA_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.parallelAt_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.gA_const,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.parallel_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_local_solvable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.sum,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.perp,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_expand_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_expand_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_initial_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_timelikeFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.null_initial_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_nullFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_symm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_jacobiMatA'_entry,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero,
    ``SingularityLab.Geometry.curvature_algebra,
    ``SingularityLab.Geometry.jacobi_system,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.chart_dictionary,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.along_germ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.parallel_transport,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.null_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.point_source]
  let ctlAll : List Name := [``SingularityLab.Geometry.TwoChart.toPref,
    ``SingularityLab.Geometry.TwoChart.physField,
    ``SingularityLab.Geometry.TwoChart.gammaN,
    ``SingularityLab.Geometry.TwoChart.tPhys,
    ``SingularityLab.Geometry.TwoChart.tFrame,
    ``SingularityLab.Geometry.TwoChart.tJ,
    ``SingularityLab.Geometry.TwoChart.tJcol,
    ``SingularityLab.Geometry.TwoChart.nPhys,
    ``SingularityLab.Geometry.TwoChart.nFrame,
    ``SingularityLab.Geometry.TwoChart.nAux,
    ``SingularityLab.Geometry.TwoChart.nJ,
    ``SingularityLab.Geometry.TwoChart.nJcol,
    ``SingularityLab.Geometry.TwoChart.inv_transport,
    ``SingularityLab.Geometry.TwoChart.inv_phys_eMinus,
    ``SingularityLab.Geometry.TwoChart.inv_phys_ePlus,
    ``SingularityLab.Geometry.TwoChart.phys_chart,
    ``SingularityLab.Geometry.TwoChart.rep_physField,
    ``SingularityLab.Geometry.TwoChart.rep_physField_eMinus,
    ``SingularityLab.Geometry.TwoChart.rep_physField_ePlus,
    ``SingularityLab.Geometry.TwoChart.toPref_neg,
    ``SingularityLab.Geometry.TwoChart.toPref_nonneg,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_neg,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_nonneg,
    ``SingularityLab.Geometry.TwoChart.physField_eq_zero_iff,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_invPhys,
    ``SingularityLab.Geometry.TwoChart.alongDiffAt_physField,
    ``SingularityLab.Geometry.TwoChart.covDA_physField,
    ``SingularityLab.Geometry.TwoChart.parallelAt_physField_iff,
    ``SingularityLab.Geometry.TwoChart.isParallelAlong_physField,
    ``SingularityLab.Geometry.TwoChart.gam_zero,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_smulLine,
    ``SingularityLab.Geometry.TwoChart.Gam_noE1,
    ``SingularityLab.Geometry.TwoChart.covD_phys_field,
    ``SingularityLab.Geometry.TwoChart.covD_gam_field,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_nullLine,
    ``SingularityLab.Geometry.TwoChart.covD_null_field,
    ``SingularityLab.Geometry.TwoChart.covD_gam_const,
    ``SingularityLab.Geometry.TwoChart.covD_null_const,
    ``SingularityLab.Geometry.TwoChart.covD_gam_e1,
    ``SingularityLab.Geometry.TwoChart.covD_null_e1,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_invA,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ratio,
    ``SingularityLab.Geometry.TwoChart.covD_gam_invA,
    ``SingularityLab.Geometry.TwoChart.covD_null_invA,
    ``SingularityLab.Geometry.TwoChart.covD_gam_ratio,
    ``SingularityLab.Geometry.TwoChart.covD_null_ratio,
    ``SingularityLab.Geometry.TwoChart.riem_e1_e0_e0,
    ``SingularityLab.Geometry.TwoChart.riem_e1_null_null,
    ``SingularityLab.Geometry.TwoChart.riem_u_e0_e0,
    ``SingularityLab.Geometry.TwoChart.riem_u_null_null,
    ``SingularityLab.Geometry.TwoChart.H_gammaN,
    ``SingularityLab.Geometry.TwoChart.H_gammaN_zero,
    ``SingularityLab.Geometry.TwoChart.eMinus_gammaN,
    ``SingularityLab.Geometry.TwoChart.cN,
    ``SingularityLab.Geometry.TwoChart.cN_zero,
    ``SingularityLab.Geometry.TwoChart.ePlus_gammaN,
    ``SingularityLab.Geometry.TwoChart.Pinv_cN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_cN,
    ``SingularityLab.Geometry.TwoChart.contDiff_nullLine,
    ``SingularityLab.Geometry.TwoChart.contDiff_cN,
    ``SingularityLab.Geometry.TwoChart.Gam_null_null,
    ``SingularityLab.Geometry.TwoChart.g_null_null,
    ``SingularityLab.Geometry.TwoChart.kN_ne_zero,
    ``SingularityLab.Geometry.TwoChart.nullLine_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.eMinus_nullGeodesic,
    ``SingularityLab.Geometry.TwoChart.ePlus_nullGeodesic,
    ``SingularityLab.Geometry.TwoChart.gammaN_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gammaN_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gammaN_not_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gammaN_not_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gammaN_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN,
    ``SingularityLab.Geometry.TwoChart.physField_gammaN_neg,
    ``SingularityLab.Geometry.TwoChart.physField_gammaN_nonneg,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_phys,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_ne_zero,
    ``SingularityLab.Geometry.TwoChart.gA_gammaN,
    ``SingularityLab.Geometry.TwoChart.H_comp_gamma,
    ``SingularityLab.Geometry.TwoChart.H_comp_gammaN,
    ``SingularityLab.Geometry.TwoChart.gamma_curveDiff,
    ``SingularityLab.Geometry.TwoChart.gammaN_curveDiff,
    ``SingularityLab.Geometry.TwoChart.physField_add,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_phys,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_eq,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_eq,
    ``SingularityLab.Geometry.TwoChart.gA_physField,
    ``SingularityLab.Geometry.TwoChart.riemA_physField,
    ``SingularityLab.Geometry.TwoChart.tPhys_zero,
    ``SingularityLab.Geometry.TwoChart.tPhys_one,
    ``SingularityLab.Geometry.TwoChart.tPhys_two,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_tPhys,
    ``SingularityLab.Geometry.TwoChart.covD_gam_tPhys,
    ``SingularityLab.Geometry.TwoChart.tFrame_parallel,
    ``SingularityLab.Geometry.TwoChart.gA_vel_tFrame,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame,
    ``SingularityLab.Geometry.TwoChart.tFrame_isTimelikeFrame,
    ``SingularityLab.Geometry.TwoChart.nFrame_eq,
    ``SingularityLab.Geometry.TwoChart.nAux_eq,
    ``SingularityLab.Geometry.TwoChart.nPhys_zero,
    ``SingularityLab.Geometry.TwoChart.nPhys_one,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_nPhys,
    ``SingularityLab.Geometry.TwoChart.covD_null_nPhys,
    ``SingularityLab.Geometry.TwoChart.nFrame_parallel,
    ``SingularityLab.Geometry.TwoChart.nAux_parallel,
    ``SingularityLab.Geometry.TwoChart.gA_vel_nFrame,
    ``SingularityLab.Geometry.TwoChart.gA_nAux_nFrame,
    ``SingularityLab.Geometry.TwoChart.gA_vel_nAux,
    ``SingularityLab.Geometry.TwoChart.gA_nAux_nAux,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame,
    ``SingularityLab.Geometry.TwoChart.nFrame_isNullFrame,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_eq_e1,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_ratio_e1,
    ``SingularityLab.Geometry.TwoChart.covDA2_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_eq_const,
    ``SingularityLab.Geometry.TwoChart.riemA_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.riemA_gamma_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_e1,
    ``SingularityLab.Geometry.TwoChart.covDA2_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_const,
    ``SingularityLab.Geometry.TwoChart.riemA_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.riemA_gammaN_const,
    ``SingularityLab.Geometry.TwoChart.isJacobiAlong_physField,
    ``SingularityLab.Geometry.TwoChart.tJ_eq,
    ``SingularityLab.Geometry.TwoChart.tJ_isJacobi,
    ``SingularityLab.Geometry.TwoChart.tJ_zero,
    ``SingularityLab.Geometry.TwoChart.covDA_tJ,
    ``SingularityLab.Geometry.TwoChart.covDA_tJ_zero,
    ``SingularityLab.Geometry.TwoChart.tJ_unique,
    ``SingularityLab.Geometry.TwoChart.tJcol_eq,
    ``SingularityLab.Geometry.TwoChart.tJcol_zero,
    ``SingularityLab.Geometry.TwoChart.tJcol_isJacobi,
    ``SingularityLab.Geometry.TwoChart.nJ_eq,
    ``SingularityLab.Geometry.TwoChart.nJ_isJacobi,
    ``SingularityLab.Geometry.TwoChart.nJ_zero,
    ``SingularityLab.Geometry.TwoChart.covDA_nJ,
    ``SingularityLab.Geometry.TwoChart.covDA_nJ_zero,
    ``SingularityLab.Geometry.TwoChart.nJ_unique,
    ``SingularityLab.Geometry.TwoChart.nJcol_eq,
    ``SingularityLab.Geometry.TwoChart.nJcol_zero,
    ``SingularityLab.Geometry.TwoChart.nJcol_isJacobi,
    ``SingularityLab.Geometry.TwoChart.riemA_physField_fun,
    ``SingularityLab.Geometry.TwoChart.physField_zero_fun,
    ``SingularityLab.Geometry.TwoChart.riem_smul_first,
    ``SingularityLab.Geometry.TwoChart.riem_tPhys,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma_trace,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma_one,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame_tJ,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame_covDA_tJ,
    ``SingularityLab.Geometry.TwoChart.covDA_tJcol,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA_gamma,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA'_gamma,
    ``SingularityLab.Geometry.TwoChart.riem_nPhys,
    ``SingularityLab.Geometry.TwoChart.tidalA_gammaN,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame_nJ,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame_covDA_nJ,
    ``SingularityLab.Geometry.TwoChart.covDA_nJcol,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA_gammaN,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA'_gammaN,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_eq,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_fun,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_one,
    ``SingularityLab.Geometry.TwoChart.not_differentiableAt_vel_gamma,
    ``SingularityLab.Geometry.TwoChart.finrank_E4_t,
    ``SingularityLab.Geometry.TwoChart.finrank_E4_n,
    ``SingularityLab.Geometry.TwoChart.tJcol_perp0,
    ``SingularityLab.Geometry.TwoChart.tJcol_perp1,
    ``SingularityLab.Geometry.TwoChart.nJcol_perp0,
    ``SingularityLab.Geometry.TwoChart.nJcol_perp1,
    ``SingularityLab.Geometry.TwoChart.tJcol_matrix,
    ``SingularityLab.Geometry.TwoChart.nJcol_matrix,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_value,
    ``SingularityLab.Geometry.TwoChart.tidalA_gammaN_trace,
    ``SingularityLab.Geometry.TwoChart.control_timelike,
    ``SingularityLab.Geometry.TwoChart.control_null,
    ``SingularityLab.Geometry.TwoChart.trace_gamma_fun,
    ``SingularityLab.Geometry.TwoChart.negative_trace,
    ``SingularityLab.Geometry.TwoChart.negative_velocity]
  let specAll : List Name := [``SingularityLab.Geometry.SG20Spec.CurvatureAlgebra,
    ``SingularityLab.Geometry.SG20Spec.JacobiSystem,
    ``SingularityLab.Geometry.SG20Spec.ChartDictionary,
    ``SingularityLab.Geometry.SG20Spec.AlongGerm,
    ``SingularityLab.Geometry.SG20Spec.ParallelTransport,
    ``SingularityLab.Geometry.SG20Spec.JacobiIVP,
    ``SingularityLab.Geometry.SG20Spec.TimelikeFrame,
    ``SingularityLab.Geometry.SG20Spec.NullFrame,
    ``SingularityLab.Geometry.SG20Spec.TidalTimelike,
    ``SingularityLab.Geometry.SG20Spec.TidalNull,
    ``SingularityLab.Geometry.SG20Spec.MatrixInitTimelike,
    ``SingularityLab.Geometry.SG20Spec.MatrixInitNull,
    ``SingularityLab.Geometry.SG20Spec.PointSource,
    ``SingularityLab.Geometry.SG20Spec.OldBridge,
    ``SingularityLab.Geometry.SG20Spec.ControlTimelike,
    ``SingularityLab.Geometry.SG20Spec.ControlNull,
    ``SingularityLab.Geometry.SG20Spec.NegativeTrace,
    ``SingularityLab.Geometry.SG20Spec.NegativeVelocity]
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
  -- (2) controls: core + SG-17/18/19 layers + their targets (StrictC2, TwoChart) + reuse list;
  -- never the smooth space-time, chart-change, old smooth Jacobi/AlongFrame, flow, HP or bridge
  let ctlBannedMods : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.GeodesicFlow,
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
    `SingularityLab.Geometry.C2TwoChartControl]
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
  -- (3) no SG-20 production theorem is stored in an input definition or in a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.riem_antisymm,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_self,
    ``SingularityLab.Geometry.LorentzMetricC2.DΓ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.bianchi,
    ``SingularityLab.Geometry.LorentzMetricC2.compat_deriv,
    ``SingularityLab.Geometry.LorentzMetricC2.g_riem_antisymm,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_pair,
    ``SingularityLab.Geometry.LorentzMetricC2.g_riem_tangent,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_sum,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_riem_along,
    ``SingularityLab.Geometry.LorentzMetricC2.riemL_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.jacobiSys_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_jacobiSys,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_jacobiSys_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.hasDerivAt_sys,
    ``SingularityLab.Geometry.LorentzMetricC2.isJacobiField_of_sys,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.eventuallyEq,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.mono,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_sum,
    ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.sum,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_parallel,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_eq_zero_of_parallel,
    ``SingularityLab.Geometry.FormAlg.exists_orthonormal_of_posDef,
    ``SingularityLab.Geometry.FormAlg.exists_orthonormal_perp_timelike,
    ``SingularityLab.Geometry.FormAlg.exists_null_frame,
    ``SingularityLab.Geometry.FormAlg.timelike_dual,
    ``SingularityLab.Geometry.FormAlg.timelike_expand,
    ``SingularityLab.Geometry.FormAlg.null_dual,
    ``SingularityLab.Geometry.FormAlg.null_expand,
    ``SingularityLab.Geometry.LorentzMetricC2.isSymmForm_g,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_null,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_form_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_congr₂,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.met_mem_U,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.metric_mem_U,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riem_trD,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_add_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_smul_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.covDA_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.parallelAt_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.gA_const,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.parallel_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt.congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_local_solvable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.sum,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.perp,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_expand_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.tidal_expand_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_initial_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_timelikeFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.null_initial_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_nullFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_symm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_jacobiMatA'_entry,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero,
    ``SingularityLab.Geometry.curvature_algebra,
    ``SingularityLab.Geometry.jacobi_system,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.chart_dictionary,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.along_germ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.parallel_transport,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.null_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.point_source,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_covDA,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_riemA,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_ricA,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_parallelAt_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isParallelAlong_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_jacobiAt_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_isJacobiAlong_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_timelikeFrame_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_nullFrame_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_matrices,
    ``SingularityLab.Geometry.LorentzSpacetime.toC2_alongBridge,
    ``SingularityLab.Geometry.TwoChart.inv_transport,
    ``SingularityLab.Geometry.TwoChart.inv_phys_eMinus,
    ``SingularityLab.Geometry.TwoChart.inv_phys_ePlus,
    ``SingularityLab.Geometry.TwoChart.phys_chart,
    ``SingularityLab.Geometry.TwoChart.rep_physField,
    ``SingularityLab.Geometry.TwoChart.rep_physField_eMinus,
    ``SingularityLab.Geometry.TwoChart.rep_physField_ePlus,
    ``SingularityLab.Geometry.TwoChart.toPref_neg,
    ``SingularityLab.Geometry.TwoChart.toPref_nonneg,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_neg,
    ``SingularityLab.Geometry.TwoChart.physField_gamma_nonneg,
    ``SingularityLab.Geometry.TwoChart.physField_eq_zero_iff,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_invPhys,
    ``SingularityLab.Geometry.TwoChart.alongDiffAt_physField,
    ``SingularityLab.Geometry.TwoChart.covDA_physField,
    ``SingularityLab.Geometry.TwoChart.parallelAt_physField_iff,
    ``SingularityLab.Geometry.TwoChart.isParallelAlong_physField,
    ``SingularityLab.Geometry.TwoChart.gam_zero,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_smulLine,
    ``SingularityLab.Geometry.TwoChart.Gam_noE1,
    ``SingularityLab.Geometry.TwoChart.covD_phys_field,
    ``SingularityLab.Geometry.TwoChart.covD_gam_field,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_nullLine,
    ``SingularityLab.Geometry.TwoChart.covD_null_field,
    ``SingularityLab.Geometry.TwoChart.covD_gam_const,
    ``SingularityLab.Geometry.TwoChart.covD_null_const,
    ``SingularityLab.Geometry.TwoChart.covD_gam_e1,
    ``SingularityLab.Geometry.TwoChart.covD_null_e1,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_invA,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ratio,
    ``SingularityLab.Geometry.TwoChart.covD_gam_invA,
    ``SingularityLab.Geometry.TwoChart.covD_null_invA,
    ``SingularityLab.Geometry.TwoChart.covD_gam_ratio,
    ``SingularityLab.Geometry.TwoChart.covD_null_ratio,
    ``SingularityLab.Geometry.TwoChart.riem_e1_e0_e0,
    ``SingularityLab.Geometry.TwoChart.riem_e1_null_null,
    ``SingularityLab.Geometry.TwoChart.riem_u_e0_e0,
    ``SingularityLab.Geometry.TwoChart.riem_u_null_null,
    ``SingularityLab.Geometry.TwoChart.H_gammaN,
    ``SingularityLab.Geometry.TwoChart.H_gammaN_zero,
    ``SingularityLab.Geometry.TwoChart.eMinus_gammaN,
    ``SingularityLab.Geometry.TwoChart.cN_zero,
    ``SingularityLab.Geometry.TwoChart.ePlus_gammaN,
    ``SingularityLab.Geometry.TwoChart.Pinv_cN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_cN,
    ``SingularityLab.Geometry.TwoChart.contDiff_nullLine,
    ``SingularityLab.Geometry.TwoChart.contDiff_cN,
    ``SingularityLab.Geometry.TwoChart.Gam_null_null,
    ``SingularityLab.Geometry.TwoChart.g_null_null,
    ``SingularityLab.Geometry.TwoChart.kN_ne_zero,
    ``SingularityLab.Geometry.TwoChart.nullLine_isGeodesic,
    ``SingularityLab.Geometry.TwoChart.eMinus_nullGeodesic,
    ``SingularityLab.Geometry.TwoChart.ePlus_nullGeodesic,
    ``SingularityLab.Geometry.TwoChart.gammaN_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gammaN_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gammaN_not_mem_eMinus,
    ``SingularityLab.Geometry.TwoChart.gammaN_not_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.gammaN_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN,
    ``SingularityLab.Geometry.TwoChart.physField_gammaN_neg,
    ``SingularityLab.Geometry.TwoChart.physField_gammaN_nonneg,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_phys,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_ne_zero,
    ``SingularityLab.Geometry.TwoChart.gA_gammaN,
    ``SingularityLab.Geometry.TwoChart.H_comp_gamma,
    ``SingularityLab.Geometry.TwoChart.H_comp_gammaN,
    ``SingularityLab.Geometry.TwoChart.gamma_curveDiff,
    ``SingularityLab.Geometry.TwoChart.gammaN_curveDiff,
    ``SingularityLab.Geometry.TwoChart.physField_add,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_phys,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_eq,
    ``SingularityLab.Geometry.TwoChart.vel_gammaN_eq,
    ``SingularityLab.Geometry.TwoChart.gA_physField,
    ``SingularityLab.Geometry.TwoChart.riemA_physField,
    ``SingularityLab.Geometry.TwoChart.tPhys_zero,
    ``SingularityLab.Geometry.TwoChart.tPhys_one,
    ``SingularityLab.Geometry.TwoChart.tPhys_two,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_tPhys,
    ``SingularityLab.Geometry.TwoChart.covD_gam_tPhys,
    ``SingularityLab.Geometry.TwoChart.tFrame_parallel,
    ``SingularityLab.Geometry.TwoChart.gA_vel_tFrame,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame,
    ``SingularityLab.Geometry.TwoChart.tFrame_isTimelikeFrame,
    ``SingularityLab.Geometry.TwoChart.nFrame_eq,
    ``SingularityLab.Geometry.TwoChart.nAux_eq,
    ``SingularityLab.Geometry.TwoChart.nPhys_zero,
    ``SingularityLab.Geometry.TwoChart.nPhys_one,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_nPhys,
    ``SingularityLab.Geometry.TwoChart.covD_null_nPhys,
    ``SingularityLab.Geometry.TwoChart.nFrame_parallel,
    ``SingularityLab.Geometry.TwoChart.nAux_parallel,
    ``SingularityLab.Geometry.TwoChart.gA_vel_nFrame,
    ``SingularityLab.Geometry.TwoChart.gA_nAux_nFrame,
    ``SingularityLab.Geometry.TwoChart.gA_vel_nAux,
    ``SingularityLab.Geometry.TwoChart.gA_nAux_nAux,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame,
    ``SingularityLab.Geometry.TwoChart.nFrame_isNullFrame,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_eq_e1,
    ``SingularityLab.Geometry.TwoChart.differentiableAt_ratio_e1,
    ``SingularityLab.Geometry.TwoChart.covDA2_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gamma_eq_const,
    ``SingularityLab.Geometry.TwoChart.riemA_gamma_e1,
    ``SingularityLab.Geometry.TwoChart.riemA_gamma_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_e1,
    ``SingularityLab.Geometry.TwoChart.covDA2_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_const,
    ``SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_const,
    ``SingularityLab.Geometry.TwoChart.riemA_gammaN_e1,
    ``SingularityLab.Geometry.TwoChart.riemA_gammaN_const,
    ``SingularityLab.Geometry.TwoChart.isJacobiAlong_physField,
    ``SingularityLab.Geometry.TwoChart.tJ_eq,
    ``SingularityLab.Geometry.TwoChart.tJ_isJacobi,
    ``SingularityLab.Geometry.TwoChart.tJ_zero,
    ``SingularityLab.Geometry.TwoChart.covDA_tJ,
    ``SingularityLab.Geometry.TwoChart.covDA_tJ_zero,
    ``SingularityLab.Geometry.TwoChart.tJ_unique,
    ``SingularityLab.Geometry.TwoChart.tJcol_eq,
    ``SingularityLab.Geometry.TwoChart.tJcol_zero,
    ``SingularityLab.Geometry.TwoChart.tJcol_isJacobi,
    ``SingularityLab.Geometry.TwoChart.nJ_eq,
    ``SingularityLab.Geometry.TwoChart.nJ_isJacobi,
    ``SingularityLab.Geometry.TwoChart.nJ_zero,
    ``SingularityLab.Geometry.TwoChart.covDA_nJ,
    ``SingularityLab.Geometry.TwoChart.covDA_nJ_zero,
    ``SingularityLab.Geometry.TwoChart.nJ_unique,
    ``SingularityLab.Geometry.TwoChart.nJcol_eq,
    ``SingularityLab.Geometry.TwoChart.nJcol_zero,
    ``SingularityLab.Geometry.TwoChart.nJcol_isJacobi,
    ``SingularityLab.Geometry.TwoChart.riemA_physField_fun,
    ``SingularityLab.Geometry.TwoChart.physField_zero_fun,
    ``SingularityLab.Geometry.TwoChart.riem_smul_first,
    ``SingularityLab.Geometry.TwoChart.riem_tPhys,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma_trace,
    ``SingularityLab.Geometry.TwoChart.tidalA_gamma_one,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame_tJ,
    ``SingularityLab.Geometry.TwoChart.gA_tFrame_covDA_tJ,
    ``SingularityLab.Geometry.TwoChart.covDA_tJcol,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA_gamma,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA'_gamma,
    ``SingularityLab.Geometry.TwoChart.riem_nPhys,
    ``SingularityLab.Geometry.TwoChart.tidalA_gammaN,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame_nJ,
    ``SingularityLab.Geometry.TwoChart.gA_nFrame_covDA_nJ,
    ``SingularityLab.Geometry.TwoChart.covDA_nJcol,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA_gammaN,
    ``SingularityLab.Geometry.TwoChart.jacobiMatA'_gammaN,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_eq,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_fun,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_one,
    ``SingularityLab.Geometry.TwoChart.not_differentiableAt_vel_gamma,
    ``SingularityLab.Geometry.TwoChart.finrank_E4_t,
    ``SingularityLab.Geometry.TwoChart.finrank_E4_n,
    ``SingularityLab.Geometry.TwoChart.tJcol_perp0,
    ``SingularityLab.Geometry.TwoChart.tJcol_perp1,
    ``SingularityLab.Geometry.TwoChart.nJcol_perp0,
    ``SingularityLab.Geometry.TwoChart.nJcol_perp1,
    ``SingularityLab.Geometry.TwoChart.tJcol_matrix,
    ``SingularityLab.Geometry.TwoChart.nJcol_matrix,
    ``SingularityLab.Geometry.TwoChart.ricA_gamma_value,
    ``SingularityLab.Geometry.TwoChart.tidalA_gammaN_trace,
    ``SingularityLab.Geometry.TwoChart.control_timelike,
    ``SingularityLab.Geometry.TwoChart.control_null,
    ``SingularityLab.Geometry.TwoChart.trace_gamma_fun,
    ``SingularityLab.Geometry.TwoChart.negative_trace,
    ``SingularityLab.Geometry.TwoChart.negative_velocity]
  for r in [``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField,
    ``SingularityLab.Geometry.AlongDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CovDiff2At,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA,
    ``SingularityLab.Geometry.TwoChart.toPref,
    ``SingularityLab.Geometry.TwoChart.physField,
    ``SingularityLab.Geometry.TwoChart.gammaN,
    ``SingularityLab.Geometry.TwoChart.tPhys,
    ``SingularityLab.Geometry.TwoChart.tFrame,
    ``SingularityLab.Geometry.TwoChart.tJ,
    ``SingularityLab.Geometry.TwoChart.tJcol,
    ``SingularityLab.Geometry.TwoChart.nPhys,
    ``SingularityLab.Geometry.TwoChart.nFrame,
    ``SingularityLab.Geometry.TwoChart.nAux,
    ``SingularityLab.Geometry.TwoChart.nJ,
    ``SingularityLab.Geometry.TwoChart.nJcol] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the general theorems really call the chart ODE / gluing / covariance
  -- / frame algebra layers, and the controls call the general SG-20 theorems
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong, ``SingularityLab.Geometry.LorentzMetricC2.exists_parallel),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong, ``SingularityLab.Geometry.glue_exists),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong, ``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong, ``SingularityLab.Geometry.glue_exists),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi, ``SingularityLab.Analysis.exists_linearODE),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi, ``SingularityLab.Geometry.LorentzMetricC2.isJacobiField_of_sys),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn, ``SingularityLab.Geometry.linear_eventuallyEq),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn, ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.eventuallyEq),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA, ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike, ``SingularityLab.Geometry.LorentzMetricC2.ricci_timelike),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null, ``SingularityLab.Geometry.LorentzMetricC2.ricci_null),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_symm, ``SingularityLab.Geometry.LorentzMetricC2.riem_pair),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_initial_frame, ``SingularityLab.Geometry.FormAlg.exists_orthonormal_perp_timelike),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.null_initial_frame, ``SingularityLab.Geometry.FormAlg.exists_null_frame),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.transport_timelikeFrame, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.point_source, ``SingularityLab.MatrixODE.wronskian_const),
    (``SingularityLab.Geometry.LorentzMetricC2.g_riem_antisymm, ``SingularityLab.Geometry.LorentzMetricC2.compat_deriv),
    (``SingularityLab.Geometry.TwoChart.control_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike),
    (``SingularityLab.Geometry.TwoChart.control_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.point_source),
    (``SingularityLab.Geometry.TwoChart.control_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn),
    (``SingularityLab.Geometry.TwoChart.control_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike),
    (``SingularityLab.Geometry.TwoChart.control_null, ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null),
    (``SingularityLab.Geometry.TwoChart.control_null, ``SingularityLab.Geometry.LorentzSpacetimeC2.point_source),
    (``SingularityLab.Geometry.TwoChart.control_null, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn),
    (``SingularityLab.Geometry.TwoChart.control_null, ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null),
    (``SingularityLab.Geometry.TwoChart.negative_trace, ``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line),
    (``SingularityLab.Geometry.TwoChart.negative_trace, ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback),
    (``SingularityLab.Geometry.TwoChart.negative_velocity, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.parallel_vel),
    (``SingularityLab.Geometry.TwoChart.tFrame_parallel, ``SingularityLab.Geometry.TwoChart.covDA_physField),
    (``SingularityLab.Geometry.TwoChart.covDA_physField, ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback)]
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
  logInfo m!"SG-DEP PASS: SG-20 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / chart-change / model / control / bridge / flow / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants stay inside core + SG-17/18/19 layers + their targets + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no flow/HP); 27 input definitions and {specAll.length} C1 targets store no SG-20 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls of the general theorems"


open SingularityLab.Geometry in
elab "#sg20_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange]
  let core : List Name := [``SingularityLab.Geometry.curvature_algebra,
    ``SingularityLab.Geometry.jacobi_system,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.chart_dictionary,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.along_germ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.parallel_transport,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.null_frame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.point_source,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_timelikeFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.transport_nullFrame,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null]
  let bridge : List Name := [``SingularityLab.Geometry.LorentzSpacetime.toC2_alongBridge]
  let ex : List Name := [``SingularityLab.Geometry.TwoChart.control_timelike,
    ``SingularityLab.Geometry.TwoChart.control_null,
    ``SingularityLab.Geometry.TwoChart.negative_trace,
    ``SingularityLab.Geometry.TwoChart.negative_velocity]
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
  logInfo m!"SG-REG-INPUT PASS: {core.length} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 (or C² chart metric) with {nBind} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, the control, flow/Nemytskii or Fact; no binder is an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; {nTest} CurveDiffAt/AlongDiffAt binders concern test curves/fields only (order 1); {nDim} explicit dimension equations (finrank = d+1 / d+2); {bridge.length} bridge theorem is a smooth-lowering consistency statement"

#sg_audit

#sg20_dep_check

#sg20_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
#print axioms SingularityLab.Geometry.AlongDiffAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riemA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ricA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.CovDiff2At
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_antisymm
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_self
#print axioms SingularityLab.Geometry.LorentzMetricC2.DΓ_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.bianchi
#print axioms SingularityLab.Geometry.LorentzMetricC2.compat_deriv
#print axioms SingularityLab.Geometry.LorentzMetricC2.g_riem_antisymm
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_pair
#print axioms SingularityLab.Geometry.LorentzMetricC2.g_riem_tangent
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_sum
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousAt_riem_along
#print axioms SingularityLab.Geometry.LorentzMetricC2.riemL
#print axioms SingularityLab.Geometry.LorentzMetricC2.riemL_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.jacobiSys
#print axioms SingularityLab.Geometry.LorentzMetricC2.jacobiSys_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousAt_jacobiSys
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousOn_jacobiSys_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.hasDerivAt_sys
#print axioms SingularityLab.Geometry.LorentzMetricC2.isJacobiField_of_sys
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.eventuallyEq
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.congr
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.mono
#print axioms SingularityLab.Geometry.LorentzMetricC2.covD_sum
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.sum
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_parallel
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_jacobi
#print axioms SingularityLab.Geometry.LorentzMetricC2.covD_eq_zero_of_parallel
#print axioms SingularityLab.Geometry.FormAlg.exists_orthonormal_of_posDef
#print axioms SingularityLab.Geometry.FormAlg.exists_orthonormal_perp_timelike
#print axioms SingularityLab.Geometry.FormAlg.exists_null_frame
#print axioms SingularityLab.Geometry.FormAlg.timelike_dual
#print axioms SingularityLab.Geometry.FormAlg.timelike_expand
#print axioms SingularityLab.Geometry.FormAlg.null_dual
#print axioms SingularityLab.Geometry.FormAlg.null_expand
#print axioms SingularityLab.Geometry.LorentzMetricC2.isSymmForm_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_timelike
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_null
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidal_form_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.covD_congr₂
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.met_mem_U
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.metric_mem_U
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riem_trD
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riemA_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ricA_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_eventuallyEq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_eventuallyEq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.alongDiffAt_congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_add_fun
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_smul_fun
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.add
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt.smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_add
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.covDA_vel
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt.congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.parallelAt_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.gA_const
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.add
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.parallel_vel
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt.congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_covDA_eventuallyEq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_local_solvable
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.sum
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.perp
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidal_expand_timelike
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidal_expand_null
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.timelike_initial_frame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.transport_timelikeFrame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.null_initial_frame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.transport_nullFrame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_symm
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pointSource
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero
#print axioms SingularityLab.Geometry.curvature_algebra
#print axioms SingularityLab.Geometry.jacobi_system
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.chart_dictionary
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.along_germ
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.parallel_transport
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.timelike_frame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.null_frame
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_null
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.point_source
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_covDA
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_riemA
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_ricA
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_parallelAt_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_isParallelAlong_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_jacobiAt_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_isJacobiAlong_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_timelikeFrame_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_nullFrame_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_matrices
#print axioms SingularityLab.Geometry.LorentzSpacetime.toC2_alongBridge
#print axioms SingularityLab.Geometry.TwoChart.toPref
#print axioms SingularityLab.Geometry.TwoChart.physField
#print axioms SingularityLab.Geometry.TwoChart.gammaN
#print axioms SingularityLab.Geometry.TwoChart.tPhys
#print axioms SingularityLab.Geometry.TwoChart.tFrame
#print axioms SingularityLab.Geometry.TwoChart.tJ
#print axioms SingularityLab.Geometry.TwoChart.tJcol
#print axioms SingularityLab.Geometry.TwoChart.nPhys
#print axioms SingularityLab.Geometry.TwoChart.nFrame
#print axioms SingularityLab.Geometry.TwoChart.nAux
#print axioms SingularityLab.Geometry.TwoChart.nJ
#print axioms SingularityLab.Geometry.TwoChart.nJcol
#print axioms SingularityLab.Geometry.TwoChart.inv_transport
#print axioms SingularityLab.Geometry.TwoChart.inv_phys_eMinus
#print axioms SingularityLab.Geometry.TwoChart.inv_phys_ePlus
#print axioms SingularityLab.Geometry.TwoChart.phys_chart
#print axioms SingularityLab.Geometry.TwoChart.rep_physField
#print axioms SingularityLab.Geometry.TwoChart.rep_physField_eMinus
#print axioms SingularityLab.Geometry.TwoChart.rep_physField_ePlus
#print axioms SingularityLab.Geometry.TwoChart.toPref_neg
#print axioms SingularityLab.Geometry.TwoChart.toPref_nonneg
#print axioms SingularityLab.Geometry.TwoChart.physField_gamma_neg
#print axioms SingularityLab.Geometry.TwoChart.physField_gamma_nonneg
#print axioms SingularityLab.Geometry.TwoChart.physField_eq_zero_iff
#print axioms SingularityLab.Geometry.TwoChart.differentiableAt_invPhys
#print axioms SingularityLab.Geometry.TwoChart.alongDiffAt_physField
#print axioms SingularityLab.Geometry.TwoChart.covDA_physField
#print axioms SingularityLab.Geometry.TwoChart.parallelAt_physField_iff
#print axioms SingularityLab.Geometry.TwoChart.isParallelAlong_physField
#print axioms SingularityLab.Geometry.TwoChart.gam_zero
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_smulLine
#print axioms SingularityLab.Geometry.TwoChart.Gam_noE1
#print axioms SingularityLab.Geometry.TwoChart.covD_phys_field
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_field
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_nullLine
#print axioms SingularityLab.Geometry.TwoChart.covD_null_field
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_const
#print axioms SingularityLab.Geometry.TwoChart.covD_null_const
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_e1
#print axioms SingularityLab.Geometry.TwoChart.covD_null_e1
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_invA
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_ratio
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_invA
#print axioms SingularityLab.Geometry.TwoChart.covD_null_invA
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_ratio
#print axioms SingularityLab.Geometry.TwoChart.covD_null_ratio
#print axioms SingularityLab.Geometry.TwoChart.riem_e1_e0_e0
#print axioms SingularityLab.Geometry.TwoChart.riem_e1_null_null
#print axioms SingularityLab.Geometry.TwoChart.riem_u_e0_e0
#print axioms SingularityLab.Geometry.TwoChart.riem_u_null_null
#print axioms SingularityLab.Geometry.TwoChart.H_gammaN
#print axioms SingularityLab.Geometry.TwoChart.H_gammaN_zero
#print axioms SingularityLab.Geometry.TwoChart.eMinus_gammaN
#print axioms SingularityLab.Geometry.TwoChart.cN
#print axioms SingularityLab.Geometry.TwoChart.cN_zero
#print axioms SingularityLab.Geometry.TwoChart.ePlus_gammaN
#print axioms SingularityLab.Geometry.TwoChart.Pinv_cN
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_cN
#print axioms SingularityLab.Geometry.TwoChart.contDiff_nullLine
#print axioms SingularityLab.Geometry.TwoChart.contDiff_cN
#print axioms SingularityLab.Geometry.TwoChart.Gam_null_null
#print axioms SingularityLab.Geometry.TwoChart.g_null_null
#print axioms SingularityLab.Geometry.TwoChart.kN_ne_zero
#print axioms SingularityLab.Geometry.TwoChart.nullLine_isGeodesic
#print axioms SingularityLab.Geometry.TwoChart.eMinus_nullGeodesic
#print axioms SingularityLab.Geometry.TwoChart.ePlus_nullGeodesic
#print axioms SingularityLab.Geometry.TwoChart.gammaN_mem_eMinus
#print axioms SingularityLab.Geometry.TwoChart.gammaN_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.gammaN_not_mem_eMinus
#print axioms SingularityLab.Geometry.TwoChart.gammaN_not_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.gammaN_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.TwoChart.vel_gammaN
#print axioms SingularityLab.Geometry.TwoChart.physField_gammaN_neg
#print axioms SingularityLab.Geometry.TwoChart.physField_gammaN_nonneg
#print axioms SingularityLab.Geometry.TwoChart.vel_gammaN_phys
#print axioms SingularityLab.Geometry.TwoChart.vel_gammaN_ne_zero
#print axioms SingularityLab.Geometry.TwoChart.gA_gammaN
#print axioms SingularityLab.Geometry.TwoChart.H_comp_gamma
#print axioms SingularityLab.Geometry.TwoChart.H_comp_gammaN
#print axioms SingularityLab.Geometry.TwoChart.gamma_curveDiff
#print axioms SingularityLab.Geometry.TwoChart.gammaN_curveDiff
#print axioms SingularityLab.Geometry.TwoChart.physField_add
#print axioms SingularityLab.Geometry.TwoChart.vel_gamma_phys
#print axioms SingularityLab.Geometry.TwoChart.vel_gamma_eq
#print axioms SingularityLab.Geometry.TwoChart.vel_gammaN_eq
#print axioms SingularityLab.Geometry.TwoChart.gA_physField
#print axioms SingularityLab.Geometry.TwoChart.riemA_physField
#print axioms SingularityLab.Geometry.TwoChart.tPhys_zero
#print axioms SingularityLab.Geometry.TwoChart.tPhys_one
#print axioms SingularityLab.Geometry.TwoChart.tPhys_two
#print axioms SingularityLab.Geometry.TwoChart.differentiableAt_tPhys
#print axioms SingularityLab.Geometry.TwoChart.covD_gam_tPhys
#print axioms SingularityLab.Geometry.TwoChart.tFrame_parallel
#print axioms SingularityLab.Geometry.TwoChart.gA_vel_tFrame
#print axioms SingularityLab.Geometry.TwoChart.gA_tFrame
#print axioms SingularityLab.Geometry.TwoChart.tFrame_isTimelikeFrame
#print axioms SingularityLab.Geometry.TwoChart.nFrame_eq
#print axioms SingularityLab.Geometry.TwoChart.nAux_eq
#print axioms SingularityLab.Geometry.TwoChart.nPhys_zero
#print axioms SingularityLab.Geometry.TwoChart.nPhys_one
#print axioms SingularityLab.Geometry.TwoChart.differentiableAt_nPhys
#print axioms SingularityLab.Geometry.TwoChart.covD_null_nPhys
#print axioms SingularityLab.Geometry.TwoChart.nFrame_parallel
#print axioms SingularityLab.Geometry.TwoChart.nAux_parallel
#print axioms SingularityLab.Geometry.TwoChart.gA_vel_nFrame
#print axioms SingularityLab.Geometry.TwoChart.gA_nAux_nFrame
#print axioms SingularityLab.Geometry.TwoChart.gA_vel_nAux
#print axioms SingularityLab.Geometry.TwoChart.gA_nAux_nAux
#print axioms SingularityLab.Geometry.TwoChart.gA_nFrame
#print axioms SingularityLab.Geometry.TwoChart.nFrame_isNullFrame
#print axioms SingularityLab.Geometry.TwoChart.covDA_gamma_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA_gamma_eq_e1
#print axioms SingularityLab.Geometry.TwoChart.differentiableAt_ratio_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA2_gamma_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA_gamma_const
#print axioms SingularityLab.Geometry.TwoChart.covDA_gamma_eq_const
#print axioms SingularityLab.Geometry.TwoChart.riemA_gamma_e1
#print axioms SingularityLab.Geometry.TwoChart.riemA_gamma_const
#print axioms SingularityLab.Geometry.TwoChart.covDA_gammaN_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA2_gammaN_e1
#print axioms SingularityLab.Geometry.TwoChart.covDA_gammaN_const
#print axioms SingularityLab.Geometry.TwoChart.covDA_gammaN_eq_const
#print axioms SingularityLab.Geometry.TwoChart.riemA_gammaN_e1
#print axioms SingularityLab.Geometry.TwoChart.riemA_gammaN_const
#print axioms SingularityLab.Geometry.TwoChart.isJacobiAlong_physField
#print axioms SingularityLab.Geometry.TwoChart.tJ_eq
#print axioms SingularityLab.Geometry.TwoChart.tJ_isJacobi
#print axioms SingularityLab.Geometry.TwoChart.tJ_zero
#print axioms SingularityLab.Geometry.TwoChart.covDA_tJ
#print axioms SingularityLab.Geometry.TwoChart.covDA_tJ_zero
#print axioms SingularityLab.Geometry.TwoChart.tJ_unique
#print axioms SingularityLab.Geometry.TwoChart.tJcol_eq
#print axioms SingularityLab.Geometry.TwoChart.tJcol_zero
#print axioms SingularityLab.Geometry.TwoChart.tJcol_isJacobi
#print axioms SingularityLab.Geometry.TwoChart.nJ_eq
#print axioms SingularityLab.Geometry.TwoChart.nJ_isJacobi
#print axioms SingularityLab.Geometry.TwoChart.nJ_zero
#print axioms SingularityLab.Geometry.TwoChart.covDA_nJ
#print axioms SingularityLab.Geometry.TwoChart.covDA_nJ_zero
#print axioms SingularityLab.Geometry.TwoChart.nJ_unique
#print axioms SingularityLab.Geometry.TwoChart.nJcol_eq
#print axioms SingularityLab.Geometry.TwoChart.nJcol_zero
#print axioms SingularityLab.Geometry.TwoChart.nJcol_isJacobi
#print axioms SingularityLab.Geometry.TwoChart.riemA_physField_fun
#print axioms SingularityLab.Geometry.TwoChart.physField_zero_fun
#print axioms SingularityLab.Geometry.TwoChart.riem_smul_first
#print axioms SingularityLab.Geometry.TwoChart.riem_tPhys
#print axioms SingularityLab.Geometry.TwoChart.tidalA_gamma
#print axioms SingularityLab.Geometry.TwoChart.tidalA_gamma_trace
#print axioms SingularityLab.Geometry.TwoChart.tidalA_gamma_one
#print axioms SingularityLab.Geometry.TwoChart.gA_tFrame_tJ
#print axioms SingularityLab.Geometry.TwoChart.gA_tFrame_covDA_tJ
#print axioms SingularityLab.Geometry.TwoChart.covDA_tJcol
#print axioms SingularityLab.Geometry.TwoChart.jacobiMatA_gamma
#print axioms SingularityLab.Geometry.TwoChart.riem_nPhys
#print axioms SingularityLab.Geometry.TwoChart.tidalA_gammaN
#print axioms SingularityLab.Geometry.TwoChart.gA_nFrame_nJ
#print axioms SingularityLab.Geometry.TwoChart.gA_nFrame_covDA_nJ
#print axioms SingularityLab.Geometry.TwoChart.covDA_nJcol
#print axioms SingularityLab.Geometry.TwoChart.jacobiMatA_gammaN
#print axioms SingularityLab.Geometry.TwoChart.ricA_gamma_eq
#print axioms SingularityLab.Geometry.TwoChart.ricA_gamma_fun
#print axioms SingularityLab.Geometry.TwoChart.vel_gamma_one
#print axioms SingularityLab.Geometry.TwoChart.not_differentiableAt_vel_gamma
#print axioms SingularityLab.Geometry.TwoChart.finrank_E4_t
#print axioms SingularityLab.Geometry.TwoChart.finrank_E4_n
#print axioms SingularityLab.Geometry.TwoChart.tJcol_perp0
#print axioms SingularityLab.Geometry.TwoChart.tJcol_perp1
#print axioms SingularityLab.Geometry.TwoChart.nJcol_perp0
#print axioms SingularityLab.Geometry.TwoChart.nJcol_perp1
#print axioms SingularityLab.Geometry.TwoChart.tJcol_matrix
#print axioms SingularityLab.Geometry.TwoChart.nJcol_matrix
#print axioms SingularityLab.Geometry.TwoChart.ricA_gamma_value
#print axioms SingularityLab.Geometry.TwoChart.tidalA_gammaN_trace
#print axioms SingularityLab.Geometry.TwoChart.control_timelike
#print axioms SingularityLab.Geometry.TwoChart.control_null
#print axioms SingularityLab.Geometry.TwoChart.trace_gamma_fun
#print axioms SingularityLab.Geometry.TwoChart.negative_trace
#print axioms SingularityLab.Geometry.TwoChart.negative_velocity
#print axioms SingularityLab.Geometry.SG20Spec.CurvatureAlgebra
#print axioms SingularityLab.Geometry.SG20Spec.JacobiSystem
#print axioms SingularityLab.Geometry.SG20Spec.ChartDictionary
#print axioms SingularityLab.Geometry.SG20Spec.AlongGerm
#print axioms SingularityLab.Geometry.SG20Spec.ParallelTransport
#print axioms SingularityLab.Geometry.SG20Spec.JacobiIVP
#print axioms SingularityLab.Geometry.SG20Spec.TimelikeFrame
#print axioms SingularityLab.Geometry.SG20Spec.NullFrame
#print axioms SingularityLab.Geometry.SG20Spec.TidalTimelike
#print axioms SingularityLab.Geometry.SG20Spec.TidalNull
#print axioms SingularityLab.Geometry.SG20Spec.MatrixInitTimelike
#print axioms SingularityLab.Geometry.SG20Spec.MatrixInitNull
#print axioms SingularityLab.Geometry.SG20Spec.PointSource
#print axioms SingularityLab.Geometry.SG20Spec.OldBridge
#print axioms SingularityLab.Geometry.SG20Spec.ControlTimelike
#print axioms SingularityLab.Geometry.SG20Spec.ControlNull
#print axioms SingularityLab.Geometry.SG20Spec.NegativeTrace
#print axioms SingularityLab.Geometry.SG20Spec.NegativeVelocity

-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA'
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_jacobiMatA'_entry
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_timelike
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_null
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.TwoChart.jacobiMatA'_gamma
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.TwoChart.jacobiMatA'_gammaN

#print SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
#print SingularityLab.Geometry.AlongDiffAt
#print SingularityLab.Geometry.LorentzSpacetimeC2.covDA
#print SingularityLab.Geometry.LorentzSpacetimeC2.riemA
#print SingularityLab.Geometry.LorentzSpacetimeC2.ricA
#print SingularityLab.Geometry.LorentzSpacetimeC2.CovDiff2At
#print SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
#print SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
#print SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA
#print SingularityLab.Geometry.LorentzSpacetimeC2.jacobiMatA'
#print SingularityLab.Geometry.LorentzSpacetimeC2.tidalA
#print SingularityLab.Geometry.TwoChart.toPref
#print SingularityLab.Geometry.TwoChart.physField
#print SingularityLab.Geometry.TwoChart.gammaN
#print SingularityLab.Geometry.TwoChart.tPhys
#print SingularityLab.Geometry.TwoChart.tFrame
#print SingularityLab.Geometry.TwoChart.tJ
#print SingularityLab.Geometry.TwoChart.tJcol
#print SingularityLab.Geometry.TwoChart.nPhys
#print SingularityLab.Geometry.TwoChart.nFrame
#print SingularityLab.Geometry.TwoChart.nAux
#print SingularityLab.Geometry.TwoChart.nJ
#print SingularityLab.Geometry.TwoChart.nJcol
#print SingularityLab.Geometry.SG20Spec.CurvatureAlgebra
#print SingularityLab.Geometry.SG20Spec.JacobiSystem
#print SingularityLab.Geometry.SG20Spec.ChartDictionary
#print SingularityLab.Geometry.SG20Spec.AlongGerm
#print SingularityLab.Geometry.SG20Spec.ParallelTransport
#print SingularityLab.Geometry.SG20Spec.JacobiIVP
#print SingularityLab.Geometry.SG20Spec.TimelikeFrame
#print SingularityLab.Geometry.SG20Spec.NullFrame
#print SingularityLab.Geometry.SG20Spec.TidalTimelike
#print SingularityLab.Geometry.SG20Spec.TidalNull
#print SingularityLab.Geometry.SG20Spec.MatrixInitTimelike
#print SingularityLab.Geometry.SG20Spec.MatrixInitNull
#print SingularityLab.Geometry.SG20Spec.PointSource
#print SingularityLab.Geometry.SG20Spec.OldBridge
#print SingularityLab.Geometry.SG20Spec.ControlTimelike
#print SingularityLab.Geometry.SG20Spec.ControlNull
#print SingularityLab.Geometry.SG20Spec.NegativeTrace
#print SingularityLab.Geometry.SG20Spec.NegativeVelocity

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.curvature_algebra
set_option pp.all true in
#check @SingularityLab.Geometry.jacobi_system
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.chart_dictionary
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.along_germ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.parallel_transport
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.timelike_frame
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.null_frame
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit_null
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.point_source
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.toC2_alongBridge
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_null
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.negative_trace
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.negative_velocity
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.tFrame_isTimelikeFrame
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.nFrame_isNullFrame
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.tJ_isJacobi
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.nJ_isJacobi
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.tJ_unique
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.nJ_unique
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.tidalA_gamma
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.tidalA_gammaN
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.ricA_gamma_eq
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.gammaN_isSpacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.not_differentiableAt_vel_gamma
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.covDA_physField

#sg_audit_local
