import SingularityLab

/-!
# SG-22 audit (whole library: SG-01 … SG-22 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg22_dep_check` — dependency layering for the eight SG-22 modules:
   * the **core** (`C2CompactBase`, `C2CompactProp`, `C2CompactFamily`, `C2CompactJacobi`) reaches
     neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie
     in the Lorentz/Koszul algebra, the SG-17 … SG-21 `C²` layers (incl. the SG-21 analysis layer), the
     SG-22 C1 property blocks (`SG22Spec`, states the results), the matrix-ODE vocabulary, plus — from
     the frozen `Spacetime`/`Along`/`AlongODE`/`Frame` modules — only the listed metric-independent tools;
   * the **controls** (`C2HalfDefs`, `C2CompactCtl`, `C2HalfNeg`) never reach the smooth layer,
     chart-change, the old smooth Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or any bridge;
   * no SG-22 post-C1 production theorem is stored in an input construction, an internal core
     construction (`maxGeo`, `maxDom`, `famC`, `domC`, `LocRep`) or a C1 target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the compact-segment theorem calls the connectedness propagation, the
     variable-anchor flow shift, SG-19 maximality/uniqueness, the tube lemma, the SG-21 local flow /
     variation theorems and SG-20 `eqOn₂`; the controls call `compact_segment`.
3. `#sg22_regularity_inputs` — premise input audit of `compact_segment`, `exists_compact`.
4. `#print axioms` of every SG-22 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = d1e2f43 (`SG22Spec.lean`, before any main proof) and are closed by `audit/SG22Expected.lean`.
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
elab "#sg22_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2CompactBase,
    `SingularityLab.Geometry.C2CompactProp,
    `SingularityLab.Geometry.C2CompactFamily,
    `SingularityLab.Geometry.C2CompactJacobi,
    `SingularityLab.Geometry.C2HalfDefs,
    `SingularityLab.Geometry.C2CompactCtl,
    `SingularityLab.Geometry.C2HalfNeg,
    `SingularityLab.Geometry.SG22Spec]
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
  let anaAll : List Name := []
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
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks (SG22Spec) and core,
  -- the matrix-ODE vocabulary, and -- from the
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
    `SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2CompactBase,
    `SingularityLab.Geometry.C2CompactProp,
    `SingularityLab.Geometry.C2CompactFamily,
    `SingularityLab.Geometry.C2CompactJacobi,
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
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxDom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition,
    ``SingularityLab.Geometry.contDiffAt_comp_of_eq,
    ``SingularityLab.Geometry.phaseRead_congr_nhds,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.domC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.box,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.eventually,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.mem_dom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_congr_point,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_eq_id_of_eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment]
  let ctlAll : List Name := [``SingularityLab.Geometry.HalfSpace.E4,
    ``SingularityLab.Geometry.HalfSpace.U,
    ``SingularityLab.Geometry.HalfSpace.isOpen_U,
    ``SingularityLab.Geometry.HalfSpace.mem_U,
    ``SingularityLab.Geometry.HalfSpace.HX,
    ``SingularityLab.Geometry.HalfSpace.coord,
    ``SingularityLab.Geometry.HalfSpace.coord_mem,
    ``SingularityLab.Geometry.HalfSpace.mk,
    ``SingularityLab.Geometry.HalfSpace.coord_mk,
    ``SingularityLab.Geometry.HalfSpace.mk_coord,
    ``SingularityLab.Geometry.HalfSpace.coord_injective,
    ``SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord,
    ``SingularityLab.Geometry.HalfSpace.chart,
    ``SingularityLab.Geometry.HalfSpace.chart_apply,
    ``SingularityLab.Geometry.HalfSpace.chart_source,
    ``SingularityLab.Geometry.HalfSpace.chart_target,
    ``SingularityLab.Geometry.HalfSpace.chart_symm_apply,
    ``SingularityLab.Geometry.HalfSpace.atlas_eq,
    ``SingularityLab.Geometry.HalfSpace.chartAt_eq,
    ``SingularityLab.Geometry.HalfSpace.chart_mem,
    ``SingularityLab.Geometry.HalfSpace.mem_atlas_iff,
    ``SingularityLab.Geometry.HalfSpace.transition_eq_self,
    ``SingularityLab.Geometry.HalfSpace.flat,
    ``SingularityLab.Geometry.HalfSpace.fderiv_transition_self,
    ``SingularityLab.Geometry.HalfSpace.eta_e0,
    ``SingularityLab.Geometry.HalfSpace.SH,
    ``SingularityLab.Geometry.HalfSpace.gammaH,
    ``SingularityLab.Geometry.TwoChart.chartAt_gamma_zero,
    ``SingularityLab.Geometry.TwoChart.chartAt_gammaN_zero,
    ``SingularityLab.Geometry.TwoChart.famT_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.famN_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.a_two,
    ``SingularityLab.Geometry.TwoChart.a_neg_two,
    ``SingularityLab.Geometry.TwoChart.Bint_neg_two,
    ``SingularityLab.Geometry.TwoChart.z0_gamma,
    ``SingularityLab.Geometry.TwoChart.z0_gammaN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zV,
    ``SingularityLab.Geometry.TwoChart.contDiff_zT,
    ``SingularityLab.Geometry.TwoChart.contDiff_zN,
    ``SingularityLab.Geometry.TwoChart.contDiff_zV,
    ``SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead,
    ``SingularityLab.Geometry.TwoChart.family_ident,
    ``SingularityLab.Geometry.TwoChart.read_deriv,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famN,
    ``SingularityLab.Geometry.TwoChart.rep_physField_e1,
    ``SingularityLab.Geometry.TwoChart.varField_congr_family,
    ``SingularityLab.Geometry.TwoChart.control_compactT,
    ``SingularityLab.Geometry.TwoChart.fderiv_endPhase,
    ``SingularityLab.Geometry.TwoChart.control_compactN,
    ``SingularityLab.Geometry.TwoChart.negative_chartBoundary,
    ``SingularityLab.Geometry.HalfSpace.flat_Γ,
    ``SingularityLab.Geometry.HalfSpace.met_g,
    ``SingularityLab.Geometry.HalfSpace.met_Γ,
    ``SingularityLab.Geometry.HalfSpace.gammaH_chart,
    ``SingularityLab.Geometry.HalfSpace.gammaH_isGeodesic,
    ``SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.vel_gammaH,
    ``SingularityLab.Geometry.HalfSpace.chart_of_geodesic,
    ``SingularityLab.Geometry.HalfSpace.negative_halfspace]
  let specAll : List Name := [``SingularityLab.Geometry.SG22Spec.z0,
    ``SingularityLab.Geometry.SG22Spec.jacPath,
    ``SingularityLab.Geometry.SG22Spec.FamilyProps,
    ``SingularityLab.Geometry.SG22Spec.VariationProps,
    ``SingularityLab.Geometry.SG22Spec.RealizationProps,
    ``SingularityLab.Geometry.SG22Spec.EndpointProps,
    ``SingularityLab.Geometry.SG22Spec.CompactSegment,
    ``SingularityLab.Geometry.SG22Spec.ControlCompactT,
    ``SingularityLab.Geometry.SG22Spec.ControlCompactN,
    ``SingularityLab.Geometry.SG22Spec.NegativeChartBoundary,
    ``SingularityLab.Geometry.SG22Spec.NegativeHalfspace]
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
  -- (2) controls: core + SG-17 … SG-21 layers + their targets (StrictC2, TwoChart, SG-20/21 two-chart
  -- control modules, the frozen pointwise Minkowski form, the SG-22 half-space input) + reuse list; never the smooth space-time, chart-change, old smooth/C³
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
    `SingularityLab.Geometry.C2TwoChartFlowNeg,
    `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.C2HalfDefs,
    `SingularityLab.Geometry.C2CompactCtl,
    `SingularityLab.Geometry.C2HalfNeg]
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
  -- (3) no SG-22 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition,
    ``SingularityLab.Geometry.contDiffAt_comp_of_eq,
    ``SingularityLab.Geometry.phaseRead_congr_nhds,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.box,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.eventually,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.mem_dom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.of_flow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_phaseCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_congr_point,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_eq_id_of_eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment,
    ``SingularityLab.Geometry.TwoChart.chartAt_gamma_zero,
    ``SingularityLab.Geometry.TwoChart.chartAt_gammaN_zero,
    ``SingularityLab.Geometry.TwoChart.famT_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.famN_mem_ePlus,
    ``SingularityLab.Geometry.TwoChart.a_two,
    ``SingularityLab.Geometry.TwoChart.a_neg_two,
    ``SingularityLab.Geometry.TwoChart.Bint_neg_two,
    ``SingularityLab.Geometry.TwoChart.z0_gamma,
    ``SingularityLab.Geometry.TwoChart.z0_gammaN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_zV,
    ``SingularityLab.Geometry.TwoChart.contDiff_zT,
    ``SingularityLab.Geometry.TwoChart.contDiff_zN,
    ``SingularityLab.Geometry.TwoChart.contDiff_zV,
    ``SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead,
    ``SingularityLab.Geometry.TwoChart.family_ident,
    ``SingularityLab.Geometry.TwoChart.read_deriv,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famT,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famN,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famN,
    ``SingularityLab.Geometry.TwoChart.rep_physField_e1,
    ``SingularityLab.Geometry.TwoChart.varField_congr_family,
    ``SingularityLab.Geometry.TwoChart.control_compactT,
    ``SingularityLab.Geometry.TwoChart.fderiv_endPhase,
    ``SingularityLab.Geometry.TwoChart.control_compactN,
    ``SingularityLab.Geometry.TwoChart.negative_chartBoundary,
    ``SingularityLab.Geometry.HalfSpace.flat_Γ,
    ``SingularityLab.Geometry.HalfSpace.met_g,
    ``SingularityLab.Geometry.HalfSpace.met_Γ,
    ``SingularityLab.Geometry.HalfSpace.gammaH_chart,
    ``SingularityLab.Geometry.HalfSpace.gammaH_isGeodesic,
    ``SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.vel_gammaH,
    ``SingularityLab.Geometry.HalfSpace.chart_of_geodesic,
    ``SingularityLab.Geometry.HalfSpace.negative_halfspace]
  for r in [``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxDom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.domC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep,
    ``SingularityLab.Geometry.HalfSpace.U,
    ``SingularityLab.Geometry.HalfSpace.HX,
    ``SingularityLab.Geometry.HalfSpace.coord,
    ``SingularityLab.Geometry.HalfSpace.mk,
    ``SingularityLab.Geometry.HalfSpace.chart,
    ``SingularityLab.Geometry.HalfSpace.flat,
    ``SingularityLab.Geometry.HalfSpace.SH,
    ``SingularityLab.Geometry.HalfSpace.gammaH] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the compact-segment theorem really calls the propagation (connectedness,
  -- variable-anchor shift, SG-19 maximality/uniqueness), the tube lemma, the SG-21 local flow and
  -- variation theorems and the SG-20 uniqueness; the controls call the general SG-22 theorem
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment, ``SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment, ``SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment, ``SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact, ``generalized_tube_lemma),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along, ``SingularityLab.Geometry.subset_of_open_closed),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along, ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend, ``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow, ``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read, ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation, ``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong),
    (``SingularityLab.Geometry.TwoChart.control_compactT, ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment),
    (``SingularityLab.Geometry.TwoChart.control_compactT, ``SingularityLab.Geometry.TwoChart.control_position),
    (``SingularityLab.Geometry.TwoChart.control_compactT, ``SingularityLab.Geometry.TwoChart.bField_isJacobi),
    (``SingularityLab.Geometry.TwoChart.control_compactT, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.TwoChart.control_compactN, ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment),
    (``SingularityLab.Geometry.TwoChart.negative_chartBoundary, ``SingularityLab.Geometry.TwoChart.control_chartBoundary),
    (``SingularityLab.Geometry.TwoChart.negative_chartBoundary, ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment),
    (``SingularityLab.Geometry.HalfSpace.negative_halfspace, ``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment),
    (``SingularityLab.Geometry.HalfSpace.chart_of_geodesic, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.chart),
    (``SingularityLab.Geometry.HalfSpace.chart_of_geodesic, ``IsOpen.is_const_of_deriv_eq_zero)]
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
  logInfo m!"SG-DEP PASS: SG-22 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants stay inside core + SG-17 … SG-21 layers + their targets + Minkowski pointwise form + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); 13 constructions and {specAll.length} C1 targets/blocks store no SG-22 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg22_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField,
    ``SG22Spec.FamilyProps, ``SG22Spec.VariationProps, ``SG22Spec.RealizationProps,
    ``SG22Spec.EndpointProps, ``LorentzSpacetimeC2.LocRep, ``LorentzSpacetimeC2.famC]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace]
  let core : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact]
  let bridge : List Name := []
  let ex : List Name := [``SingularityLab.Geometry.TwoChart.control_compactT,
    ``SingularityLab.Geometry.TwoChart.control_compactN,
    ``SingularityLab.Geometry.TwoChart.negative_chartBoundary,
    ``SingularityLab.Geometry.HalfSpace.negative_halfspace]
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
  logInfo m!"SG-REG-INPUT PASS: {core.length} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 property-block / LocRep / famC premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; {nTest} CurveDiffAt/AlongDiffAt binders; {nDim} explicit dimension equations; no bridge theorem"

#sg_audit

#sg22_dep_check

#sg22_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.maxDom
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition
#print axioms SingularityLab.Geometry.contDiffAt_comp_of_eq
#print axioms SingularityLab.Geometry.phaseRead_congr_nhds
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.famC
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.domC
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.box
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.eventually
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.mem_dom
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt_slice
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.of_flow
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_phaseCurve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_congr_point
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_eq_id_of_eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment
#print axioms SingularityLab.Geometry.HalfSpace.E4
#print axioms SingularityLab.Geometry.HalfSpace.U
#print axioms SingularityLab.Geometry.HalfSpace.isOpen_U
#print axioms SingularityLab.Geometry.HalfSpace.mem_U
#print axioms SingularityLab.Geometry.HalfSpace.HX
#print axioms SingularityLab.Geometry.HalfSpace.coord
#print axioms SingularityLab.Geometry.HalfSpace.coord_mem
#print axioms SingularityLab.Geometry.HalfSpace.mk
#print axioms SingularityLab.Geometry.HalfSpace.coord_mk
#print axioms SingularityLab.Geometry.HalfSpace.mk_coord
#print axioms SingularityLab.Geometry.HalfSpace.coord_injective
#print axioms SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord
#print axioms SingularityLab.Geometry.HalfSpace.chart
#print axioms SingularityLab.Geometry.HalfSpace.chart_apply
#print axioms SingularityLab.Geometry.HalfSpace.chart_source
#print axioms SingularityLab.Geometry.HalfSpace.chart_target
#print axioms SingularityLab.Geometry.HalfSpace.chart_symm_apply
#print axioms SingularityLab.Geometry.HalfSpace.atlas_eq
#print axioms SingularityLab.Geometry.HalfSpace.chartAt_eq
#print axioms SingularityLab.Geometry.HalfSpace.chart_mem
#print axioms SingularityLab.Geometry.HalfSpace.mem_atlas_iff
#print axioms SingularityLab.Geometry.HalfSpace.transition_eq_self
#print axioms SingularityLab.Geometry.HalfSpace.flat
#print axioms SingularityLab.Geometry.HalfSpace.fderiv_transition_self
#print axioms SingularityLab.Geometry.HalfSpace.eta_e0
#print axioms SingularityLab.Geometry.HalfSpace.SH
#print axioms SingularityLab.Geometry.HalfSpace.gammaH
#print axioms SingularityLab.Geometry.TwoChart.chartAt_gamma_zero
#print axioms SingularityLab.Geometry.TwoChart.chartAt_gammaN_zero
#print axioms SingularityLab.Geometry.TwoChart.famT_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.famN_mem_ePlus
#print axioms SingularityLab.Geometry.TwoChart.a_two
#print axioms SingularityLab.Geometry.TwoChart.a_neg_two
#print axioms SingularityLab.Geometry.TwoChart.Bint_neg_two
#print axioms SingularityLab.Geometry.TwoChart.z0_gamma
#print axioms SingularityLab.Geometry.TwoChart.z0_gammaN
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_zT
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_zN
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_zV
#print axioms SingularityLab.Geometry.TwoChart.contDiff_zT
#print axioms SingularityLab.Geometry.TwoChart.contDiff_zN
#print axioms SingularityLab.Geometry.TwoChart.contDiff_zV
#print axioms SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead
#print axioms SingularityLab.Geometry.TwoChart.family_ident
#print axioms SingularityLab.Geometry.TwoChart.read_deriv
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famT
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famT
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famN
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famN
#print axioms SingularityLab.Geometry.TwoChart.rep_physField_e1
#print axioms SingularityLab.Geometry.TwoChart.varField_congr_family
#print axioms SingularityLab.Geometry.TwoChart.control_compactT
#print axioms SingularityLab.Geometry.TwoChart.fderiv_endPhase
#print axioms SingularityLab.Geometry.TwoChart.control_compactN
#print axioms SingularityLab.Geometry.TwoChart.negative_chartBoundary
#print axioms SingularityLab.Geometry.HalfSpace.flat_Γ
#print axioms SingularityLab.Geometry.HalfSpace.met_g
#print axioms SingularityLab.Geometry.HalfSpace.met_Γ
#print axioms SingularityLab.Geometry.HalfSpace.gammaH_chart
#print axioms SingularityLab.Geometry.HalfSpace.gammaH_isGeodesic
#print axioms SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.HalfSpace.vel_gammaH
#print axioms SingularityLab.Geometry.HalfSpace.chart_of_geodesic
#print axioms SingularityLab.Geometry.HalfSpace.negative_halfspace
#print axioms SingularityLab.Geometry.SG22Spec.z0
#print axioms SingularityLab.Geometry.SG22Spec.jacPath
#print axioms SingularityLab.Geometry.SG22Spec.FamilyProps
#print axioms SingularityLab.Geometry.SG22Spec.VariationProps
#print axioms SingularityLab.Geometry.SG22Spec.RealizationProps
#print axioms SingularityLab.Geometry.SG22Spec.EndpointProps
#print axioms SingularityLab.Geometry.SG22Spec.CompactSegment
#print axioms SingularityLab.Geometry.SG22Spec.ControlCompactT
#print axioms SingularityLab.Geometry.SG22Spec.ControlCompactN
#print axioms SingularityLab.Geometry.SG22Spec.NegativeChartBoundary
#print axioms SingularityLab.Geometry.SG22Spec.NegativeHalfspace


#print SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo
#print SingularityLab.Geometry.LorentzSpacetimeC2.maxDom
#print SingularityLab.Geometry.LorentzSpacetimeC2.famC
#print SingularityLab.Geometry.LorentzSpacetimeC2.domC
#print SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
#print SingularityLab.Geometry.HalfSpace.U
#print SingularityLab.Geometry.HalfSpace.HX
#print SingularityLab.Geometry.HalfSpace.coord
#print SingularityLab.Geometry.HalfSpace.mk
#print SingularityLab.Geometry.HalfSpace.chart
#print SingularityLab.Geometry.HalfSpace.flat
#print SingularityLab.Geometry.HalfSpace.SH
#print SingularityLab.Geometry.HalfSpace.gammaH
#print SingularityLab.Geometry.SG22Spec.z0
#print SingularityLab.Geometry.SG22Spec.jacPath
#print SingularityLab.Geometry.SG22Spec.FamilyProps
#print SingularityLab.Geometry.SG22Spec.VariationProps
#print SingularityLab.Geometry.SG22Spec.RealizationProps
#print SingularityLab.Geometry.SG22Spec.EndpointProps
#print SingularityLab.Geometry.SG22Spec.CompactSegment
#print SingularityLab.Geometry.SG22Spec.ControlCompactT
#print SingularityLab.Geometry.SG22Spec.ControlCompactN
#print SingularityLab.Geometry.SG22Spec.NegativeChartBoundary
#print SingularityLab.Geometry.SG22Spec.NegativeHalfspace

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_compactT
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.control_compactN
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.negative_chartBoundary
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.negative_halfspace
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.family_ident
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.read_deriv
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.fderiv_endPhase
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.Bint_neg_two
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.z0_gamma
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.z0_gammaN
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.chart_of_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.flat_Γ
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic

#sg_audit_local
