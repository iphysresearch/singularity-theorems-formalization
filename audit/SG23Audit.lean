import SingularityLab

/-!
# SG-23 audit (whole library: SG-01 … SG-23 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg23_dep_check` — dependency layering for the twelve SG-23 modules:
   * the **core** (`C2RadialDefs`, `C2RadialBase`, `C2RadialFamily`, `C2RadialJacobi`, `C2RadialEnergy`,
     `C2RadialTime`, the new analysis tool `ParamIntegralS`) reaches neither the smooth `LorentzMetric`
     nor the smooth `LorentzSpacetime`; its project dependencies lie in the Lorentz/Koszul algebra, the
     SG-17 … SG-22 `C²` layers, the C1 file `SG23Spec`, the matrix-ODE vocabulary, plus — from the
     frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed
     metric-independent tools (the old smooth second/length variation, non-maximality, conjugate and
     index-form modules are never reached);
   * the **controls** (`C2RadialCtlHalf`, `C2RadialCtlPW`, `C2RadialCtlTwo`) never reach the old smooth
     SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm/Jacobi/AlongFrame/flow/exp/HP
     modules; only the plane-wave control uses the one-way smooth→`C²` bridge;
   * no SG-23 post-C1 production theorem is stored in an input construction, an internal
     construction or a C1 target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the general roots call the tube lemma, SG-22 `LocRep.variation`, the actual
     metric compatibility `hasDerivAt_gA`, `Γ_symm`, `riem_pair`, the new `s`-only integral tool, the
     chart dictionary and `lt_of_deriv2_pos`; the controls call the general SG-23 roots.
3. `#sg23_regularity_inputs` — premise input audit of the two general C1 targets.
4. `#print axioms` of every SG-23 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = bc5d02c (`SG23Spec.lean`, `SG23CtlSpec.lean`, `C2RadialDefs.lean`, before any main proof) and
   are closed by `audit/SG23Expected.lean`.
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
elab "#sg23_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Analysis.ParamIntegralS,
    `SingularityLab.Geometry.C2RadialDefs,
    `SingularityLab.Geometry.C2RadialBase,
    `SingularityLab.Geometry.C2RadialFamily,
    `SingularityLab.Geometry.C2RadialJacobi,
    `SingularityLab.Geometry.C2RadialEnergy,
    `SingularityLab.Geometry.C2RadialTime,
    `SingularityLab.Geometry.C2RadialCtlHalf,
    `SingularityLab.Geometry.C2RadialCtlPW,
    `SingularityLab.Geometry.C2RadialCtlTwo,
    `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.SG23CtlSpec]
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
  let anaAllowedMods : List Name := [`SingularityLab.Analysis.ParamIntegralS]
  let anaAll : List Name := [``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv]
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
  -- the SG-23 C1 file (SG23Spec, C2RadialDefs), core and s-only integral tool, the matrix-ODE
  -- vocabulary, and -- from the frozen modules `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` -- ONLY the listed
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
    `SingularityLab.Geometry.C2RadialDefs,
    `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.C2RadialBase,
    `SingularityLab.Geometry.C2RadialFamily,
    `SingularityLab.Geometry.C2RadialJacobi,
    `SingularityLab.Geometry.C2RadialEnergy,
    `SingularityLab.Geometry.C2RadialTime,
    `SingularityLab.Analysis.LinearODE,
    `SingularityLab.Analysis.C1FlowGronwall,
    `SingularityLab.Analysis.C1FlowLocal,
    `SingularityLab.Analysis.C1FlowVar,
    `SingularityLab.Analysis.C1Flow,
    `SingularityLab.Analysis.ParamIntegralS,
    `SingularityLab.MatrixODE.Calculus,
    `SingularityLab.MatrixODE.Riccati]
  let reuseMods : List Name := [`SingularityLab.Geometry.Spacetime,
    `SingularityLab.Geometry.Along,
    `SingularityLab.Geometry.AlongODE,
    `SingularityLab.Geometry.Frame,
    `SingularityLab.Analysis.ParamIntegral]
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
    ``SingularityLab.Geometry.dual_trace,
    ``SingularityLab.Analysis.lt_of_deriv2_pos]
  let coreAll : List Name := [``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv,
    ``SingularityLab.Geometry.C1Along,
    ``SingularityLab.Geometry.radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialDom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialU,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialW,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialP,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexForm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.curveEnergyC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timeVecC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.contDiffOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_local,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_const,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero,
    ``SingularityLab.Geometry.hasDerivAt_of_shift,
    ``SingularityLab.Geometry.vel_comp_const_add,
    ``SingularityLab.Geometry.phaseRead_congr_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.RadialBox,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_radialW,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.eventually_famC_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_radial_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialP_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_readings_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_box,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_gPU_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps,
    ``SingularityLab.Geometry.radialSecondVariation,
    ``SingularityLab.Geometry.cone_same_C2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_V_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps,
    ``SingularityLab.Geometry.timelikeSecondVariation]
  let ctlAll : List Name := [``SingularityLab.Geometry.HalfSpace.ev0_one,
    ``SingularityLab.Geometry.HalfSpace.lineH,
    ``SingularityLab.Geometry.HalfSpace.lineH_chart,
    ``SingularityLab.Geometry.HalfSpace.lineH_hasDerivAt,
    ``SingularityLab.Geometry.HalfSpace.lineH_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.vel_of_chart,
    ``SingularityLab.Geometry.HalfSpace.gA_SH,
    ``SingularityLab.Geometry.HalfSpace.rep_chart_SH,
    ``SingularityLab.Geometry.HalfSpace.riem_SH,
    ``SingularityLab.Geometry.HalfSpace.covDA_SH,
    ``SingularityLab.Geometry.HalfSpace.radialVar_H,
    ``SingularityLab.Geometry.HalfSpace.chart_radialVar_H,
    ``SingularityLab.Geometry.HalfSpace.hasDerivAt_slice_H,
    ``SingularityLab.Geometry.HalfSpace.pos_slice_H,
    ``SingularityLab.Geometry.HalfSpace.vel_slice_H,
    ``SingularityLab.Geometry.HalfSpace.gA_slice_H,
    ``SingularityLab.Geometry.HalfSpace.properTime_slice_H,
    ``SingularityLab.Geometry.negative_tangential,
    ``SingularityLab.Geometry.PlaneWave.rep_pwT,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_vPW,
    ``SingularityLab.Geometry.PlaneWave.gamT_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.gA_pw,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw,
    ``SingularityLab.Geometry.control_planeWave,
    ``SingularityLab.Geometry.TwoChart.physField_pt,
    ``SingularityLab.Geometry.TwoChart.gA_pt,
    ``SingularityLab.Geometry.TwoChart.covDA_fe1,
    ``SingularityLab.Geometry.TwoChart.riemA_fe1,
    ``SingularityLab.Geometry.TwoChart.indexDensity_fe1,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_pt,
    ``SingularityLab.Geometry.TwoChart.gA_fe1_vel,
    ``SingularityLab.Geometry.TwoChart.isFuture_gamma,
    ``SingularityLab.Geometry.TwoChart.physField_end,
    ``SingularityLab.Geometry.TwoChart.rep_eventually_fe1,
    ``SingularityLab.Geometry.TwoChart.c1Along_fe1,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Gp,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Gm,
    ``SingularityLab.Geometry.TwoChart.qTC,
    ``SingularityLab.Geometry.TwoChart.continuous_qTC,
    ``SingularityLab.Geometry.TwoChart.integral_qTC,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_fTC,
    ``SingularityLab.Geometry.control_twoChart,
    ``SingularityLab.Geometry.control_twoChartSharp,
    ``SingularityLab.Geometry.negative_endpointDrift]
  let specAll : List Name := [``SingularityLab.Geometry.SG23Spec.RadialFamilyProps,
    ``SingularityLab.Geometry.SG23Spec.RadialJacobiProps,
    ``SingularityLab.Geometry.SG23Spec.gPU,
    ``SingularityLab.Geometry.SG23Spec.gSecond,
    ``SingularityLab.Geometry.SG23Spec.EnergyProps,
    ``SingularityLab.Geometry.SG23Spec.ProperTimeProps,
    ``SingularityLab.Geometry.SG23Spec.RadialSecondVariation,
    ``SingularityLab.Geometry.SG23Spec.TimelikeSecondVariation,
    ``SingularityLab.Geometry.SG23Spec.vTC,
    ``SingularityLab.Geometry.SG23Spec.vSharp,
    ``SingularityLab.Geometry.SG23Spec.driftFam,
    ``SingularityLab.Geometry.SG23Spec.ControlTwoChart,
    ``SingularityLab.Geometry.SG23Spec.ControlTwoChartSharp,
    ``SingularityLab.Geometry.SG23Spec.NegativeEndpointDrift,
    ``SingularityLab.Geometry.SG23Spec.Spw,
    ``SingularityLab.Geometry.SG23Spec.vPW,
    ``SingularityLab.Geometry.SG23Spec.ControlPlaneWave,
    ``SingularityLab.Geometry.SG23Spec.vH,
    ``SingularityLab.Geometry.SG23Spec.NegativeTangential]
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
  -- (2) controls: never the old smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm,
  -- old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP; except the plane-wave control (one-way
  -- smooth→C² bridge over the frozen smooth plane wave permitted), they stay inside core + SG-17 …
  -- SG-22 layers + their targets (StrictC2, TwoChart, two-chart control modules, the frozen pointwise
  -- Minkowski form, the SG-22 half-space input) + reuse list, with no bridge and no ChartChange
  let ctlBannedMods : List Name := [`SingularityLab.Geometry.SecondVariation,
    `SingularityLab.Geometry.LengthVariation,
    `SingularityLab.Geometry.NonMaximal,
    `SingularityLab.Geometry.Conjugate,
    `SingularityLab.Geometry.ConjugateNonMax,
    `SingularityLab.Geometry.ConjugateNull,
    `SingularityLab.Geometry.NullNonMax,
    `SingularityLab.Geometry.Focal,
    `SingularityLab.Geometry.IndexForm,
    `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.GeodesicFamily,
    `SingularityLab.Geometry.GeodesicFamilyP,
    `SingularityLab.Geometry.ExpMap,
    `SingularityLab.Geometry.Jacobi,
    `SingularityLab.Geometry.AlongFrame,
    `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP,
    `SingularityLab.Analysis.FlowSmooth,
    `SingularityLab.Analysis.Nemytskii]
  let ctlBannedNonPWMods : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.C2AlongBridge,
    `SingularityLab.Geometry.C2Bridge]
  let pwAll : List Name := [``SingularityLab.Geometry.PlaneWave.rep_pwT,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_vPW,
    ``SingularityLab.Geometry.PlaneWave.gamT_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.gA_pw,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw,
    ``SingularityLab.Geometry.control_planeWave]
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
    `SingularityLab.Geometry.C2HalfNeg,
    `SingularityLab.Geometry.C2CompactCtl,
    `SingularityLab.Geometry.SG23CtlSpec,
    `SingularityLab.Geometry.C2RadialCtlHalf,
    `SingularityLab.Geometry.C2RadialCtlPW,
    `SingularityLab.Geometry.C2RadialCtlTwo]
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    let isPW := pwAll.contains r
    if !isPW && (ds.contains ``LorentzSpacetime || ds.contains ``LorentzMetric) then
      throwError m!"SG-DEP FAIL: control constant {r} reaches the smooth layer"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBannedMods.contains m || (!isPW && ctlBannedNonPWMods.contains m) then
            throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
          if reuseMods.contains m && !isPW then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: control constant {r} reaches non-reuse frozen {n} from {m}"
          let ok := isPW || coreAllowedMods.contains m || reuseMods.contains m || ctlExtraMods.contains m
          unless ok do throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: control constant {r} reaches audit-local {n}"
  -- (3) no SG-23 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.contDiffOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_local,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_const,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero,
    ``SingularityLab.Geometry.hasDerivAt_of_shift,
    ``SingularityLab.Geometry.vel_comp_const_add,
    ``SingularityLab.Geometry.phaseRead_congr_fun,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rep_radialW,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.eventually_famC_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_radial_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialP_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_readings_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_box,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_slice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_gPU_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps,
    ``SingularityLab.Geometry.radialSecondVariation,
    ``SingularityLab.Geometry.cone_same_C2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_V_vel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps,
    ``SingularityLab.Geometry.timelikeSecondVariation,
    ``SingularityLab.Geometry.HalfSpace.ev0_one,
    ``SingularityLab.Geometry.HalfSpace.lineH_chart,
    ``SingularityLab.Geometry.HalfSpace.lineH_hasDerivAt,
    ``SingularityLab.Geometry.HalfSpace.lineH_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.vel_of_chart,
    ``SingularityLab.Geometry.HalfSpace.gA_SH,
    ``SingularityLab.Geometry.HalfSpace.rep_chart_SH,
    ``SingularityLab.Geometry.HalfSpace.riem_SH,
    ``SingularityLab.Geometry.HalfSpace.covDA_SH,
    ``SingularityLab.Geometry.HalfSpace.radialVar_H,
    ``SingularityLab.Geometry.HalfSpace.chart_radialVar_H,
    ``SingularityLab.Geometry.HalfSpace.hasDerivAt_slice_H,
    ``SingularityLab.Geometry.HalfSpace.pos_slice_H,
    ``SingularityLab.Geometry.HalfSpace.vel_slice_H,
    ``SingularityLab.Geometry.HalfSpace.gA_slice_H,
    ``SingularityLab.Geometry.HalfSpace.properTime_slice_H,
    ``SingularityLab.Geometry.negative_tangential,
    ``SingularityLab.Geometry.PlaneWave.rep_pwT,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_vPW,
    ``SingularityLab.Geometry.PlaneWave.gamT_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.gA_pw,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw,
    ``SingularityLab.Geometry.control_planeWave,
    ``SingularityLab.Geometry.TwoChart.physField_pt,
    ``SingularityLab.Geometry.TwoChart.gA_pt,
    ``SingularityLab.Geometry.TwoChart.covDA_fe1,
    ``SingularityLab.Geometry.TwoChart.riemA_fe1,
    ``SingularityLab.Geometry.TwoChart.indexDensity_fe1,
    ``SingularityLab.Geometry.TwoChart.vel_gamma_pt,
    ``SingularityLab.Geometry.TwoChart.gA_fe1_vel,
    ``SingularityLab.Geometry.TwoChart.isFuture_gamma,
    ``SingularityLab.Geometry.TwoChart.physField_end,
    ``SingularityLab.Geometry.TwoChart.rep_eventually_fe1,
    ``SingularityLab.Geometry.TwoChart.c1Along_fe1,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Gp,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_Gm,
    ``SingularityLab.Geometry.TwoChart.continuous_qTC,
    ``SingularityLab.Geometry.TwoChart.integral_qTC,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_fTC,
    ``SingularityLab.Geometry.control_twoChart,
    ``SingularityLab.Geometry.control_twoChartSharp,
    ``SingularityLab.Geometry.negative_endpointDrift]
  for r in [``SingularityLab.Geometry.C1Along,
    ``SingularityLab.Geometry.radialZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialDom,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialU,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialW,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialP,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexForm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.curveEnergyC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timeVecC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.RadialBox,
    ``SingularityLab.Geometry.HalfSpace.lineH,
    ``SingularityLab.Geometry.TwoChart.qTC] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the general SG-23 roots really call the tube lemma, SG-22 LocRep.variation,
  -- the actual metric compatibility, Γ symmetry, curvature pair symmetry, the s-only integral tool,
  -- the chart dictionary and lt_of_deriv2_pos; the controls call the general SG-23 roots
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.radialSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform),
    (``SingularityLab.Geometry.radialSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps),
    (``SingularityLab.Geometry.radialSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps),
    (``SingularityLab.Geometry.radialSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps),
    (``SingularityLab.Geometry.radialSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps, ``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_gPU_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at, ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radialZeta),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform, ``generalized_tube_lemma),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_local),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_local, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialP_zero, ``SingularityLab.Geometry.LorentzMetricC2.Γ_symm),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero, ``SingularityLab.Geometry.LorentzMetricC2.riem_pair),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec),
    (``SingularityLab.Geometry.timelikeSecondVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps),
    (``SingularityLab.Geometry.timelikeSecondVariation, ``SingularityLab.Analysis.lt_of_deriv2_pos),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps, ``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube, ``generalized_tube_lemma),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart, ``SingularityLab.Geometry.cone_same_C2),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart, ``SingularityLab.Geometry.LorentzSpacetimeC2.timeField_compat),
    (``SingularityLab.Geometry.control_planeWave, ``SingularityLab.Geometry.timelikeSecondVariation),
    (``SingularityLab.Geometry.control_twoChart, ``SingularityLab.Geometry.timelikeSecondVariation),
    (``SingularityLab.Geometry.control_twoChart, ``SingularityLab.Geometry.TwoChart.integral_qTC),
    (``SingularityLab.Geometry.control_twoChartSharp, ``SingularityLab.Geometry.radialSecondVariation),
    (``SingularityLab.Geometry.control_twoChartSharp, ``not_differentiableAt_abs_zero),
    (``SingularityLab.Geometry.negative_tangential, ``SingularityLab.Geometry.HalfSpace.radialVar_H),
    (``SingularityLab.Geometry.HalfSpace.radialVar_H, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec),
    (``SingularityLab.Geometry.negative_endpointDrift, ``SingularityLab.Geometry.TwoChart.famT_isGeodesic),
    (``SingularityLab.Geometry.PlaneWave.riemA_pw, ``SingularityLab.Geometry.PlaneWave.riem_eq),
    (``SingularityLab.Geometry.PlaneWave.covDA_vPW, ``SingularityLab.Geometry.PlaneWave.Γ_axis)]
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
  logInfo m!"SG-DEP PASS: SG-23 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-22 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 20 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-23 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg23_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField,
    ``SG23Spec.RadialFamilyProps, ``SG23Spec.RadialJacobiProps, ``SG23Spec.EnergyProps,
    ``SG23Spec.ProperTimeProps, ``SG22Spec.FamilyProps, ``LorentzSpacetimeC2.LocRep,
    ``LorentzSpacetimeC2.famC, ``LorentzSpacetimeC2.radialVar, ``LorentzSpacetimeC2.radialDom,
    ``LorentzSpacetimeC2.energyDensity, ``LorentzSpacetimeC2.properTimeC2,
    ``LorentzSpacetimeC2.indexForm, ``LorentzSpacetimeC2.IsJacobiAlong]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the two general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets)
  let targets : List (Name × Name) := [(``SG23Spec.RadialSecondVariation, ``radialSecondVariation),
    (``SG23Spec.TimelikeSecondVariation, ``timelikeSecondVariation)]
  let ex : List Name := [``SingularityLab.Geometry.control_twoChart,
    ``SingularityLab.Geometry.control_twoChartSharp,
    ``SingularityLab.Geometry.control_planeWave,
    ``SingularityLab.Geometry.negative_endpointDrift,
    ``SingularityLab.Geometry.negative_tangential]
  let mut nBind := 0
  let mut nC1 := 0
  for (tgt, thm) in targets do
    let some ci := env.find? tgt | throwError m!"SG-REG-INPUT FAIL: missing {tgt}"
    let some v := ci.value? | throwError m!"SG-REG-INPUT FAIL: {tgt} is not a definition"
    let some ct := env.find? thm | throwError m!"SG-REG-INPUT FAIL: missing {thm}"
    let okT ← liftTermElabM <| forallTelescope ct.type fun _ b => pure (b.getAppFn.constName? == some tgt)
    unless okT do
      throwError m!"SG-REG-INPUT FAIL: {thm} does not have the C1 target type {tgt}"
    let (ls, nb, nc) ← liftTermElabM <| lambdaTelescope v fun ps pbody => do
      unless ps.size > 0 && (← inferType ps[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {tgt} does not quantify over the model space first"
      forallTelescope pbody fun xs body => do
        let mut out : Array String := #[]
        let mut nc := 0
        for x in xs do
          let t ← inferType x
          let cs := t.getUsedConstants
          for c in cs do
            if smoothPre.any (·.isPrefixOf c) then
              throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} mentions {c}"
            if bannedBinder.contains c then
              throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} mentions {c}"
          let hd := t.getAppFn.constName?.getD .anonymous
          let mut cls := "data"
          if t.isSort then cls := "type"
          else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
          else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
            cls := "given space-time geodesic (data, not existence)"
          else if hd == ``C1Along then
            cls := "C1Along: fixed preferred-chart representative C¹ (the only field regularity)"
            nc := nc + 1
          else if hd == ``LorentzSpacetimeC2.IsFutureVecC2 then cls := "future direction of γ' (data)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (unit speed / zero endpoints / orthogonality)"
          if regFamily.contains hd then
            throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} is a regularity premise"
          out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
        for c in body.getUsedConstants do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {tgt} conclusion mentions {c}"
        return (out, xs.size, nc)
    nBind := nBind + nb
    nC1 := nC1 + nc
    logInfo m!"[reg-input] target {tgt} (closed by {thm})\n{"\n".intercalate ls.toList}"
  -- the only field regularity, C1Along, is order 1 in a fixed chart (printed for the record)
  let some c1 := env.find? ``C1Along | throwError "SG-REG-INPUT FAIL: missing C1Along"
  logInfo m!"[reg-input] C1Along := {← liftTermElabM <| ppExpr c1.value!}"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    logInfo m!"[reg-input] control {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-23 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 or SG-23 property-block / LocRep / famC / radial-family / Jacobi / energy / proper-time premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {nC1} C1Along binders"

#sg_audit

#sg23_dep_check

#sg23_regularity_inputs

#print axioms SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv
#print axioms SingularityLab.Geometry.C1Along
#print axioms SingularityLab.Geometry.radialZeta
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialVar
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialDom
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialU
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialW
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialP
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexForm
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.curveEnergyC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.timeVecC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.contDiffOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.famC_radialZeta
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_radialZeta
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_local
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_const
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero
#print axioms SingularityLab.Geometry.hasDerivAt_of_shift
#print axioms SingularityLab.Geometry.vel_comp_const_add
#print axioms SingularityLab.Geometry.phaseRead_congr_fun
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.RadialBox
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rep_radialW
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.eventually_famC_eq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_radial_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialP_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_readings_continuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_comm
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_box
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_slice
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.integral_gPU_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.energyProps
#print axioms SingularityLab.Geometry.radialSecondVariation
#print axioms SingularityLab.Geometry.cone_same_C2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_V_vel
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.future_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps
#print axioms SingularityLab.Geometry.timelikeSecondVariation
#print axioms SingularityLab.Geometry.HalfSpace.ev0_one
#print axioms SingularityLab.Geometry.HalfSpace.lineH
#print axioms SingularityLab.Geometry.HalfSpace.lineH_chart
#print axioms SingularityLab.Geometry.HalfSpace.lineH_hasDerivAt
#print axioms SingularityLab.Geometry.HalfSpace.lineH_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.HalfSpace.vel_of_chart
#print axioms SingularityLab.Geometry.HalfSpace.gA_SH
#print axioms SingularityLab.Geometry.HalfSpace.rep_chart_SH
#print axioms SingularityLab.Geometry.HalfSpace.riem_SH
#print axioms SingularityLab.Geometry.HalfSpace.covDA_SH
#print axioms SingularityLab.Geometry.HalfSpace.radialVar_H
#print axioms SingularityLab.Geometry.HalfSpace.chart_radialVar_H
#print axioms SingularityLab.Geometry.HalfSpace.hasDerivAt_slice_H
#print axioms SingularityLab.Geometry.HalfSpace.pos_slice_H
#print axioms SingularityLab.Geometry.HalfSpace.vel_slice_H
#print axioms SingularityLab.Geometry.HalfSpace.gA_slice_H
#print axioms SingularityLab.Geometry.HalfSpace.properTime_slice_H
#print axioms SingularityLab.Geometry.negative_tangential
#print axioms SingularityLab.Geometry.PlaneWave.rep_pwT
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_vPW
#print axioms SingularityLab.Geometry.PlaneWave.gamT_geo_pw
#print axioms SingularityLab.Geometry.PlaneWave.gA_pw
#print axioms SingularityLab.Geometry.PlaneWave.covDA_vPW
#print axioms SingularityLab.Geometry.PlaneWave.riemA_pw
#print axioms SingularityLab.Geometry.control_planeWave
#print axioms SingularityLab.Geometry.TwoChart.physField_pt
#print axioms SingularityLab.Geometry.TwoChart.gA_pt
#print axioms SingularityLab.Geometry.TwoChart.covDA_fe1
#print axioms SingularityLab.Geometry.TwoChart.riemA_fe1
#print axioms SingularityLab.Geometry.TwoChart.indexDensity_fe1
#print axioms SingularityLab.Geometry.TwoChart.vel_gamma_pt
#print axioms SingularityLab.Geometry.TwoChart.gA_fe1_vel
#print axioms SingularityLab.Geometry.TwoChart.isFuture_gamma
#print axioms SingularityLab.Geometry.TwoChart.physField_end
#print axioms SingularityLab.Geometry.TwoChart.rep_eventually_fe1
#print axioms SingularityLab.Geometry.TwoChart.c1Along_fe1
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_Gp
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_Gm
#print axioms SingularityLab.Geometry.TwoChart.qTC
#print axioms SingularityLab.Geometry.TwoChart.continuous_qTC
#print axioms SingularityLab.Geometry.TwoChart.integral_qTC
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_fTC
#print axioms SingularityLab.Geometry.control_twoChart
#print axioms SingularityLab.Geometry.control_twoChartSharp
#print axioms SingularityLab.Geometry.negative_endpointDrift
#print axioms SingularityLab.Geometry.SG23Spec.RadialFamilyProps
#print axioms SingularityLab.Geometry.SG23Spec.RadialJacobiProps
#print axioms SingularityLab.Geometry.SG23Spec.gPU
#print axioms SingularityLab.Geometry.SG23Spec.gSecond
#print axioms SingularityLab.Geometry.SG23Spec.EnergyProps
#print axioms SingularityLab.Geometry.SG23Spec.ProperTimeProps
#print axioms SingularityLab.Geometry.SG23Spec.RadialSecondVariation
#print axioms SingularityLab.Geometry.SG23Spec.TimelikeSecondVariation
#print axioms SingularityLab.Geometry.SG23Spec.vTC
#print axioms SingularityLab.Geometry.SG23Spec.vSharp
#print axioms SingularityLab.Geometry.SG23Spec.driftFam
#print axioms SingularityLab.Geometry.SG23Spec.ControlTwoChart
#print axioms SingularityLab.Geometry.SG23Spec.ControlTwoChartSharp
#print axioms SingularityLab.Geometry.SG23Spec.NegativeEndpointDrift
#print axioms SingularityLab.Geometry.SG23Spec.Spw
#print axioms SingularityLab.Geometry.SG23Spec.vPW
#print axioms SingularityLab.Geometry.SG23Spec.ControlPlaneWave
#print axioms SingularityLab.Geometry.SG23Spec.vH
#print axioms SingularityLab.Geometry.SG23Spec.NegativeTangential


#print SingularityLab.Geometry.C1Along
#print SingularityLab.Geometry.radialZeta
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialVar
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialDom
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialU
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialW
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialP
#print SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity
#print SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity
#print SingularityLab.Geometry.LorentzSpacetimeC2.indexForm
#print SingularityLab.Geometry.LorentzSpacetimeC2.curveEnergyC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.timeVecC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On
#print SingularityLab.Geometry.LorentzSpacetimeC2.RadialBox
#print SingularityLab.Geometry.HalfSpace.lineH
#print SingularityLab.Geometry.TwoChart.qTC
#print SingularityLab.Geometry.SG23Spec.RadialFamilyProps
#print SingularityLab.Geometry.SG23Spec.RadialJacobiProps
#print SingularityLab.Geometry.SG23Spec.gPU
#print SingularityLab.Geometry.SG23Spec.gSecond
#print SingularityLab.Geometry.SG23Spec.EnergyProps
#print SingularityLab.Geometry.SG23Spec.ProperTimeProps
#print SingularityLab.Geometry.SG23Spec.RadialSecondVariation
#print SingularityLab.Geometry.SG23Spec.TimelikeSecondVariation
#print SingularityLab.Geometry.SG23Spec.vTC
#print SingularityLab.Geometry.SG23Spec.vSharp
#print SingularityLab.Geometry.SG23Spec.driftFam
#print SingularityLab.Geometry.SG23Spec.ControlTwoChart
#print SingularityLab.Geometry.SG23Spec.ControlTwoChartSharp
#print SingularityLab.Geometry.SG23Spec.NegativeEndpointDrift
#print SingularityLab.Geometry.SG23Spec.Spw
#print SingularityLab.Geometry.SG23Spec.vPW
#print SingularityLab.Geometry.SG23Spec.ControlPlaneWave
#print SingularityLab.Geometry.SG23Spec.vH
#print SingularityLab.Geometry.SG23Spec.NegativeTangential

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.radialSecondVariation
set_option pp.all true in
#check @SingularityLab.Geometry.timelikeSecondVariation
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.energyProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.famC_radialZeta
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_radialZeta
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_local
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialP_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_readings_continuousAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_box
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.integral_gPU_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.future_tube
set_option pp.all true in
#check @SingularityLab.Geometry.cone_same_C2
set_option pp.all true in
#check @SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv
set_option pp.all true in
#check @SingularityLab.Geometry.control_twoChart
set_option pp.all true in
#check @SingularityLab.Geometry.control_twoChartSharp
set_option pp.all true in
#check @SingularityLab.Geometry.control_planeWave
set_option pp.all true in
#check @SingularityLab.Geometry.negative_endpointDrift
set_option pp.all true in
#check @SingularityLab.Geometry.negative_tangential
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.indexDensity_fe1
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.integral_qTC
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.covDA_fe1
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.riemA_fe1
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.covDA_vPW
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.riemA_pw
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.gamT_geo_pw
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.radialVar_H
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.properTime_slice_H

#sg_audit_local
