import SingularityLab

/-!
# SG-26 audit (whole library: SG-01 … SG-26 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg26_dep_check` — dependency layering for the nine SG-26 modules:
   * the **core** (`C2ExpDefs`, `C2ExpDomain`, `C2ExpLog`, `C2ExpRadial`) reaches neither the smooth
     `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie in the
     Lorentz/Koszul algebra, the SG-17 … SG-25 `C²` layers, the C1 files `SG22Spec` … `SG26Spec`,
     the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/
     `ParamIntegral` modules — only the listed metric-independent tools (the old smooth exponential
     map, normal neighbourhood, second/length variation, non-maximality and conjugate modules are
     never reached);
   * the **controls** (`C2ExpCtlHalf`, `C2ExpCtlTwo`, `C2ExpCtlPW`) never reach the old smooth
     SecondVariation/LengthVariation/NonMaximal/Conjugate/ConjugateNull/NullNonMax/IndexForm/Jacobi/
     AlongFrame/flow/exp/HP modules; only the plane-wave control uses the one-way smooth→`C²` bridge;
   * no SG-26 post-C1 production theorem is stored in an input construction or a C1
     target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the main root calls the log/domain/zero/radial/Gauss blocks; the log calls
     Mathlib’s C¹ inverse function theorem on the actual `endPair`; the tube calls SG-22
     `locRep_along` along the actual constant geodesic and the compact tube lemma; the zero section
     calls the actual first variation and linearized spray; the radial block calls the actual affine
     rescaling; Gauss calls the SG-22 actual variation and the SG-24 pairing lemma; the controls call
     the general roots.
3. `#sg26_regularity_inputs` — premise input audit of the seven general C1 targets.
4. `#print axioms` of every SG-26 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = a687b00 (`SG26Spec.lean`, `SG26CtlSpec.lean`, `C2ExpDefs.lean`, before any main proof) and
   are closed by `audit/SG26Expected.lean`.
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
elab "#sg26_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2ExpDefs,
    `SingularityLab.Geometry.C2ExpDomain,
    `SingularityLab.Geometry.C2ExpLog,
    `SingularityLab.Geometry.C2ExpRadial,
    `SingularityLab.Geometry.C2ExpCtlHalf,
    `SingularityLab.Geometry.C2ExpCtlTwo,
    `SingularityLab.Geometry.C2ExpCtlPW,
    `SingularityLab.Geometry.SG26Spec,
    `SingularityLab.Geometry.SG26CtlSpec]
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
  -- (1) the general SG-26 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file (SG26Spec, C2ExpDefs) and core, the matrix-ODE vocabulary, and --
  -- from the frozen modules
  -- `Spacetime`/`Along`/`AlongODE`/`Frame`/
  -- `ParamIntegral` -- ONLY the listed metric-independent tools (never the smooth LorentzMetric /
  -- LorentzSpacetime, smooth conjugacy/non-maximality/variation, flow, Nemytskii or exp layers)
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
    `SingularityLab.Geometry.C2ConjDefs,
    `SingularityLab.Geometry.SG24Spec,
    `SingularityLab.Geometry.C2ConjAlong,
    `SingularityLab.Geometry.C2ConjIndex,
    `SingularityLab.Geometry.C2ConjFree,
    `SingularityLab.Geometry.C2ConjMain,
    `SingularityLab.Geometry.C2NullDefs,
    `SingularityLab.Geometry.SG25Spec,
    `SingularityLab.Geometry.C2NullFamily,
    `SingularityLab.Geometry.C2NullPeano,
    `SingularityLab.Geometry.C2NullCorr,
    `SingularityLab.Geometry.C2NullScreen,
    `SingularityLab.Geometry.C2NullMain,
    `SingularityLab.Geometry.C2ExpDefs,
    `SingularityLab.Geometry.SG26Spec,
    `SingularityLab.Geometry.C2ExpDomain,
    `SingularityLab.Geometry.C2ExpLog,
    `SingularityLab.Geometry.C2ExpRadial,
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
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.expCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expPoint,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRead,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.endPair,
    ``SingularityLab.Geometry.LorentzMetricC2.hasFDerivAt_geodesicField_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_const_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_init,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.Ioo_half_subset,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expCommonDomain,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expZeroSection,
    ``SingularityLab.Geometry.prod_fst_equiv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expTwoPointLog,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_mul_reparam,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRadial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expGauss,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange]
  let ctlAll : List Name := [``SingularityLab.Geometry.HalfSpace.chart_affine,
    ``SingularityLab.Geometry.HalfSpace.line_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.controlHalfExp,
    ``SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain,
    ``SingularityLab.Geometry.TwoChart.gamma_mul_geo,
    ``SingularityLab.Geometry.TwoChart.famC_eMinus_axis,
    ``SingularityLab.Geometry.TwoChart.famC_ePlus_axis,
    ``SingularityLab.Geometry.TwoChart.norm_smul_ev_le,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartExp,
    ``SingularityLab.Geometry.PlaneWave.gamNpi,
    ``SingularityLab.Geometry.PlaneWave.gamNpi_geo,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.vel_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.jPWpi_jacobi,
    ``SingularityLab.Geometry.PlaneWave.controlPWExpKernel]
  let specAll : List Name := [``SingularityLab.Geometry.SG26Spec.ExpDomainProps,
    ``SingularityLab.Geometry.SG26Spec.ExpZeroProps,
    ``SingularityLab.Geometry.SG26Spec.ExpLogProps,
    ``SingularityLab.Geometry.SG26Spec.ExpRadialProps,
    ``SingularityLab.Geometry.SG26Spec.ExpGaussProps,
    ``SingularityLab.Geometry.SG26Spec.ExpCommonDomain,
    ``SingularityLab.Geometry.SG26Spec.ExpZeroSection,
    ``SingularityLab.Geometry.SG26Spec.ExpTwoPointLog,
    ``SingularityLab.Geometry.SG26Spec.ExpRadial,
    ``SingularityLab.Geometry.SG26Spec.ExpGauss,
    ``SingularityLab.Geometry.SG26Spec.UniformLocalExp,
    ``SingularityLab.Geometry.SG26Spec.ExpChartChange,
    ``SingularityLab.Geometry.SG26Spec.ControlHalfExp,
    ``SingularityLab.Geometry.SG26Spec.NegativeHalfExpDomain,
    ``SingularityLab.Geometry.SG26Spec.ControlTwoChartExp,
    ``SingularityLab.Geometry.SG26Spec.jPWpi,
    ``SingularityLab.Geometry.SG26Spec.ControlPWExpKernel]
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
  -- (2) controls: never the old smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/
  -- ConjugateNull/NullNonMax/IndexForm, old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP;
  -- except the plane-wave controls (one-way smooth→C² bridge over the frozen smooth plane wave
  -- permitted), they stay inside core + SG-17 … SG-24 layers + their targets (StrictC2, TwoChart,
  -- two-chart control modules, the frozen pointwise Minkowski form, the SG-22 half-space input, the
  -- SG-23/SG-24 controls) + reuse list, with no bridge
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
  let pwAll : List Name := [``SingularityLab.Geometry.PlaneWave.gamNpi,
    ``SingularityLab.Geometry.PlaneWave.gamNpi_geo,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.vel_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.jPWpi_jacobi,
    ``SingularityLab.Geometry.PlaneWave.controlPWExpKernel]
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
    `SingularityLab.Geometry.C2RadialCtlTwo,
    `SingularityLab.Geometry.SG24CtlSpec,
    `SingularityLab.Geometry.C2ConjCtlHalf,
    `SingularityLab.Geometry.SG25CtlSpec,
    `SingularityLab.Geometry.SG26CtlSpec,
    `SingularityLab.Geometry.C2ExpCtlHalf,
    `SingularityLab.Geometry.C2ExpCtlTwo,
    `SingularityLab.Geometry.C2ExpCtlPW]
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
  -- (3) no SG-26 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.hasFDerivAt_geodesicField_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_const_curve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_init,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.Ioo_half_subset,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expCommonDomain,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expZeroSection,
    ``SingularityLab.Geometry.prod_fst_equiv,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expTwoPointLog,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_mul_reparam,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRadial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expGauss,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange,
    ``SingularityLab.Geometry.HalfSpace.chart_affine,
    ``SingularityLab.Geometry.HalfSpace.line_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.HalfSpace.controlHalfExp,
    ``SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain,
    ``SingularityLab.Geometry.TwoChart.gamma_mul_geo,
    ``SingularityLab.Geometry.TwoChart.famC_eMinus_axis,
    ``SingularityLab.Geometry.TwoChart.famC_ePlus_axis,
    ``SingularityLab.Geometry.TwoChart.norm_smul_ev_le,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartExp,
    ``SingularityLab.Geometry.PlaneWave.gamNpi_geo,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.vel_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamNpi,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPWpi,
    ``SingularityLab.Geometry.PlaneWave.jPWpi_jacobi,
    ``SingularityLab.Geometry.PlaneWave.controlPWExpKernel]
  for r in [``SingularityLab.Geometry.LorentzSpacetimeC2.expCurve,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expPoint,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRead,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.endPair,
    ``SingularityLab.Geometry.PlaneWave.gamNpi] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the SG-26 main root really calls the log, domain, zero-section, radial and
  -- Gauss blocks; the log calls Mathlib's C¹ inverse function theorem (strict-derivative local
  -- homeomorphism, contDiffAt_symm, hasFDerivAt_symm, openness of invertible maps) on the actual
  -- endPair; the tube calls SG-22 locRep_along along the actual constant geodesic and the compact tube
  -- lemma; the zero section calls the actual first variation and the actual linearized spray; the
  -- radial block calls the SG-26 actual affine rescaling and SG-19 maximal uniqueness; Gauss calls the
  -- SG-22 actual variation and the SG-24 actual pairing lemma; the controls call the general roots
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``HasStrictFDerivAt.toOpenPartialHomeomorph),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``OpenPartialHomeomorph.contDiffAt_symm),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``OpenPartialHomeomorph.hasFDerivAt_symm),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``ContinuousLinearEquiv.isOpen),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_log, ``SingularityLab.Geometry.prod_fst_equiv),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball, ``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_const),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube, ``IsCompact.eventually_forall_of_forall_eventually),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_init),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube, ``SingularityLab.Geometry.LorentzMetricC2.hasFDerivAt_geodesicField_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero, ``SingularityLab.Geometry.LorentzSpacetimeC2.isSpacetimeGeodesic_const),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial, ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial, ``SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul, ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_mul),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange, ``SingularityLab.Geometry.trD_comp),
    (``SingularityLab.Geometry.HalfSpace.controlHalfExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp),
    (``SingularityLab.Geometry.HalfSpace.controlHalfExp, ``SingularityLab.Geometry.HalfSpace.chart_affine),
    (``SingularityLab.Geometry.HalfSpace.controlHalfExp, ``SingularityLab.Geometry.HalfSpace.line_isSpacetimeGeodesic),
    (``SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain, ``SingularityLab.Geometry.HalfSpace.chart_affine),
    (``SingularityLab.Geometry.TwoChart.controlTwoChartExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp),
    (``SingularityLab.Geometry.TwoChart.controlTwoChartExp, ``SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange),
    (``SingularityLab.Geometry.TwoChart.famC_eMinus_axis, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along),
    (``SingularityLab.Geometry.TwoChart.famC_ePlus_axis, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along),
    (``SingularityLab.Geometry.TwoChart.gamma_mul_geo, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul),
    (``SingularityLab.Geometry.PlaneWave.controlPWExpKernel, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along),
    (``SingularityLab.Geometry.PlaneWave.controlPWExpKernel, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation),
    (``SingularityLab.Geometry.PlaneWave.controlPWExpKernel, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq),
    (``SingularityLab.Geometry.PlaneWave.controlPWExpKernel, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn),
    (``SingularityLab.Geometry.PlaneWave.controlPWExpKernel, ``SingularityLab.Geometry.PlaneWave.jPWpi_jacobi),
    (``SingularityLab.Geometry.PlaneWave.gamNpi_geo, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul)]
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
  logInfo m!"SG-DEP PASS: SG-26 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 5 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-26 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg26_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.indexBilin, ``SG24Spec.ProperTimeFreeProps,
    ``SG24Spec.SpliceProps, ``SG24Spec.PiecewiseLongerProps, ``conjEps, ``conjCorrector,
    ``conjBump, ``SG25Spec.AuxFamilyProps, ``SG25Spec.AuxEnergyProps, ``SG25Spec.CorrFamilyProps,
    ``SG25Spec.NullCorrectionProps, ``SG25Spec.NullConnectionProps, ``auxField, ``corrField,
    ``LorentzSpacetimeC2.corrVar, ``LorentzSpacetimeC2.corrSlice, ``LorentzSpacetimeC2.corrEnergy,
    ``LorentzSpacetimeC2.corrDensity, ``LorentzSpacetimeC2.auxVar, ``LorentzSpacetimeC2.auxEnergy,
    ``LorentzSpacetimeC2.corrSlope, ``LorentzSpacetimeC2.corrPrim, ``LorentzSpacetimeC2.corrH0,
    ``LorentzSpacetimeC2.corrH1, ``LorentzSpacetimeC2.corrH2, ``LorentzSpacetimeC2.corrZ0,
    ``LorentzSpacetimeC2.corrZ1, ``LorentzSpacetimeC2.corrZ2, ``LorentzSpacetimeC2.expCurve,
    ``LorentzSpacetimeC2.expPoint, ``LorentzSpacetimeC2.expRead, ``LorentzSpacetimeC2.endPair,
    ``SG26Spec.ExpDomainProps, ``SG26Spec.ExpZeroProps, ``SG26Spec.ExpLogProps,
    ``SG26Spec.ExpRadialProps, ``SG26Spec.ExpGaussProps, ``ContinuousLinearEquiv, ``fderiv]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, exp-regularity or causal input may occur among the binders.
  let targets : List (Name × Name) := [
    (``SG26Spec.UniformLocalExp, ``LorentzSpacetimeC2.uniformLocalExp),
    (``SG26Spec.ExpCommonDomain, ``LorentzSpacetimeC2.expCommonDomain),
    (``SG26Spec.ExpZeroSection, ``LorentzSpacetimeC2.expZeroSection),
    (``SG26Spec.ExpTwoPointLog, ``LorentzSpacetimeC2.expTwoPointLog),
    (``SG26Spec.ExpRadial, ``LorentzSpacetimeC2.expRadial),
    (``SG26Spec.ExpGauss, ``LorentzSpacetimeC2.expGauss),
    (``SG26Spec.ExpChartChange, ``LorentzSpacetimeC2.expChartChange)]
  let ex : List Name := [``SingularityLab.Geometry.HalfSpace.controlHalfExp,
    ``SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartExp,
    ``SingularityLab.Geometry.PlaneWave.controlPWExpKernel]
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
          else if hd == ``OpenPartialHomeomorph then cls := "an arbitrary chart (data)"
          else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
            cls := "given space-time geodesic (data, not existence)"
          else if hd == ``C1Along then
            cls := "C1Along: fixed preferred-chart representative C¹ (the only field regularity)"
            nc := nc + 1
          else if hd == ``LorentzSpacetimeC2.IsFutureVecC2 then cls := "future direction of γ' (data)"
          else if hd == ``LorentzSpacetimeC2.IsConjugateAlong then
            cls := "C² point-point conjugacy (pure geometric input definition)"
          else if hd == ``LorentzSpacetimeC2.IsJacobiAlong then
            cls := "actual C² Jacobi field (conjugate witness data)"
          else if hd == ``LorentzSpacetimeC2.IsParallelAlong then
            cls := "actual parallel field (construction data)"
          else if hd == ``Ne then cls := "nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity"
          else if hd == ``LE.le then cls := "order of the parameters (degenerate first piece allowed)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints / negative actual total index (§4 input)"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))"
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
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-26 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-26 property-block / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the binders are only the chart, its atlas membership, the point and its source membership (chart coordination: the two charts, their atlas membership, the data and the overlap membership `e.symm x ∈ e'.source`); {nC1} C1Along binders"

#sg_audit

#sg26_dep_check

#sg26_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expCurve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expPoint
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expRead
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.endPair
#print axioms SingularityLab.Geometry.LorentzMetricC2.hasFDerivAt_geodesicField_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_const_curve
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_init
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.Ioo_half_subset
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expCommonDomain
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expZeroSection
#print axioms SingularityLab.Geometry.prod_fst_equiv
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_log
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expTwoPointLog
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_mul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_mul_reparam
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expRadial
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expGauss
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange
#print axioms SingularityLab.Geometry.HalfSpace.chart_affine
#print axioms SingularityLab.Geometry.HalfSpace.line_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.HalfSpace.controlHalfExp
#print axioms SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain
#print axioms SingularityLab.Geometry.TwoChart.gamma_mul_geo
#print axioms SingularityLab.Geometry.TwoChart.famC_eMinus_axis
#print axioms SingularityLab.Geometry.TwoChart.famC_ePlus_axis
#print axioms SingularityLab.Geometry.TwoChart.norm_smul_ev_le
#print axioms SingularityLab.Geometry.TwoChart.controlTwoChartExp
#print axioms SingularityLab.Geometry.PlaneWave.gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.gamNpi_geo
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.vel_gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.covDA_gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.alongDiffAt_gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.riemA_gamNpi
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_jPWpi
#print axioms SingularityLab.Geometry.PlaneWave.covDA_jPWpi
#print axioms SingularityLab.Geometry.PlaneWave.jPWpi_jacobi
#print axioms SingularityLab.Geometry.PlaneWave.controlPWExpKernel
#print axioms SingularityLab.Geometry.SG26Spec.ExpDomainProps
#print axioms SingularityLab.Geometry.SG26Spec.ExpZeroProps
#print axioms SingularityLab.Geometry.SG26Spec.ExpLogProps
#print axioms SingularityLab.Geometry.SG26Spec.ExpRadialProps
#print axioms SingularityLab.Geometry.SG26Spec.ExpGaussProps
#print axioms SingularityLab.Geometry.SG26Spec.ExpCommonDomain
#print axioms SingularityLab.Geometry.SG26Spec.ExpZeroSection
#print axioms SingularityLab.Geometry.SG26Spec.ExpTwoPointLog
#print axioms SingularityLab.Geometry.SG26Spec.ExpRadial
#print axioms SingularityLab.Geometry.SG26Spec.ExpGauss
#print axioms SingularityLab.Geometry.SG26Spec.UniformLocalExp
#print axioms SingularityLab.Geometry.SG26Spec.ExpChartChange
#print axioms SingularityLab.Geometry.SG26Spec.ControlHalfExp
#print axioms SingularityLab.Geometry.SG26Spec.NegativeHalfExpDomain
#print axioms SingularityLab.Geometry.SG26Spec.ControlTwoChartExp
#print axioms SingularityLab.Geometry.SG26Spec.jPWpi
#print axioms SingularityLab.Geometry.SG26Spec.ControlPWExpKernel


#print SingularityLab.Geometry.LorentzSpacetimeC2.expCurve
#print SingularityLab.Geometry.LorentzSpacetimeC2.expPoint
#print SingularityLab.Geometry.LorentzSpacetimeC2.expRead
#print SingularityLab.Geometry.LorentzSpacetimeC2.endPair
#print SingularityLab.Geometry.PlaneWave.gamNpi
#print SingularityLab.Geometry.SG26Spec.ExpDomainProps
#print SingularityLab.Geometry.SG26Spec.ExpZeroProps
#print SingularityLab.Geometry.SG26Spec.ExpLogProps
#print SingularityLab.Geometry.SG26Spec.ExpRadialProps
#print SingularityLab.Geometry.SG26Spec.ExpGaussProps
#print SingularityLab.Geometry.SG26Spec.ExpCommonDomain
#print SingularityLab.Geometry.SG26Spec.ExpZeroSection
#print SingularityLab.Geometry.SG26Spec.ExpTwoPointLog
#print SingularityLab.Geometry.SG26Spec.ExpRadial
#print SingularityLab.Geometry.SG26Spec.ExpGauss
#print SingularityLab.Geometry.SG26Spec.UniformLocalExp
#print SingularityLab.Geometry.SG26Spec.ExpChartChange
#print SingularityLab.Geometry.SG26Spec.ControlHalfExp
#print SingularityLab.Geometry.SG26Spec.NegativeHalfExpDomain
#print SingularityLab.Geometry.SG26Spec.ControlTwoChartExp
#print SingularityLab.Geometry.SG26Spec.jPWpi
#print SingularityLab.Geometry.SG26Spec.ControlPWExpKernel

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expCommonDomain
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expZeroSection
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expTwoPointLog
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expRadial
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expGauss
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expChartChange
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_tube_ball
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exp_tube
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.domainProps_of_tube
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.zeroProps_of_tube
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_log
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialProps_of_tube
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gaussProps_of_tube
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.famC_radial
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.varEq
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_mul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.famC_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_init
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.hasFDerivAt_geodesicField_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_mul
set_option pp.all true in
#check @SingularityLab.Geometry.prod_fst_equiv
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_const_curve
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_famC_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.Ioo_half_subset
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_mul_reparam
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.controlHalfExp
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.negativeHalfExpDomain
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.controlTwoChartExp
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlPWExpKernel
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.chart_affine
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.line_isSpacetimeGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.gamma_mul_geo
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.famC_eMinus_axis
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.famC_ePlus_axis
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.norm_smul_ev_le
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.gamNpi_geo
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.hasDerivAt_gamNpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.vel_gamNpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.covDA_gamNpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.alongDiffAt_gamNpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.riemA_gamNpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.hasDerivAt_jPWpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.covDA_jPWpi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.jPWpi_jacobi

#sg_audit_local
