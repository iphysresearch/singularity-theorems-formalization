import SingularityLab

/-!
# SG-25 audit (whole library: SG-01 … SG-25 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg25_dep_check` — dependency layering for the eleven SG-25 modules:
   * the **core** (`C2NullDefs`, `C2NullFamily`, `C2NullPeano`, `C2NullCorr`, `C2NullScreen`,
     `C2NullMain`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its
     project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-24 `C²` layers, the C1
     files `SG23Spec`/`SG24Spec`/`SG25Spec`, the matrix-ODE vocabulary, plus — from the frozen
     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed
     metric-independent tools (the old smooth second/length variation, non-maximality, conjugate,
     null non-maximality and index-form modules are never reached);
   * the **controls** (`C2NullCtlPW`, `C2NullCtlTwo`, `C2NullCtlHalf`) never reach the old smooth
     SecondVariation/LengthVariation/NonMaximal/Conjugate/ConjugateNull/NullNonMax/IndexForm/Jacobi/
     AlongFrame/flow/exp/HP modules; only the plane-wave controls use the one-way smooth→`C²` bridge;
   * no SG-25 post-C1 production theorem is stored in an input construction or a C1
     target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the main root calls the correction bridge, the null broken index, the null
     screen and the actual parallel transport; the screen calls the tangential Jacobi field, the
     double-initial-value uniqueness and the null Lorentz positivity; the bridge calls the piece tube,
     the C¹ primitives and the telescoping; the uniform estimate calls the aux box, the SG-23 actual
     r-derivatives and the scalar Taylor bound; the controls call the general roots.
3. `#sg25_regularity_inputs` — premise input audit of the seven general C1 targets.
4. `#print axioms` of every SG-25 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = e526409 (`SG25Spec.lean`, `SG25CtlSpec.lean`, `C2NullDefs.lean`, before any main proof) and
   are closed by `audit/SG25Expected.lean`.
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
elab "#sg25_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2NullDefs,
    `SingularityLab.Geometry.C2NullFamily,
    `SingularityLab.Geometry.C2NullPeano,
    `SingularityLab.Geometry.C2NullCorr,
    `SingularityLab.Geometry.C2NullScreen,
    `SingularityLab.Geometry.C2NullMain,
    `SingularityLab.Geometry.C2NullCtlPW,
    `SingularityLab.Geometry.C2NullCtlTwo,
    `SingularityLab.Geometry.C2NullCtlHalf,
    `SingularityLab.Geometry.SG25Spec,
    `SingularityLab.Geometry.SG25CtlSpec]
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
  -- (1) the general SG-25 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- (SG25Spec, C2NullDefs) and core, the matrix-ODE vocabulary, and -- from the frozen modules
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
  let coreAll : List Name := [``SingularityLab.Geometry.auxField,
    ``SingularityLab.Geometry.corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrSlice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergy,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergy,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrSlope,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_family,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem_family,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialZeta_auxField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_auxField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_auxZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily,
    ``SingularityLab.Geometry.abs_le_of_mem_uIcc_zero,
    ``SingularityLab.Geometry.taylor2_bound_uIcc,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform,
    ``SingularityLab.Geometry.uIcc_subset_of_preconnected,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_contDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_c_sub,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_vel_of_orth,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_parallel_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen,
    ``SingularityLab.Geometry.nullBrokenIndex,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection]
  let ctlAll : List Name := [``SingularityLab.Geometry.PlaneWave.gamN_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.vN_eq_ev,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamN,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamN,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamN,
    ``SingularityLab.Geometry.PlaneWave.vel_gamN_ev,
    ``SingularityLab.Geometry.PlaneWave.ev_zero_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.gamN_nullC2,
    ``SingularityLab.Geometry.PlaneWave.gamN_fut,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW_N,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi_N,
    ``SingularityLab.Geometry.PlaneWave.pw_conjN,
    ``SingularityLab.Geometry.controlPWNullConjugate,
    ``SingularityLab.Geometry.PlaneWave.c1Along_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.riemA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.half_trig,
    ``SingularityLab.Geometry.PlaneWave.indexDensity_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.indexForm_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.corrSlope_PW,
    ``SingularityLab.Geometry.PlaneWave.corrH0_PW,
    ``SingularityLab.Geometry.PlaneWave.corrZ0_PW,
    ``SingularityLab.Geometry.PlaneWave.line_radial,
    ``SingularityLab.Geometry.PlaneWave.famCorrPW_eq,
    ``SingularityLab.Geometry.PlaneWave.famUncPW_eq,
    ``SingularityLab.Geometry.PlaneWave.corrVar_PW,
    ``SingularityLab.Geometry.PlaneWave.radialVar_unc,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_zPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famUncPW,
    ``SingularityLab.Geometry.PlaneWave.corrSlice_PW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_unc,
    ``SingularityLab.Geometry.PlaneWave.corrEnergy_PW,
    ``SingularityLab.Geometry.PlaneWave.energy_unc,
    ``SingularityLab.Geometry.PlaneWave.contDiff_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.future_famCorrPW,
    ``SingularityLab.Geometry.controlPWCorrection,
    ``SingularityLab.Geometry.negativeUncorrectedPW,
    ``SingularityLab.Geometry.TwoChart.gA_ptN,
    ``SingularityLab.Geometry.TwoChart.covDA_fe1_N,
    ``SingularityLab.Geometry.TwoChart.riemA_fe1_N,
    ``SingularityLab.Geometry.TwoChart.indexDensity_fe1_N,
    ``SingularityLab.Geometry.TwoChart.vTN_eq,
    ``SingularityLab.Geometry.TwoChart.gA_covDA_vTN_vel,
    ``SingularityLab.Geometry.TwoChart.zTN_eq,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_psiTN,
    ``SingularityLab.Geometry.TwoChart.covDA_zTN,
    ``SingularityLab.Geometry.TwoChart.gA_covDA_zTN_vel,
    ``SingularityLab.Geometry.TwoChart.corrDensity_TN,
    ``SingularityLab.Geometry.TwoChart.c1Along_vTN,
    ``SingularityLab.Geometry.TwoChart.contDiffAt_da,
    ``SingularityLab.Geometry.TwoChart.c1Along_zTN,
    ``SingularityLab.Geometry.TwoChart.not_contDiffAt_two_zTN,
    ``SingularityLab.Geometry.TwoChart.vTN_end,
    ``SingularityLab.Geometry.TwoChart.zTN_end,
    ``SingularityLab.Geometry.controlTwoChartPeano,
    ``SingularityLab.Geometry.flat_jacobi_zero_gen,
    ``SingularityLab.Geometry.gammaF_chart,
    ``SingularityLab.Geometry.gammaF_hasDerivAt,
    ``SingularityLab.Geometry.gammaF_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.vel_gammaF,
    ``SingularityLab.Geometry.ell_deriv_pos,
    ``SingularityLab.Geometry.ell_incr,
    ``SingularityLab.Geometry.negativeFlatNullNoConnection]
  let specAll : List Name := [``SingularityLab.Geometry.SG25Spec.AuxFamilyProps,
    ``SingularityLab.Geometry.SG25Spec.AuxEnergyProps,
    ``SingularityLab.Geometry.SG25Spec.CorrFamilyProps,
    ``SingularityLab.Geometry.SG25Spec.CorrCommonFamily,
    ``SingularityLab.Geometry.SG25Spec.CorrEnergyUniform,
    ``SingularityLab.Geometry.SG25Spec.NullCorrectionProps,
    ``SingularityLab.Geometry.SG25Spec.NullCorrectionBridge,
    ``SingularityLab.Geometry.SG25Spec.NullCorrectionExists,
    ``SingularityLab.Geometry.SG25Spec.NullConjugateScreen,
    ``SingularityLab.Geometry.SG25Spec.NullBrokenIndex,
    ``SingularityLab.Geometry.SG25Spec.NullConnectionProps,
    ``SingularityLab.Geometry.SG25Spec.NullConjugateConnection,
    ``SingularityLab.Geometry.SG25Spec.zPW,
    ``SingularityLab.Geometry.SG25Spec.famCorrPW,
    ``SingularityLab.Geometry.SG25Spec.famUncPW,
    ``SingularityLab.Geometry.SG25Spec.ControlPWNullConjugate,
    ``SingularityLab.Geometry.SG25Spec.ControlPWCorrection,
    ``SingularityLab.Geometry.SG25Spec.NegativeUncorrectedPW,
    ``SingularityLab.Geometry.SG25Spec.vTN,
    ``SingularityLab.Geometry.SG25Spec.psiTN,
    ``SingularityLab.Geometry.SG25Spec.zTN,
    ``SingularityLab.Geometry.SG25Spec.qTN,
    ``SingularityLab.Geometry.SG25Spec.ControlTwoChartPeano,
    ``SingularityLab.Geometry.SG25Spec.gammaF,
    ``SingularityLab.Geometry.SG25Spec.NegativeFlatNullNoConnection]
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
  let pwAll : List Name := [``SingularityLab.Geometry.PlaneWave.gamN_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.vN_eq_ev,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamN,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamN,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamN,
    ``SingularityLab.Geometry.PlaneWave.vel_gamN_ev,
    ``SingularityLab.Geometry.PlaneWave.ev_zero_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.gamN_nullC2,
    ``SingularityLab.Geometry.PlaneWave.gamN_fut,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW_N,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi_N,
    ``SingularityLab.Geometry.PlaneWave.pw_conjN,
    ``SingularityLab.Geometry.controlPWNullConjugate,
    ``SingularityLab.Geometry.PlaneWave.c1Along_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.riemA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.half_trig,
    ``SingularityLab.Geometry.PlaneWave.indexDensity_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.indexForm_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.corrSlope_PW,
    ``SingularityLab.Geometry.PlaneWave.corrH0_PW,
    ``SingularityLab.Geometry.PlaneWave.corrZ0_PW,
    ``SingularityLab.Geometry.PlaneWave.line_radial,
    ``SingularityLab.Geometry.PlaneWave.famCorrPW_eq,
    ``SingularityLab.Geometry.PlaneWave.famUncPW_eq,
    ``SingularityLab.Geometry.PlaneWave.corrVar_PW,
    ``SingularityLab.Geometry.PlaneWave.radialVar_unc,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_zPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famUncPW,
    ``SingularityLab.Geometry.PlaneWave.corrSlice_PW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_unc,
    ``SingularityLab.Geometry.PlaneWave.corrEnergy_PW,
    ``SingularityLab.Geometry.PlaneWave.energy_unc,
    ``SingularityLab.Geometry.PlaneWave.contDiff_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.future_famCorrPW,
    ``SingularityLab.Geometry.controlPWCorrection,
    ``SingularityLab.Geometry.negativeUncorrectedPW]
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
    `SingularityLab.Geometry.C2NullCtlPW,
    `SingularityLab.Geometry.C2NullCtlTwo,
    `SingularityLab.Geometry.C2NullCtlHalf]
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
  -- (3) no SG-25 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_family,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem_family,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialZeta_auxField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_auxField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_auxZeta,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrFamilyProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily,
    ``SingularityLab.Geometry.abs_le_of_mem_uIcc_zero,
    ``SingularityLab.Geometry.taylor2_bound_uIcc,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform,
    ``SingularityLab.Geometry.uIcc_subset_of_preconnected,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_contDiffAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_c_sub,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_vel_of_orth,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_parallel_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen,
    ``SingularityLab.Geometry.nullBrokenIndex,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection,
    ``SingularityLab.Geometry.PlaneWave.gamN_geo_pw,
    ``SingularityLab.Geometry.PlaneWave.vN_eq_ev,
    ``SingularityLab.Geometry.PlaneWave.covDA_gamN,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_gamN,
    ``SingularityLab.Geometry.PlaneWave.riemA_gamN,
    ``SingularityLab.Geometry.PlaneWave.vel_gamN_ev,
    ``SingularityLab.Geometry.PlaneWave.ev_zero_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.gamN_nullC2,
    ``SingularityLab.Geometry.PlaneWave.gamN_fut,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW_N,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi_N,
    ``SingularityLab.Geometry.PlaneWave.pw_conjN,
    ``SingularityLab.Geometry.controlPWNullConjugate,
    ``SingularityLab.Geometry.PlaneWave.c1Along_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.covDA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.riemA_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.half_trig,
    ``SingularityLab.Geometry.PlaneWave.indexDensity_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.indexForm_vPW_N,
    ``SingularityLab.Geometry.PlaneWave.corrSlope_PW,
    ``SingularityLab.Geometry.PlaneWave.corrH0_PW,
    ``SingularityLab.Geometry.PlaneWave.corrZ0_PW,
    ``SingularityLab.Geometry.PlaneWave.line_radial,
    ``SingularityLab.Geometry.PlaneWave.famCorrPW_eq,
    ``SingularityLab.Geometry.PlaneWave.famUncPW_eq,
    ``SingularityLab.Geometry.PlaneWave.corrVar_PW,
    ``SingularityLab.Geometry.PlaneWave.radialVar_unc,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_zPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famUncPW,
    ``SingularityLab.Geometry.PlaneWave.corrSlice_PW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_unc,
    ``SingularityLab.Geometry.PlaneWave.corrEnergy_PW,
    ``SingularityLab.Geometry.PlaneWave.energy_unc,
    ``SingularityLab.Geometry.PlaneWave.contDiff_famCorrPW,
    ``SingularityLab.Geometry.PlaneWave.future_famCorrPW,
    ``SingularityLab.Geometry.controlPWCorrection,
    ``SingularityLab.Geometry.negativeUncorrectedPW,
    ``SingularityLab.Geometry.TwoChart.gA_ptN,
    ``SingularityLab.Geometry.TwoChart.covDA_fe1_N,
    ``SingularityLab.Geometry.TwoChart.riemA_fe1_N,
    ``SingularityLab.Geometry.TwoChart.indexDensity_fe1_N,
    ``SingularityLab.Geometry.TwoChart.vTN_eq,
    ``SingularityLab.Geometry.TwoChart.gA_covDA_vTN_vel,
    ``SingularityLab.Geometry.TwoChart.zTN_eq,
    ``SingularityLab.Geometry.TwoChart.hasDerivAt_psiTN,
    ``SingularityLab.Geometry.TwoChart.covDA_zTN,
    ``SingularityLab.Geometry.TwoChart.gA_covDA_zTN_vel,
    ``SingularityLab.Geometry.TwoChart.corrDensity_TN,
    ``SingularityLab.Geometry.TwoChart.c1Along_vTN,
    ``SingularityLab.Geometry.TwoChart.contDiffAt_da,
    ``SingularityLab.Geometry.TwoChart.c1Along_zTN,
    ``SingularityLab.Geometry.TwoChart.not_contDiffAt_two_zTN,
    ``SingularityLab.Geometry.TwoChart.vTN_end,
    ``SingularityLab.Geometry.TwoChart.zTN_end,
    ``SingularityLab.Geometry.controlTwoChartPeano,
    ``SingularityLab.Geometry.flat_jacobi_zero_gen,
    ``SingularityLab.Geometry.gammaF_chart,
    ``SingularityLab.Geometry.gammaF_hasDerivAt,
    ``SingularityLab.Geometry.gammaF_isSpacetimeGeodesic,
    ``SingularityLab.Geometry.vel_gammaF,
    ``SingularityLab.Geometry.ell_deriv_pos,
    ``SingularityLab.Geometry.ell_incr,
    ``SingularityLab.Geometry.negativeFlatNullNoConnection]
  for r in [``SingularityLab.Geometry.auxField,
    ``SingularityLab.Geometry.corrField,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrSlice,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergy,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxVar,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergy,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrSlope,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrH2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.corrZ2] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the general SG-25 main root really calls the correction bridge, the null
  -- broken index, the null screen and the actual parallel transport; the screen calls the tangential
  -- Jacobi field, double-initial-value uniqueness and the null Lorentz positivity; the bridge calls
  -- the piece tube (uniform estimate, common family, time-field chart dictionary), the C¹ primitives
  -- and the telescoping; the uniform estimate calls the aux box, the actual r-derivatives (SG-23 per
  -- u) and the scalar Taylor bound; the aux family calls the SG-22 LocRep tools; the controls call the
  -- general roots
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection, ``SingularityLab.Geometry.nullBrokenIndex),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_parallel_eq),
    (``SingularityLab.Geometry.nullBrokenIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen),
    (``SingularityLab.Geometry.nullBrokenIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul),
    (``SingularityLab.Geometry.nullBrokenIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen, ``SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen, ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen, ``SingularityLab.Geometry.IsLorentzian.pos_of_perp_null_not_mem),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_hasDerivAt),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge, ``SingularityLab.Geometry.LorentzSpacetimeC2.integral_c_sub),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_corrField),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike, ``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform, ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform, ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform, ``SingularityLab.Geometry.taylor2_bound_uIcc),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily, ``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily, ``SingularityLab.Geometry.LorentzSpacetimeC2.auxFamilyProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily, ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrFamilyProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform, ``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.aux_read, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.aux_continuousAt, ``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_hasDerivAt),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.energy_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousAt, ``SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps),
    (``SingularityLab.Geometry.controlPWNullConjugate, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection),
    (``SingularityLab.Geometry.controlPWNullConjugate, ``SingularityLab.Geometry.PlaneWave.pw_conjN),
    (``SingularityLab.Geometry.PlaneWave.pw_conjN, ``SingularityLab.Geometry.PlaneWave.jPW_jacobi_N),
    (``SingularityLab.Geometry.PlaneWave.riemA_gamN, ``SingularityLab.Geometry.PlaneWave.riem_eq),
    (``SingularityLab.Geometry.PlaneWave.covDA_gamN, ``SingularityLab.Geometry.PlaneWave.Γ_axis),
    (``SingularityLab.Geometry.controlPWCorrection, ``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge),
    (``SingularityLab.Geometry.controlPWCorrection, ``SingularityLab.Geometry.PlaneWave.corrVar_PW),
    (``SingularityLab.Geometry.PlaneWave.line_radial, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec),
    (``SingularityLab.Geometry.PlaneWave.line_radial, ``SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine),
    (``SingularityLab.Geometry.negativeUncorrectedPW, ``SingularityLab.Geometry.PlaneWave.energy_unc),
    (``SingularityLab.Geometry.negativeUncorrectedPW, ``SingularityLab.Geometry.PlaneWave.radialVar_unc),
    (``SingularityLab.Geometry.controlTwoChartPeano, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily),
    (``SingularityLab.Geometry.controlTwoChartPeano, ``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform),
    (``SingularityLab.Geometry.controlTwoChartPeano, ``SingularityLab.Geometry.TwoChart.not_contDiffAt_two_zTN),
    (``SingularityLab.Geometry.controlTwoChartPeano, ``SingularityLab.Geometry.TwoChart.corrDensity_TN),
    (``SingularityLab.Geometry.negativeFlatNullNoConnection, ``SingularityLab.Geometry.flat_jacobi_zero_gen),
    (``SingularityLab.Geometry.negativeFlatNullNoConnection, ``SingularityLab.Geometry.ell_incr)]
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
  logInfo m!"SG-DEP PASS: SG-25 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / null non-maximality / exp / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-24 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 16 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-25 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg25_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.corrZ1, ``LorentzSpacetimeC2.corrZ2]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  `indexForm` (the actual integral of
  -- the actual index density) is allowed in a binder: the negative total broken index is the
  -- stated input of the §4 bridge / existence root (contract §4), not a regularity premise
  let targets : List (Name × Name) := [
    (``SG25Spec.NullConjugateConnection, ``LorentzSpacetimeC2.nullConjugateConnection),
    (``SG25Spec.NullCorrectionBridge, ``LorentzSpacetimeC2.nullCorrectionBridge),
    (``SG25Spec.NullCorrectionExists, ``LorentzSpacetimeC2.nullCorrectionExists),
    (``SG25Spec.NullConjugateScreen, ``LorentzSpacetimeC2.nullConjugateScreen),
    (``SG25Spec.NullBrokenIndex, ``nullBrokenIndex),
    (``SG25Spec.CorrCommonFamily, ``LorentzSpacetimeC2.corrCommonFamily),
    (``SG25Spec.CorrEnergyUniform, ``LorentzSpacetimeC2.corrEnergyUniform)]
  let ex : List Name := [``SingularityLab.Geometry.controlPWNullConjugate,
    ``SingularityLab.Geometry.controlPWCorrection,
    ``SingularityLab.Geometry.negativeUncorrectedPW,
    ``SingularityLab.Geometry.controlTwoChartPeano,
    ``SingularityLab.Geometry.negativeFlatNullNoConnection]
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
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-25 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23, SG-24 or SG-25 property-block / LocRep / famC / radial-family / energy / proper-time / bilinear-index / corrector / corrected-family / correction-construction premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {nC1} C1Along binders; the conjugacy input is the pure C² predicate or the actual Jacobi witness; the only index binder is the negative actual total broken index of the §4 bridge/existence root"

#sg_audit

#sg25_dep_check

#sg25_regularity_inputs

#print axioms SingularityLab.Geometry.auxField
#print axioms SingularityLab.Geometry.corrField
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrVar
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrSlice
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergy
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrDensity
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.auxVar
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergy
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrSlope
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrH0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrH1
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrH2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrZ0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrZ1
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrZ2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_family
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem_family
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialZeta_auxField
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_auxField
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_auxZeta
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.aux_continuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.aux_read
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.auxFamilyProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrFamilyProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily
#print axioms SingularityLab.Geometry.abs_le_of_mem_uIcc_zero
#print axioms SingularityLab.Geometry.taylor2_bound_uIcc
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform
#print axioms SingularityLab.Geometry.uIcc_subset_of_preconnected
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_hasDerivAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_contDiffAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.integral_c_sub
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_corrField
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_corrField
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_vel_of_orth
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_parallel_eq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen
#print axioms SingularityLab.Geometry.nullBrokenIndex
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection
#print axioms SingularityLab.Geometry.PlaneWave.gamN_geo_pw
#print axioms SingularityLab.Geometry.PlaneWave.vN_eq_ev
#print axioms SingularityLab.Geometry.PlaneWave.covDA_gamN
#print axioms SingularityLab.Geometry.PlaneWave.alongDiffAt_gamN
#print axioms SingularityLab.Geometry.PlaneWave.riemA_gamN
#print axioms SingularityLab.Geometry.PlaneWave.vel_gamN_ev
#print axioms SingularityLab.Geometry.PlaneWave.ev_zero_ne_zero
#print axioms SingularityLab.Geometry.PlaneWave.gamN_nullC2
#print axioms SingularityLab.Geometry.PlaneWave.gamN_fut
#print axioms SingularityLab.Geometry.PlaneWave.covDA_jPW_N
#print axioms SingularityLab.Geometry.PlaneWave.jPW_jacobi_N
#print axioms SingularityLab.Geometry.PlaneWave.pw_conjN
#print axioms SingularityLab.Geometry.controlPWNullConjugate
#print axioms SingularityLab.Geometry.PlaneWave.c1Along_vPW_N
#print axioms SingularityLab.Geometry.PlaneWave.covDA_vPW_N
#print axioms SingularityLab.Geometry.PlaneWave.riemA_vPW_N
#print axioms SingularityLab.Geometry.PlaneWave.half_trig
#print axioms SingularityLab.Geometry.PlaneWave.indexDensity_vPW_N
#print axioms SingularityLab.Geometry.PlaneWave.indexForm_vPW_N
#print axioms SingularityLab.Geometry.PlaneWave.corrSlope_PW
#print axioms SingularityLab.Geometry.PlaneWave.corrH0_PW
#print axioms SingularityLab.Geometry.PlaneWave.corrZ0_PW
#print axioms SingularityLab.Geometry.PlaneWave.line_radial
#print axioms SingularityLab.Geometry.PlaneWave.famCorrPW_eq
#print axioms SingularityLab.Geometry.PlaneWave.famUncPW_eq
#print axioms SingularityLab.Geometry.PlaneWave.corrVar_PW
#print axioms SingularityLab.Geometry.PlaneWave.radialVar_unc
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_zPW
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_famCorrPW
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_famUncPW
#print axioms SingularityLab.Geometry.PlaneWave.corrSlice_PW
#print axioms SingularityLab.Geometry.PlaneWave.radialSlice_unc
#print axioms SingularityLab.Geometry.PlaneWave.corrEnergy_PW
#print axioms SingularityLab.Geometry.PlaneWave.energy_unc
#print axioms SingularityLab.Geometry.PlaneWave.contDiff_famCorrPW
#print axioms SingularityLab.Geometry.PlaneWave.future_famCorrPW
#print axioms SingularityLab.Geometry.controlPWCorrection
#print axioms SingularityLab.Geometry.negativeUncorrectedPW
#print axioms SingularityLab.Geometry.TwoChart.gA_ptN
#print axioms SingularityLab.Geometry.TwoChart.covDA_fe1_N
#print axioms SingularityLab.Geometry.TwoChart.riemA_fe1_N
#print axioms SingularityLab.Geometry.TwoChart.indexDensity_fe1_N
#print axioms SingularityLab.Geometry.TwoChart.vTN_eq
#print axioms SingularityLab.Geometry.TwoChart.gA_covDA_vTN_vel
#print axioms SingularityLab.Geometry.TwoChart.zTN_eq
#print axioms SingularityLab.Geometry.TwoChart.hasDerivAt_psiTN
#print axioms SingularityLab.Geometry.TwoChart.covDA_zTN
#print axioms SingularityLab.Geometry.TwoChart.gA_covDA_zTN_vel
#print axioms SingularityLab.Geometry.TwoChart.corrDensity_TN
#print axioms SingularityLab.Geometry.TwoChart.c1Along_vTN
#print axioms SingularityLab.Geometry.TwoChart.contDiffAt_da
#print axioms SingularityLab.Geometry.TwoChart.c1Along_zTN
#print axioms SingularityLab.Geometry.TwoChart.not_contDiffAt_two_zTN
#print axioms SingularityLab.Geometry.TwoChart.vTN_end
#print axioms SingularityLab.Geometry.TwoChart.zTN_end
#print axioms SingularityLab.Geometry.controlTwoChartPeano
#print axioms SingularityLab.Geometry.flat_jacobi_zero_gen
#print axioms SingularityLab.Geometry.gammaF_chart
#print axioms SingularityLab.Geometry.gammaF_hasDerivAt
#print axioms SingularityLab.Geometry.gammaF_isSpacetimeGeodesic
#print axioms SingularityLab.Geometry.vel_gammaF
#print axioms SingularityLab.Geometry.ell_deriv_pos
#print axioms SingularityLab.Geometry.ell_incr
#print axioms SingularityLab.Geometry.negativeFlatNullNoConnection
#print axioms SingularityLab.Geometry.SG25Spec.AuxFamilyProps
#print axioms SingularityLab.Geometry.SG25Spec.AuxEnergyProps
#print axioms SingularityLab.Geometry.SG25Spec.CorrFamilyProps
#print axioms SingularityLab.Geometry.SG25Spec.CorrCommonFamily
#print axioms SingularityLab.Geometry.SG25Spec.CorrEnergyUniform
#print axioms SingularityLab.Geometry.SG25Spec.NullCorrectionProps
#print axioms SingularityLab.Geometry.SG25Spec.NullCorrectionBridge
#print axioms SingularityLab.Geometry.SG25Spec.NullCorrectionExists
#print axioms SingularityLab.Geometry.SG25Spec.NullConjugateScreen
#print axioms SingularityLab.Geometry.SG25Spec.NullBrokenIndex
#print axioms SingularityLab.Geometry.SG25Spec.NullConnectionProps
#print axioms SingularityLab.Geometry.SG25Spec.NullConjugateConnection
#print axioms SingularityLab.Geometry.SG25Spec.zPW
#print axioms SingularityLab.Geometry.SG25Spec.famCorrPW
#print axioms SingularityLab.Geometry.SG25Spec.famUncPW
#print axioms SingularityLab.Geometry.SG25Spec.ControlPWNullConjugate
#print axioms SingularityLab.Geometry.SG25Spec.ControlPWCorrection
#print axioms SingularityLab.Geometry.SG25Spec.NegativeUncorrectedPW
#print axioms SingularityLab.Geometry.SG25Spec.vTN
#print axioms SingularityLab.Geometry.SG25Spec.psiTN
#print axioms SingularityLab.Geometry.SG25Spec.zTN
#print axioms SingularityLab.Geometry.SG25Spec.qTN
#print axioms SingularityLab.Geometry.SG25Spec.ControlTwoChartPeano
#print axioms SingularityLab.Geometry.SG25Spec.gammaF
#print axioms SingularityLab.Geometry.SG25Spec.NegativeFlatNullNoConnection


#print SingularityLab.Geometry.auxField
#print SingularityLab.Geometry.corrField
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrVar
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrSlice
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergy
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrDensity
#print SingularityLab.Geometry.LorentzSpacetimeC2.auxVar
#print SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergy
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrSlope
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrH0
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrH1
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrH2
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrZ0
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrZ1
#print SingularityLab.Geometry.LorentzSpacetimeC2.corrZ2
#print SingularityLab.Geometry.SG25Spec.AuxFamilyProps
#print SingularityLab.Geometry.SG25Spec.AuxEnergyProps
#print SingularityLab.Geometry.SG25Spec.CorrFamilyProps
#print SingularityLab.Geometry.SG25Spec.CorrCommonFamily
#print SingularityLab.Geometry.SG25Spec.CorrEnergyUniform
#print SingularityLab.Geometry.SG25Spec.NullCorrectionProps
#print SingularityLab.Geometry.SG25Spec.NullCorrectionBridge
#print SingularityLab.Geometry.SG25Spec.NullCorrectionExists
#print SingularityLab.Geometry.SG25Spec.NullConjugateScreen
#print SingularityLab.Geometry.SG25Spec.NullBrokenIndex
#print SingularityLab.Geometry.SG25Spec.NullConnectionProps
#print SingularityLab.Geometry.SG25Spec.NullConjugateConnection
#print SingularityLab.Geometry.SG25Spec.zPW
#print SingularityLab.Geometry.SG25Spec.famCorrPW
#print SingularityLab.Geometry.SG25Spec.famUncPW
#print SingularityLab.Geometry.SG25Spec.ControlPWNullConjugate
#print SingularityLab.Geometry.SG25Spec.ControlPWCorrection
#print SingularityLab.Geometry.SG25Spec.NegativeUncorrectedPW
#print SingularityLab.Geometry.SG25Spec.vTN
#print SingularityLab.Geometry.SG25Spec.psiTN
#print SingularityLab.Geometry.SG25Spec.zTN
#print SingularityLab.Geometry.SG25Spec.qTN
#print SingularityLab.Geometry.SG25Spec.ControlTwoChartPeano
#print SingularityLab.Geometry.SG25Spec.gammaF
#print SingularityLab.Geometry.SG25Spec.NegativeFlatNullNoConnection

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform
set_option pp.all true in
#check @SingularityLab.Geometry.nullBrokenIndex
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.aux_read
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.aux_continuousAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.auxFamilyProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergyProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.corrFamilyProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_hasDerivAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_corrField
set_option pp.all true in
#check @SingularityLab.Geometry.taylor2_bound_uIcc
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_gA_family
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_rep_riem_family
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialZeta_auxField
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_auxField
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_auxZeta
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_continuousOn
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim_contDiffAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.integral_c_sub
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_corrField
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gA_covDA_vel_of_orth
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_parallel_eq
set_option pp.all true in
#check @SingularityLab.Geometry.abs_le_of_mem_uIcc_zero
set_option pp.all true in
#check @SingularityLab.Geometry.uIcc_subset_of_preconnected
set_option pp.all true in
#check @SingularityLab.Geometry.controlPWNullConjugate
set_option pp.all true in
#check @SingularityLab.Geometry.controlPWCorrection
set_option pp.all true in
#check @SingularityLab.Geometry.negativeUncorrectedPW
set_option pp.all true in
#check @SingularityLab.Geometry.controlTwoChartPeano
set_option pp.all true in
#check @SingularityLab.Geometry.negativeFlatNullNoConnection
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.gamN_geo_pw
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.covDA_gamN
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.riemA_gamN
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.jPW_jacobi_N
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.pw_conjN
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.indexDensity_vPW_N
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.line_radial
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.corrVar_PW
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.corrEnergy_PW
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.energy_unc
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.future_famCorrPW
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.indexDensity_fe1_N
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.gA_covDA_zTN_vel
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.corrDensity_TN
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.not_contDiffAt_two_zTN
set_option pp.all true in
#check @SingularityLab.Geometry.flat_jacobi_zero_gen
set_option pp.all true in
#check @SingularityLab.Geometry.ell_deriv_pos
set_option pp.all true in
#check @SingularityLab.Geometry.ell_incr

#sg_audit_local
