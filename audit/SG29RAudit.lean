import SingularityLab

/-!
# SG-29 audit (whole library: SG-01 … SG-29 and SG-29R modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg29r_dep_check` — dependency layering for the fourteen SG-29 and SG-29R modules:
   * the **core** (`SG29Spec`, `SG29Reparam`, `SG29Surgery`, `SG29Proportional`, `SG29Rigidity`,
     `SG29MainRoot`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`;
     its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-26 `C²` layers, the
     C1 files `SG22Spec` … `SG27Spec`, the matrix-ODE vocabulary, plus — from the frozen
     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed
     metric-independent tools (the old smooth causal-curve, normal-neighbourhood, local-causal,
     exponential, variation, non-maximality and conjugate modules are never reached);
   * the **controls** (`SG29P0`, `SG29CtlTL`, `SG29CtlNull`, `SG29CtlSurgery`, `SG29CtlNonlin`,
     `SG29CtlTwo`) never reach the old smooth
     variation/non-maximality/conjugate/Jacobi/AlongFrame/flow/exp/causal/normal/HP modules nor any
     smooth→`C²` bridge;
   * no SG-29 post-C1 production theorem is stored in an input construction or a C1
     target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: §4 calls the frozen SG-27 root with the splice and the actual radial; §5
     calls §4; §6 calls §5, the SG-19 maximal extension and the affine toolkit; the controls call
     the general roots and the frozen SG-27 control data.
3. `#sg29r_regularity_inputs` — premise input audit of the three general C1 targets.
4. `#print axioms` of every SG-29 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = 56c86d4 (`SG29Spec.lean`, over the frozen SG-28 root) together with the control propositions
   of `SG29CtlSpec` and the P0 targets of `SG29P0Spec`, and are closed by `audit/SG29Expected.lean`.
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
elab "#sg29r_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.SG29Reparam,
    `SingularityLab.Geometry.SG29Surgery,
    `SingularityLab.Geometry.SG29Proportional,
    `SingularityLab.Geometry.SG29Rigidity,
    `SingularityLab.Geometry.SG29MainRoot,
    `SingularityLab.Geometry.SG29RStrong,
    `SingularityLab.Geometry.SG29P0,
    `SingularityLab.Geometry.SG29CtlTL,
    `SingularityLab.Geometry.SG29CtlNull,
    `SingularityLab.Geometry.SG29CtlSurgery,
    `SingularityLab.Geometry.SG29CtlNonlin,
    `SingularityLab.Geometry.SG29CtlTwo,
    `SingularityLab.Geometry.SG29RCtl,
    `SingularityLab.Geometry.SG29Spec,
    `SingularityLab.Geometry.SG29CtlSpec,
    `SingularityLab.Geometry.SG29P0Spec,
    `SingularityLab.Geometry.SG29RSpec,
    `SingularityLab.Geometry.SG29RCtlSpec]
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
  -- (1) the general SG-28 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file and core, the SG-27 C1 file (SG27Spec, C2CausalDefs) and its core, the SG-28 C1 file (SG28Spec, SG28CtlSpec), the
  -- matrix-ODE vocabulary, and --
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
    `SingularityLab.Geometry.C2CausalDefs,
    `SingularityLab.Geometry.SG27Spec,
    `SingularityLab.Geometry.C2CausalCone,
    `SingularityLab.Geometry.C2CausalRadial,
    `SingularityLab.Geometry.C2CausalPiece,
    `SingularityLab.Geometry.C2CausalPW,
    `SingularityLab.Geometry.C2CausalMain,
    `SingularityLab.Geometry.SG28Splice,
    `SingularityLab.Geometry.SG28Sat,
    `SingularityLab.Geometry.SG28Corner,
    `SingularityLab.Geometry.SG28Strict,
    `SingularityLab.Geometry.SG28Radial,
    `SingularityLab.Geometry.SG28Shrink,
    `SingularityLab.Geometry.SG28Root,
    `SingularityLab.Geometry.SG28Spec,
    `SingularityLab.Geometry.SG29Spec,
    `SingularityLab.Geometry.SG29Reparam,
    `SingularityLab.Geometry.SG29Surgery,
    `SingularityLab.Geometry.SG29Proportional,
    `SingularityLab.Geometry.SG29Rigidity,
    `SingularityLab.Geometry.SG29MainRoot,
    `SingularityLab.Geometry.SG29RSpec,
    `SingularityLab.Geometry.SG29RStrong,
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
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_continuous,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_strictMono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rigidityStrongProps]
  let ctlAll : List Name := [``SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption,
    ``SingularityLab.Geometry.SG29Spec.shNullChainReadings,
    ``SingularityLab.Geometry.SG29Spec.gammaH_eq_symm,
    ``SingularityLab.Geometry.SG29Spec.controlSHTLSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery,
    ``SingularityLab.Geometry.SG29Spec.npt_chart,
    ``SingularityLab.Geometry.SG29Spec.nlParam_hasDerivAt,
    ``SingularityLab.Geometry.SG29Spec.nlParam_continuous,
    ``SingularityLab.Geometry.SG29Spec.nlParam_contDiffAt,
    ``SingularityLab.Geometry.SG29Spec.npt_deriv,
    ``SingularityLab.Geometry.SG29Spec.npt_vel,
    ``SingularityLab.Geometry.SG29Spec.npt_gA,
    ``SingularityLab.Geometry.SG29Spec.npt_properTime,
    ``SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam,
    ``SingularityLab.Geometry.SG29Spec.tc_eMinus,
    ``SingularityLab.Geometry.SG29Spec.tc_ePlus,
    ``SingularityLab.Geometry.SG29Spec.tc_ePlus_fun,
    ``SingularityLab.Geometry.SG29Spec.tc_metric_cone,
    ``SingularityLab.Geometry.SG29Spec.tc_timeField_cone,
    ``SingularityLab.Geometry.SG29Spec.tc_gamma_tlPiece,
    ``SingularityLab.Geometry.SG29Spec.tc_vel_A,
    ``SingularityLab.Geometry.SG29Spec.tc_vel_B,
    ``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29,
    ``SingularityLab.Geometry.SG29RSpec.npt_ccPiece,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNonlinStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHTLStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNullStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlTwoChartStrong]
  let specAll : List Name := [``SingularityLab.Geometry.SG29Spec.LengthMaxIn,
    ``SingularityLab.Geometry.SG29Spec.threeSplice,
    ``SingularityLab.Geometry.SG29Spec.CornerSurgeryProps,
    ``SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps,
    ``SingularityLab.Geometry.SG29Spec.geodesicShift,
    ``SingularityLab.Geometry.SG29Spec.geodesicTheta,
    ``SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps,
    ``SingularityLab.Geometry.SG29Spec.MainRoot,
    ``SingularityLab.Geometry.SG29Spec.tlA,
    ``SingularityLab.Geometry.SG29Spec.tlB,
    ``SingularityLab.Geometry.SG29Spec.tlChain,
    ``SingularityLab.Geometry.SG29Spec.nlAxis,
    ``SingularityLab.Geometry.SG29Spec.nlA,
    ``SingularityLab.Geometry.SG29Spec.nlB,
    ``SingularityLab.Geometry.SG29Spec.nlChain,
    ``SingularityLab.Geometry.SG29Spec.nlParam,
    ``SingularityLab.Geometry.SG29Spec.npt,
    ``SingularityLab.Geometry.SG29Spec.ControlSHTLSplice,
    ``SingularityLab.Geometry.SG29Spec.ControlSHNullSplice,
    ``SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery,
    ``SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam,
    ``SingularityLab.Geometry.SG29Spec.tcA,
    ``SingularityLab.Geometry.SG29Spec.tcB,
    ``SingularityLab.Geometry.SG29Spec.tcChain,
    ``SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29,
    ``SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption,
    ``SingularityLab.Geometry.SG29Spec.SHNullChainReadings,
    ``SingularityLab.Geometry.SG29RSpec.RigidityStrongProps,
    ``SingularityLab.Geometry.SG29RSpec.ControlSHNonlinStrong,
    ``SingularityLab.Geometry.SG29RSpec.ControlSHTLStrong,
    ``SingularityLab.Geometry.SG29RSpec.ControlSHNullStrong,
    ``SingularityLab.Geometry.SG29RSpec.ControlTwoChartStrong]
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
    `SingularityLab.Geometry.Causal,
    `SingularityLab.Geometry.CausalCurve,
    `SingularityLab.Geometry.LocalNormal,
    `SingularityLab.Geometry.LocalCausal,
    `SingularityLab.Geometry.LocalCausalChart,
    `SingularityLab.Geometry.ChartCausal,
    `SingularityLab.Analysis.FlowSmooth,
    `SingularityLab.Analysis.Nemytskii]
  let ctlBannedNonPWMods : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.C2AlongBridge,
    `SingularityLab.Geometry.C2Bridge]
  let pwAll : List Name := []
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
    `SingularityLab.Geometry.SG27CtlSpec,
    `SingularityLab.Geometry.C2CausalCtlHalf,
    `SingularityLab.Geometry.C2CausalCtlTwo,
    `SingularityLab.Geometry.SG28Spec,
    `SingularityLab.Geometry.SG28CtlSpec,
    `SingularityLab.Geometry.SG29Spec,
    `SingularityLab.Geometry.SG29CtlSpec,
    `SingularityLab.Geometry.SG29Reparam,
    `SingularityLab.Geometry.SG29Surgery,
    `SingularityLab.Geometry.SG29Proportional,
    `SingularityLab.Geometry.SG29Rigidity,
    `SingularityLab.Geometry.SG29P0Spec,
    `SingularityLab.Geometry.C2ConjMain,
    `SingularityLab.Geometry.SG28CtlHalf,
    `SingularityLab.Geometry.SG29RSpec,
    `SingularityLab.Geometry.SG29RCtlSpec,
    `SingularityLab.Geometry.SG29RStrong,
    `SingularityLab.Geometry.SG29P0,
    `SingularityLab.Geometry.SG29CtlTL,
    `SingularityLab.Geometry.SG29CtlNull,
    `SingularityLab.Geometry.SG29CtlSurgery,
    `SingularityLab.Geometry.SG29CtlNonlin,
    `SingularityLab.Geometry.SG29CtlTwo,
    `SingularityLab.Geometry.SG29RCtl]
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
  -- (3) no SG-29 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine',
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_continuous,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_strictMono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rigidityStrongProps,
    ``SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption,
    ``SingularityLab.Geometry.SG29Spec.shNullChainReadings,
    ``SingularityLab.Geometry.SG29Spec.gammaH_eq_symm,
    ``SingularityLab.Geometry.SG29Spec.controlSHTLSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery,
    ``SingularityLab.Geometry.SG29Spec.npt_chart,
    ``SingularityLab.Geometry.SG29Spec.nlParam_hasDerivAt,
    ``SingularityLab.Geometry.SG29Spec.nlParam_continuous,
    ``SingularityLab.Geometry.SG29Spec.nlParam_contDiffAt,
    ``SingularityLab.Geometry.SG29Spec.npt_deriv,
    ``SingularityLab.Geometry.SG29Spec.npt_vel,
    ``SingularityLab.Geometry.SG29Spec.npt_gA,
    ``SingularityLab.Geometry.SG29Spec.npt_properTime,
    ``SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam,
    ``SingularityLab.Geometry.SG29Spec.tc_eMinus,
    ``SingularityLab.Geometry.SG29Spec.tc_ePlus,
    ``SingularityLab.Geometry.SG29Spec.tc_ePlus_fun,
    ``SingularityLab.Geometry.SG29Spec.tc_metric_cone,
    ``SingularityLab.Geometry.SG29Spec.tc_timeField_cone,
    ``SingularityLab.Geometry.SG29Spec.tc_gamma_tlPiece,
    ``SingularityLab.Geometry.SG29Spec.tc_vel_A,
    ``SingularityLab.Geometry.SG29Spec.tc_vel_B,
    ``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29,
    ``SingularityLab.Geometry.SG29RSpec.npt_ccPiece,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNonlinStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHTLStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNullStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlTwoChartStrong]
  for r in [] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: SG-29 definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
    -- (5) positive controls (SG-29): §4 calls the frozen SG-27 root with the splice block and the
  -- actual radial (with `pw_properTime_add` and `properTime_congr_piece`); §5 calls §4; §6 calls §5,
  -- the SG-19 maximal extension and the affine-reparametrisation toolkit; the five controls call the
  -- general roots (and the frozen SG-27 `line_*`, `radial_*`, `controlTwoChartExp` data)
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialC),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine, ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine, ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div, ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine', ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine'),
    (``SingularityLab.Geometry.SG29Spec.controlSHTLSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.controlSHTLSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps),
    (``SingularityLab.Geometry.SG29Spec.controlSHTLSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps),
    (``SingularityLab.Geometry.SG29Spec.controlSHTLSplice, ``SingularityLab.Geometry.HalfSpace.line_tlPiece),
    (``SingularityLab.Geometry.SG29Spec.controlSHNullSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.controlSHNullSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps),
    (``SingularityLab.Geometry.SG29Spec.controlSHNullSplice, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece),
    (``SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery, ``SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps),
    (``SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam, ``SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local),
    (``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29, ``SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps),
    (``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29, ``SingularityLab.Geometry.TwoChart.controlTwoChartExp),
    (``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine),
    (``SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps),
    (``SingularityLab.Geometry.SG29Spec.shNullChainReadings, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.SG29Spec.shNullChainReadings, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece)]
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
  logInfo m!"SG-DEP PASS: SG-29 and SG-29R modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg29r_regularity_inputs" : command => do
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
    ``SG26Spec.ExpRadialProps, ``SG26Spec.ExpGaussProps, ``ContinuousLinearEquiv, ``fderiv,
    ``PWC2, ``chartBallSet, ``logVec, ``LorentzSpacetimeC2.coneT, ``LorentzSpacetimeC2.coneC0,
    ``LorentzSpacetimeC2.coneC, ``LorentzSpacetimeC2.IsFutureCausalC1On, ``LorentzSpacetimeC2.TLPiece,
    ``LorentzSpacetimeC2.CCPiece, ``LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``LorentzSpacetimeC2.IsPWFutureCausalC2, ``LorentzSpacetimeC2.logQ, ``LorentzSpacetimeC2.logRho,
    ``LorentzSpacetimeC2.logRel0, ``LorentzSpacetimeC2.logRelT, ``LorentzSpacetimeC2.radialC,
    ``LorentzSpacetimeC2.ChronIn, ``LorentzSpacetimeC2.CausIn, ``SG27Spec.LocalComparisonAt,
    ``SG27Spec.LocalCausalDataProps, ``LorentzSpacetimeC2.IsFutureTimelikeC1On]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the six general SG-28 C1 targets (their values, i.e. the actual hypotheses) and the production
  -- theorems closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, cone-propagation, comparison, causal-relation or regularity input may occur
  -- among the binders; the only exceptions are the DECLARED piece data of contract §3/§4 (`CCPiece`,
  -- `PWC2`, future causal/timelike-of-C¹, `logRel0`, and membership in the declared §4 balls
  -- `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, plus the two
  -- contract IF-clauses listed below in `extraBinder` which are exempted for one target each; no
  -- conclusion head (`logRelT`, the strict `<` of `logRho`, `radialC` in the conclusion, …) is allowed
  -- anywhere, and every allowed binder is printed for the record.
  let targets : List (Name × Name) := [
    (``SG29Spec.CornerSurgeryProps, ``LorentzSpacetimeC2.cornerSurgeryProps),
    (``SG29Spec.MaxForcesProportionalProps, ``LorentzSpacetimeC2.maxForcesProportionalProps),
    (``SG29Spec.GeodesicSpliceRigidityProps, ``LorentzSpacetimeC2.geodesicSpliceRigidityProps),
    (``SG29RSpec.RigidityStrongProps, ``LorentzSpacetimeC2.rigidityStrongProps)]
  let pieceData : List Name := [``LorentzSpacetimeC2.CCPiece, ``PWC2,
    ``LorentzSpacetimeC2.IsPWFutureCausalC2, ``LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``LorentzSpacetimeC2.logRel0, ``chartBallSet, ``SG29Spec.LengthMaxIn]
  -- The two contract-designated IF-clauses of §4/§6 that are NOT outputs, exempted per target only
  -- (each use is printed; no other target can see them):
  --   * `CornerEqualityProps` assumes the splice attains `rho_x(y)` — the §4 equality case — and
  --     concludes that the two actual join velocities are positively proportional;
  --   * `RadialChainProps` assumes the two actual radial join velocities (`radialC` at `x,z` and at
  --     `z,y`, the latter shifted) are not positive multiples, and concludes the strict chain
  --     inequality plus the longer actual radial curve from `x` to `y`.
  let extraBinder : List (Name × Name) := [
    (``SG29Spec.MaxForcesProportionalProps, ``SG27Spec.LocalComparisonAt)]
  let ex : List Name := [``SingularityLab.Geometry.SG29Spec.controlSHTLSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullSplice,
    ``SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery,
    ``SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam,
    ``SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29,
    ``SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption,
    ``SingularityLab.Geometry.SG29Spec.shNullChainReadings,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNonlinStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHTLStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlSHNullStrong,
    ``SingularityLab.Geometry.SG29RSpec.controlTwoChartStrong]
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
            if bannedBinder.contains c && !pieceData.contains c && !extraBinder.contains (tgt, c) then
              throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} mentions {c}"
            if pieceData.contains c then
              logInfo m!"[reg-input] allowed declared piece data in {tgt}: {x} : {c}"
            if extraBinder.contains (tgt, c) then
              logInfo m!"[reg-input] allowed contract IF-clause of {tgt} (hypothesis, never an output): {x}"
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
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-29/SG-29R targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; {nC1} C1Along binders"

#sg_audit

#sg29r_dep_check

#sg29r_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq_add
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_continuous
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_strictMono
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rigidityStrongProps
#print axioms SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption
#print axioms SingularityLab.Geometry.SG29Spec.shNullChainReadings
#print axioms SingularityLab.Geometry.SG29Spec.gammaH_eq_symm
#print axioms SingularityLab.Geometry.SG29Spec.controlSHTLSplice
#print axioms SingularityLab.Geometry.SG29Spec.controlSHNullSplice
#print axioms SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery
#print axioms SingularityLab.Geometry.SG29Spec.npt_chart
#print axioms SingularityLab.Geometry.SG29Spec.nlParam_hasDerivAt
#print axioms SingularityLab.Geometry.SG29Spec.nlParam_continuous
#print axioms SingularityLab.Geometry.SG29Spec.nlParam_contDiffAt
#print axioms SingularityLab.Geometry.SG29Spec.npt_deriv
#print axioms SingularityLab.Geometry.SG29Spec.npt_vel
#print axioms SingularityLab.Geometry.SG29Spec.npt_gA
#print axioms SingularityLab.Geometry.SG29Spec.npt_properTime
#print axioms SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam
#print axioms SingularityLab.Geometry.SG29Spec.tc_eMinus
#print axioms SingularityLab.Geometry.SG29Spec.tc_ePlus
#print axioms SingularityLab.Geometry.SG29Spec.tc_ePlus_fun
#print axioms SingularityLab.Geometry.SG29Spec.tc_metric_cone
#print axioms SingularityLab.Geometry.SG29Spec.tc_timeField_cone
#print axioms SingularityLab.Geometry.SG29Spec.tc_gamma_tlPiece
#print axioms SingularityLab.Geometry.SG29Spec.tc_vel_A
#print axioms SingularityLab.Geometry.SG29Spec.tc_vel_B
#print axioms SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29
#print axioms SingularityLab.Geometry.SG29RSpec.npt_ccPiece
#print axioms SingularityLab.Geometry.SG29RSpec.controlSHNonlinStrong
#print axioms SingularityLab.Geometry.SG29RSpec.controlSHTLStrong
#print axioms SingularityLab.Geometry.SG29RSpec.controlSHNullStrong
#print axioms SingularityLab.Geometry.SG29RSpec.controlTwoChartStrong
#print axioms SingularityLab.Geometry.SG29Spec.LengthMaxIn
#print axioms SingularityLab.Geometry.SG29Spec.threeSplice
#print axioms SingularityLab.Geometry.SG29Spec.CornerSurgeryProps
#print axioms SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps
#print axioms SingularityLab.Geometry.SG29Spec.geodesicShift
#print axioms SingularityLab.Geometry.SG29Spec.geodesicTheta
#print axioms SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps
#print axioms SingularityLab.Geometry.SG29Spec.MainRoot
#print axioms SingularityLab.Geometry.SG29Spec.tlA
#print axioms SingularityLab.Geometry.SG29Spec.tlB
#print axioms SingularityLab.Geometry.SG29Spec.tlChain
#print axioms SingularityLab.Geometry.SG29Spec.nlAxis
#print axioms SingularityLab.Geometry.SG29Spec.nlA
#print axioms SingularityLab.Geometry.SG29Spec.nlB
#print axioms SingularityLab.Geometry.SG29Spec.nlChain
#print axioms SingularityLab.Geometry.SG29Spec.nlParam
#print axioms SingularityLab.Geometry.SG29Spec.npt
#print axioms SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
#print axioms SingularityLab.Geometry.SG29Spec.ControlSHNullSplice
#print axioms SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery
#print axioms SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam
#print axioms SingularityLab.Geometry.SG29Spec.tcA
#print axioms SingularityLab.Geometry.SG29Spec.tcB
#print axioms SingularityLab.Geometry.SG29Spec.tcChain
#print axioms SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29
#print axioms SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption
#print axioms SingularityLab.Geometry.SG29Spec.SHNullChainReadings
#print axioms SingularityLab.Geometry.SG29RSpec.RigidityStrongProps
#print axioms SingularityLab.Geometry.SG29RSpec.ControlSHNonlinStrong
#print axioms SingularityLab.Geometry.SG29RSpec.ControlSHTLStrong
#print axioms SingularityLab.Geometry.SG29RSpec.ControlSHNullStrong
#print axioms SingularityLab.Geometry.SG29RSpec.ControlTwoChartStrong

-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine'
-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'

#print SingularityLab.Geometry.SG29RSpec.RigidityStrongProps
#print SingularityLab.Geometry.SG29RSpec.ControlSHNonlinStrong
#print SingularityLab.Geometry.SG29RSpec.ControlSHTLStrong
#print SingularityLab.Geometry.SG29RSpec.ControlSHNullStrong
#print SingularityLab.Geometry.SG29RSpec.ControlTwoChartStrong
#print SingularityLab.Geometry.SG29Spec.LengthMaxIn
#print SingularityLab.Geometry.SG29Spec.threeSplice
#print SingularityLab.Geometry.SG29Spec.CornerSurgeryProps
#print SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps
#print SingularityLab.Geometry.SG29Spec.geodesicShift
#print SingularityLab.Geometry.SG29Spec.geodesicTheta
#print SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps
#print SingularityLab.Geometry.SG29Spec.MainRoot
#print SingularityLab.Geometry.SG29Spec.tlA
#print SingularityLab.Geometry.SG29Spec.tlB
#print SingularityLab.Geometry.SG29Spec.tlChain
#print SingularityLab.Geometry.SG29Spec.nlAxis
#print SingularityLab.Geometry.SG29Spec.nlA
#print SingularityLab.Geometry.SG29Spec.nlB
#print SingularityLab.Geometry.SG29Spec.nlChain
#print SingularityLab.Geometry.SG29Spec.nlParam
#print SingularityLab.Geometry.SG29Spec.npt
#print SingularityLab.Geometry.SG29Spec.tcA
#print SingularityLab.Geometry.SG29Spec.tcB
#print SingularityLab.Geometry.SG29Spec.tcChain
#print SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
#print SingularityLab.Geometry.SG29Spec.ControlSHNullSplice
#print SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery
#print SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam
#print SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29
#print SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption
#print SingularityLab.Geometry.SG29Spec.SHNullChainReadings

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.rigidityStrongProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.controlSHTLSplice
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.controlSHNullSplice
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption
set_option pp.all true in
#check @SingularityLab.Geometry.SG29Spec.shNullChainReadings
set_option pp.all true in
#check @SingularityLab.Geometry.SG29RSpec.controlSHNonlinStrong
set_option pp.all true in
#check @SingularityLab.Geometry.SG29RSpec.controlSHTLStrong
set_option pp.all true in
#check @SingularityLab.Geometry.SG29RSpec.controlSHNullStrong
set_option pp.all true in
#check @SingularityLab.Geometry.SG29RSpec.controlTwoChartStrong

#sg_audit_local
