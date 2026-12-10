import SingularityLab

/-!
# SG-27 audit (whole library: SG-01 … SG-27 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg27_dep_check` — dependency layering for the ten SG-27 modules:
   * the **core** (`C2CausalDefs`, `C2CausalCone`, `C2CausalRadial`, `C2CausalPiece`, `C2CausalPW`,
     `C2CausalMain`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`;
     its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-26 `C²` layers, the
     C1 files `SG22Spec` … `SG27Spec`, the matrix-ODE vocabulary, plus — from the frozen
     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed
     metric-independent tools (the old smooth causal-curve, normal-neighbourhood, local-causal,
     exponential, variation, non-maximality and conjugate modules are never reached);
   * the **controls** (`C2CausalCtlHalf`, `C2CausalCtlTwo`) never reach the old smooth
     variation/non-maximality/conjugate/Jacobi/AlongFrame/flow/exp/causal/normal/HP modules nor any
     smooth→`C²` bridge;
   * no SG-27 post-C1 production theorem is stored in an input construction or a C1
     target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the main root calls the SG-26 root, the T₀ ball, the inner radius, the
     single pieces, the finite piecewise comparison and the radial blocks; the causal piece calls the
     timelike perturbation (compact Lipschitz constants from the actual `Dg`) and the timelike piece;
     `Q′` calls Gauss; the radial cone calls norm conservation and intermediate values; the controls
     call the general data.
3. `#sg27_regularity_inputs` — premise input audit of the five general C1 targets.
4. `#print axioms` of every SG-27 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = c9a174a (`SG27Spec.lean`, `SG27CtlSpec.lean`, `C2CausalDefs.lean`, before any main proof) and
   are closed by `audit/SG27Expected.lean`.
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
elab "#sg27_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2CausalDefs,
    `SingularityLab.Geometry.C2CausalCone,
    `SingularityLab.Geometry.C2CausalRadial,
    `SingularityLab.Geometry.C2CausalPiece,
    `SingularityLab.Geometry.C2CausalPW,
    `SingularityLab.Geometry.C2CausalMain,
    `SingularityLab.Geometry.C2CausalCtlHalf,
    `SingularityLab.Geometry.C2CausalCtlTwo,
    `SingularityLab.Geometry.SG27Spec,
    `SingularityLab.Geometry.SG27CtlSpec]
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
  -- (1) the general SG-27 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file and core, the SG-27 C1 file (SG27Spec, C2CausalDefs) and core, the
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
  let coreAll : List Name := [``SingularityLab.Geometry.PWC2,
    ``SingularityLab.Geometry.chartBallSet,
    ``SingularityLab.Geometry.logVec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureCausalC1On,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logQ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRho,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRel0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRelT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CausIn,
    ``SingularityLab.Geometry.SG27Cone.T_ne_of_causal,
    ``SingularityLab.Geometry.SG27Cone.inner_neg_of_timelike,
    ``SingularityLab.Geometry.SG27Cone.inner_nonpos_of_causal,
    ``SingularityLab.Geometry.SG27Cone.parallel_of_inner_zero,
    ``SingularityLab.Geometry.SG27Cone.reverse_cs,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isLorentzian_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timeField_neg_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT.c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC.c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT.coneC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC_time_neg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC_of_c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isClosed_coneC0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isOpen_coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_inner_nonpos,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_inner_neg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_ref,
    ``SingularityLab.Geometry.contDiffAt_chart_of_pref,
    ``SingularityLab.Geometry.contDiffAt_pref_of_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_exp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_mem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ball_r_sub,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_expRead,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_injective,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.qDerivProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ne_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_continuous,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps,
    ``SingularityLab.Geometry.continuousAt_deriv_of_c1,
    ``SingularityLab.Geometry.aeEq_uIoc_of_eqOn_Ioo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_chartSpeedC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRead_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_radial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.eventually_coneT_of_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rho_deriv_nonneg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal,
    ``SingularityLab.Geometry.PWC2.lt,
    ``SingularityLab.Geometry.PWC2.mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1_eventually,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.curveDiffAt_of_c1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_speed,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.continuousOn_speed,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_integrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.cc,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_timelike_causal,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logVec_apply,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expLogProps_mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_T0_ball,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ends,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_piece_aux,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_tlPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRel0_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRho_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalData,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localPieceComparison,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTime,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localPWComparison,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison]
  let ctlAll : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.tlPiece_of_chart,
    ``SingularityLab.Geometry.HalfSpace.chart_symm_chart_h,
    ``SingularityLab.Geometry.HalfSpace.chart_zero_h,
    ``SingularityLab.Geometry.HalfSpace.norm_E4_lt,
    ``SingularityLab.Geometry.HalfSpace.expRead_small,
    ``SingularityLab.Geometry.HalfSpace.mem_ballSet,
    ``SingularityLab.Geometry.HalfSpace.logVec_half,
    ``SingularityLab.Geometry.HalfSpace.log_half,
    ``SingularityLab.Geometry.HalfSpace.metric_half,
    ``SingularityLab.Geometry.HalfSpace.timeField_half,
    ``SingularityLab.Geometry.HalfSpace.line_chart,
    ``SingularityLab.Geometry.HalfSpace.line_data,
    ``SingularityLab.Geometry.HalfSpace.line_tlPiece,
    ``SingularityLab.Geometry.HalfSpace.line_gA,
    ``SingularityLab.Geometry.HalfSpace.line_properTime,
    ``SingularityLab.Geometry.HalfSpace.sigH0_eq,
    ``SingularityLab.Geometry.HalfSpace.sigH1_eq,
    ``SingularityLab.Geometry.HalfSpace.eta_w0,
    ``SingularityLab.Geometry.HalfSpace.eta_w1,
    ``SingularityLab.Geometry.HalfSpace.sqrt_three_quarters,
    ``SingularityLab.Geometry.HalfSpace.sqrt_three_lt,
    ``SingularityLab.Geometry.HalfSpace.norm_comb_le,
    ``SingularityLab.Geometry.HalfSpace.comb_one,
    ``SingularityLab.Geometry.HalfSpace.mem_ballSet_comb,
    ``SingularityLab.Geometry.HalfSpace.controlHalfCorner,
    ``SingularityLab.Geometry.HalfSpace.controlHalfBoundary,
    ``SingularityLab.Geometry.TwoChart.norm_comb01_le,
    ``SingularityLab.Geometry.TwoChart.comb01_zero,
    ``SingularityLab.Geometry.TwoChart.P_comb,
    ``SingularityLab.Geometry.TwoChart.P_zero_t,
    ``SingularityLab.Geometry.TwoChart.eMinus_H0,
    ``SingularityLab.Geometry.TwoChart.ePlus_H0,
    ``SingularityLab.Geometry.TwoChart.mem_ballM,
    ``SingularityLab.Geometry.TwoChart.mem_ballP,
    ``SingularityLab.Geometry.TwoChart.lineT_data,
    ``SingularityLab.Geometry.TwoChart.g_lineT,
    ``SingularityLab.Geometry.TwoChart.g_time_lineT,
    ``SingularityLab.Geometry.TwoChart.a_bounds,
    ``SingularityLab.Geometry.TwoChart.lineT_tlPiece,
    ``SingularityLab.Geometry.TwoChart.lineT_gA,
    ``SingularityLab.Geometry.TwoChart.sigT0_eq,
    ``SingularityLab.Geometry.TwoChart.sigT1_eq,
    ``SingularityLab.Geometry.TwoChart.sqrt_fifteen_sixteenths,
    ``SingularityLab.Geometry.TwoChart.sqrt_fifteen_lt,
    ``SingularityLab.Geometry.TwoChart.pt_le,
    ``SingularityLab.Geometry.TwoChart.gM,
    ``SingularityLab.Geometry.TwoChart.cornerT_in,
    ``SingularityLab.Geometry.TwoChart.cornerT_pieces,
    ``SingularityLab.Geometry.TwoChart.cornerT_gA,
    ``SingularityLab.Geometry.TwoChart.cornerT_properTime,
    ``SingularityLab.Geometry.TwoChart.rootM,
    ``SingularityLab.Geometry.TwoChart.rootP,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartCompare]
  let specAll : List Name := [``SingularityLab.Geometry.SG27Spec.LocalCausalDataProps,
    ``SingularityLab.Geometry.SG27Spec.RadialVelocityProps,
    ``SingularityLab.Geometry.SG27Spec.QDerivProps,
    ``SingularityLab.Geometry.SG27Spec.SinglePieceCausalProps,
    ``SingularityLab.Geometry.SG27Spec.SinglePieceTimelikeProps,
    ``SingularityLab.Geometry.SG27Spec.PWProperTimeProps,
    ``SingularityLab.Geometry.SG27Spec.PWCausalCompareProps,
    ``SingularityLab.Geometry.SG27Spec.PWTimelikeCompareProps,
    ``SingularityLab.Geometry.SG27Spec.LocalConnectProps,
    ``SingularityLab.Geometry.SG27Spec.RadialMaxProps,
    ``SingularityLab.Geometry.SG27Spec.LocalComparisonAt,
    ``SingularityLab.Geometry.SG27Spec.LocalCausalData,
    ``SingularityLab.Geometry.SG27Spec.LocalPieceComparison,
    ``SingularityLab.Geometry.SG27Spec.PWProperTime,
    ``SingularityLab.Geometry.SG27Spec.LocalPWComparison,
    ``SingularityLab.Geometry.SG27Spec.LocalCausalComparison,
    ``SingularityLab.Geometry.SG27Spec.sigH0,
    ``SingularityLab.Geometry.SG27Spec.sigH1,
    ``SingularityLab.Geometry.SG27Spec.cornerH,
    ``SingularityLab.Geometry.SG27Spec.qTH,
    ``SingularityLab.Geometry.SG27Spec.qNH,
    ``SingularityLab.Geometry.SG27Spec.qSH,
    ``SingularityLab.Geometry.SG27Spec.qPH,
    ``SingularityLab.Geometry.SG27Spec.qBH,
    ``SingularityLab.Geometry.SG27Spec.ControlHalfCorner,
    ``SingularityLab.Geometry.SG27Spec.ControlHalfBoundary,
    ``SingularityLab.Geometry.SG27Spec.sigT0,
    ``SingularityLab.Geometry.SG27Spec.sigT1,
    ``SingularityLab.Geometry.SG27Spec.cornerT,
    ``SingularityLab.Geometry.SG27Spec.ControlTwoChartCompare]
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
    `SingularityLab.Geometry.C2CausalCtlTwo]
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
  -- (3) no SG-27 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.SG27Cone.T_ne_of_causal,
    ``SingularityLab.Geometry.SG27Cone.inner_neg_of_timelike,
    ``SingularityLab.Geometry.SG27Cone.inner_nonpos_of_causal,
    ``SingularityLab.Geometry.SG27Cone.parallel_of_inner_zero,
    ``SingularityLab.Geometry.SG27Cone.reverse_cs,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isLorentzian_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timeField_neg_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT.c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC.c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT.coneC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC_time_neg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC_of_c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_c0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isClosed_coneC0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isOpen_coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_inner_nonpos,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_inner_neg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_ref,
    ``SingularityLab.Geometry.contDiffAt_chart_of_pref,
    ``SingularityLab.Geometry.contDiffAt_pref_of_chart,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_exp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_mem,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ball_r_sub,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_expRead,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_injective,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.qDerivProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_hasDerivAt,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_read,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ne_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_continuous,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_target,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps,
    ``SingularityLab.Geometry.continuousAt_deriv_of_c1,
    ``SingularityLab.Geometry.aeEq_uIoc_of_eqOn_Ioo,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_chartSpeedC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expRead_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.log_radial,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.eventually_coneT_of_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.rho_deriv_nonneg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal,
    ``SingularityLab.Geometry.PWC2.lt,
    ``SingularityLab.Geometry.PWC2.mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1_eventually,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.curveDiffAt_of_c1,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_eventuallyEq,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_speed,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.continuousOn_speed,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_congr,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.speed_eqOn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_integrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.cc,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_timelike_causal,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logVec_apply,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.expLogProps_mono,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_T0_ball,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_gA,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ends,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_piece_aux,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_tlPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero_log,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRel0_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRho_self,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalData,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localPieceComparison,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTime,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localPWComparison,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tlPiece_of_chart,
    ``SingularityLab.Geometry.HalfSpace.chart_symm_chart_h,
    ``SingularityLab.Geometry.HalfSpace.chart_zero_h,
    ``SingularityLab.Geometry.HalfSpace.norm_E4_lt,
    ``SingularityLab.Geometry.HalfSpace.expRead_small,
    ``SingularityLab.Geometry.HalfSpace.mem_ballSet,
    ``SingularityLab.Geometry.HalfSpace.logVec_half,
    ``SingularityLab.Geometry.HalfSpace.log_half,
    ``SingularityLab.Geometry.HalfSpace.metric_half,
    ``SingularityLab.Geometry.HalfSpace.timeField_half,
    ``SingularityLab.Geometry.HalfSpace.line_chart,
    ``SingularityLab.Geometry.HalfSpace.line_data,
    ``SingularityLab.Geometry.HalfSpace.line_tlPiece,
    ``SingularityLab.Geometry.HalfSpace.line_gA,
    ``SingularityLab.Geometry.HalfSpace.line_properTime,
    ``SingularityLab.Geometry.HalfSpace.sigH0_eq,
    ``SingularityLab.Geometry.HalfSpace.sigH1_eq,
    ``SingularityLab.Geometry.HalfSpace.eta_w0,
    ``SingularityLab.Geometry.HalfSpace.eta_w1,
    ``SingularityLab.Geometry.HalfSpace.sqrt_three_quarters,
    ``SingularityLab.Geometry.HalfSpace.sqrt_three_lt,
    ``SingularityLab.Geometry.HalfSpace.norm_comb_le,
    ``SingularityLab.Geometry.HalfSpace.comb_one,
    ``SingularityLab.Geometry.HalfSpace.mem_ballSet_comb,
    ``SingularityLab.Geometry.HalfSpace.controlHalfCorner,
    ``SingularityLab.Geometry.HalfSpace.controlHalfBoundary,
    ``SingularityLab.Geometry.TwoChart.norm_comb01_le,
    ``SingularityLab.Geometry.TwoChart.comb01_zero,
    ``SingularityLab.Geometry.TwoChart.P_comb,
    ``SingularityLab.Geometry.TwoChart.P_zero_t,
    ``SingularityLab.Geometry.TwoChart.eMinus_H0,
    ``SingularityLab.Geometry.TwoChart.ePlus_H0,
    ``SingularityLab.Geometry.TwoChart.mem_ballM,
    ``SingularityLab.Geometry.TwoChart.mem_ballP,
    ``SingularityLab.Geometry.TwoChart.lineT_data,
    ``SingularityLab.Geometry.TwoChart.g_lineT,
    ``SingularityLab.Geometry.TwoChart.g_time_lineT,
    ``SingularityLab.Geometry.TwoChart.a_bounds,
    ``SingularityLab.Geometry.TwoChart.lineT_tlPiece,
    ``SingularityLab.Geometry.TwoChart.lineT_gA,
    ``SingularityLab.Geometry.TwoChart.sigT0_eq,
    ``SingularityLab.Geometry.TwoChart.sigT1_eq,
    ``SingularityLab.Geometry.TwoChart.sqrt_fifteen_sixteenths,
    ``SingularityLab.Geometry.TwoChart.sqrt_fifteen_lt,
    ``SingularityLab.Geometry.TwoChart.pt_le,
    ``SingularityLab.Geometry.TwoChart.gM,
    ``SingularityLab.Geometry.TwoChart.cornerT_in,
    ``SingularityLab.Geometry.TwoChart.cornerT_pieces,
    ``SingularityLab.Geometry.TwoChart.cornerT_gA,
    ``SingularityLab.Geometry.TwoChart.cornerT_properTime,
    ``SingularityLab.Geometry.TwoChart.rootM,
    ``SingularityLab.Geometry.TwoChart.rootP,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartCompare]
  for r in [``SingularityLab.Geometry.PWC2,
    ``SingularityLab.Geometry.chartBallSet,
    ``SingularityLab.Geometry.logVec,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.coneC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureCausalC1On,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logQ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRho,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRel0,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.logRelT,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialC,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.CausIn,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls (SG-27): the main root really calls the SG-26 root, the T₀ ball, the inner
  -- radius, the single pieces, the finite piecewise comparison and the radial blocks; the causal
  -- piece calls the timelike perturbation (compact Lipschitz constants via the actual Dg) and the
  -- timelike piece; Q′ calls Gauss; the radial cone calls norm conservation and intermediate
  -- values; the controls call the general data.  (SG-26 wording kept below for the record:) the
  -- SG-26 main root really calls the log, domain, zero-section, radial and
  -- Gauss blocks; the log calls Mathlib's C¹ inverse function theorem (strict-derivative local
  -- homeomorphism, contDiffAt_symm, hasFDerivAt_symm, openness of invertible maps) on the actual
  -- endPair; the tube calls SG-22 locRep_along along the actual constant geodesic and the compact tube
  -- lemma; the zero section calls the actual first variation and the actual linearized spray; the
  -- radial block calls the SG-26 actual affine rescaling and SG-19 maximal uniqueness; Gauss calls the
  -- SG-22 actual variation and the SG-24 actual pairing lemma; the controls call the general roots
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_T0_ball),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare_timelike),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_tlPiece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists, ``SingularityLab.Geometry.LorentzSpacetimeC2.qDerivProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal, ``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal, ``SingularityLab.Geometry.LorentzSpacetimeC2.eventually_coneT_of_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal, ``SingularityLab.Geometry.LorentzSpacetimeC2.rho_deriv_nonneg),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation, ``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants, ``Convex.norm_image_sub_le_of_norm_fderiv_le),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants, ``ContDiffOn.continuousOn_fderiv_of_isOpen),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants, ``IsCompact.exists_isMaxOn),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log, ``SingularityLab.Geometry.LorentzSpacetimeC2.log_radial),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.log_radial, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all, ``intermediate_value_Icc),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm, ``SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ, ``SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_log),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner, ``IsCompact.eventually_forall_of_forall_eventually),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare, ``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone, ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_vel_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone, ``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_integrable),
    (``SingularityLab.Geometry.HalfSpace.controlHalfCorner, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.HalfSpace.controlHalfCorner, ``SingularityLab.Geometry.HalfSpace.controlHalfExp),
    (``SingularityLab.Geometry.HalfSpace.controlHalfCorner, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic),
    (``SingularityLab.Geometry.HalfSpace.controlHalfBoundary, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.HalfSpace.controlHalfBoundary, ``UniqueDiffWithinAt.eq_deriv),
    (``SingularityLab.Geometry.TwoChart.controlTwoChartCompare, ``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists),
    (``SingularityLab.Geometry.TwoChart.controlTwoChartCompare, ``SingularityLab.Geometry.TwoChart.controlTwoChartExp),
    (``SingularityLab.Geometry.TwoChart.controlTwoChartCompare, ``SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add)]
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
  logInfo m!"SG-DEP PASS: SG-27 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 19 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-27 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg27_regularity_inputs" : command => do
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
  -- the five general SG-27 C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, cone-propagation, comparison, causal-relation or regularity input may occur
  -- among the binders.
  let targets : List (Name × Name) := [
    (``SG27Spec.LocalCausalComparison, ``LorentzSpacetimeC2.localCausalComparison),
    (``SG27Spec.LocalCausalData, ``LorentzSpacetimeC2.localCausalData),
    (``SG27Spec.LocalPieceComparison, ``LorentzSpacetimeC2.localPieceComparison),
    (``SG27Spec.PWProperTime, ``LorentzSpacetimeC2.pwProperTime),
    (``SG27Spec.LocalPWComparison, ``LorentzSpacetimeC2.localPWComparison)]
  let ex : List Name := [``SingularityLab.Geometry.HalfSpace.controlHalfCorner,
    ``SingularityLab.Geometry.HalfSpace.controlHalfBoundary,
    ``SingularityLab.Geometry.TwoChart.controlTwoChartCompare]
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
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-27 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-26 property-block / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the binders are only the chart, its atlas membership, the point and its source membership; {nC1} C1Along binders"

#sg_audit

#sg27_dep_check

#sg27_regularity_inputs

#print axioms SingularityLab.Geometry.PWC2
#print axioms SingularityLab.Geometry.chartBallSet
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureCausalC1On
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logQ
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logRho
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logRel0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logRelT
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialC
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
#print axioms SingularityLab.Geometry.SG27Cone.T_ne_of_causal
#print axioms SingularityLab.Geometry.SG27Cone.inner_neg_of_timelike
#print axioms SingularityLab.Geometry.SG27Cone.inner_nonpos_of_causal
#print axioms SingularityLab.Geometry.SG27Cone.parallel_of_inner_zero
#print axioms SingularityLab.Geometry.SG27Cone.reverse_cs
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isLorentzian_target
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.timeField_neg_target
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT.c0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC.c0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT.coneC
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC_time_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC_of_c0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_c0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isClosed_coneC0
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isOpen_coneT
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneC0_inner_nonpos
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT_inner_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.coneT_of_ref
#print axioms SingularityLab.Geometry.contDiffAt_chart_of_pref
#print axioms SingularityLab.Geometry.contDiffAt_pref_of_chart
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.log_exp
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.log_mem
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.log_self
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ball_r_sub
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_expRead
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_injective
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_log
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_log
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.qDerivProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_hasDerivAt
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_read
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_ne_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_continuous
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_target
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps
#print axioms SingularityLab.Geometry.continuousAt_deriv_of_c1
#print axioms SingularityLab.Geometry.aeEq_uIoc_of_eqOn_Ioo
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_chartSpeedC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expRead_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.log_radial
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.eventually_coneT_of_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.rho_deriv_nonneg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal
#print axioms SingularityLab.Geometry.PWC2.lt
#print axioms SingularityLab.Geometry.PWC2.mono
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c1_eventually
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.curveDiffAt_of_c1
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.speed_eventuallyEq
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_speed
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.continuousOn_speed
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.speed_congr
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.speed_eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pw_integrable
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.cc
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pw_timelike_causal
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_coneT
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logVec_apply
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.expLogProps_mono
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_T0_ball
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_gA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_ends
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_piece_aux
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_tlPiece
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero_log
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logRel0_self
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.logRho_self
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.localCausalData
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.localPieceComparison
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTime
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.localPWComparison
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tlPiece_of_chart
#print axioms SingularityLab.Geometry.HalfSpace.chart_symm_chart_h
#print axioms SingularityLab.Geometry.HalfSpace.chart_zero_h
#print axioms SingularityLab.Geometry.HalfSpace.norm_E4_lt
#print axioms SingularityLab.Geometry.HalfSpace.expRead_small
#print axioms SingularityLab.Geometry.HalfSpace.mem_ballSet
#print axioms SingularityLab.Geometry.HalfSpace.logVec_half
#print axioms SingularityLab.Geometry.HalfSpace.log_half
#print axioms SingularityLab.Geometry.HalfSpace.metric_half
#print axioms SingularityLab.Geometry.HalfSpace.timeField_half
#print axioms SingularityLab.Geometry.HalfSpace.line_chart
#print axioms SingularityLab.Geometry.HalfSpace.line_data
#print axioms SingularityLab.Geometry.HalfSpace.line_tlPiece
#print axioms SingularityLab.Geometry.HalfSpace.line_gA
#print axioms SingularityLab.Geometry.HalfSpace.line_properTime
#print axioms SingularityLab.Geometry.HalfSpace.sigH0_eq
#print axioms SingularityLab.Geometry.HalfSpace.sigH1_eq
#print axioms SingularityLab.Geometry.HalfSpace.eta_w0
#print axioms SingularityLab.Geometry.HalfSpace.eta_w1
#print axioms SingularityLab.Geometry.HalfSpace.sqrt_three_quarters
#print axioms SingularityLab.Geometry.HalfSpace.sqrt_three_lt
#print axioms SingularityLab.Geometry.HalfSpace.norm_comb_le
#print axioms SingularityLab.Geometry.HalfSpace.comb_one
#print axioms SingularityLab.Geometry.HalfSpace.mem_ballSet_comb
#print axioms SingularityLab.Geometry.HalfSpace.controlHalfCorner
#print axioms SingularityLab.Geometry.HalfSpace.controlHalfBoundary
#print axioms SingularityLab.Geometry.TwoChart.norm_comb01_le
#print axioms SingularityLab.Geometry.TwoChart.comb01_zero
#print axioms SingularityLab.Geometry.TwoChart.P_comb
#print axioms SingularityLab.Geometry.TwoChart.P_zero_t
#print axioms SingularityLab.Geometry.TwoChart.eMinus_H0
#print axioms SingularityLab.Geometry.TwoChart.ePlus_H0
#print axioms SingularityLab.Geometry.TwoChart.mem_ballM
#print axioms SingularityLab.Geometry.TwoChart.mem_ballP
#print axioms SingularityLab.Geometry.TwoChart.lineT_data
#print axioms SingularityLab.Geometry.TwoChart.g_lineT
#print axioms SingularityLab.Geometry.TwoChart.g_time_lineT
#print axioms SingularityLab.Geometry.TwoChart.a_bounds
#print axioms SingularityLab.Geometry.TwoChart.lineT_tlPiece
#print axioms SingularityLab.Geometry.TwoChart.lineT_gA
#print axioms SingularityLab.Geometry.TwoChart.sigT0_eq
#print axioms SingularityLab.Geometry.TwoChart.sigT1_eq
#print axioms SingularityLab.Geometry.TwoChart.sqrt_fifteen_sixteenths
#print axioms SingularityLab.Geometry.TwoChart.sqrt_fifteen_lt
#print axioms SingularityLab.Geometry.TwoChart.pt_le
#print axioms SingularityLab.Geometry.TwoChart.gM
#print axioms SingularityLab.Geometry.TwoChart.cornerT_in
#print axioms SingularityLab.Geometry.TwoChart.cornerT_pieces
#print axioms SingularityLab.Geometry.TwoChart.cornerT_gA
#print axioms SingularityLab.Geometry.TwoChart.cornerT_properTime
#print axioms SingularityLab.Geometry.TwoChart.rootM
#print axioms SingularityLab.Geometry.TwoChart.rootP
#print axioms SingularityLab.Geometry.TwoChart.controlTwoChartCompare
#print axioms SingularityLab.Geometry.SG27Spec.LocalCausalDataProps
#print axioms SingularityLab.Geometry.SG27Spec.RadialVelocityProps
#print axioms SingularityLab.Geometry.SG27Spec.QDerivProps
#print axioms SingularityLab.Geometry.SG27Spec.SinglePieceCausalProps
#print axioms SingularityLab.Geometry.SG27Spec.SinglePieceTimelikeProps
#print axioms SingularityLab.Geometry.SG27Spec.PWProperTimeProps
#print axioms SingularityLab.Geometry.SG27Spec.PWCausalCompareProps
#print axioms SingularityLab.Geometry.SG27Spec.PWTimelikeCompareProps
#print axioms SingularityLab.Geometry.SG27Spec.LocalConnectProps
#print axioms SingularityLab.Geometry.SG27Spec.RadialMaxProps
#print axioms SingularityLab.Geometry.SG27Spec.LocalComparisonAt
#print axioms SingularityLab.Geometry.SG27Spec.LocalCausalData
#print axioms SingularityLab.Geometry.SG27Spec.LocalPieceComparison
#print axioms SingularityLab.Geometry.SG27Spec.PWProperTime
#print axioms SingularityLab.Geometry.SG27Spec.LocalPWComparison
#print axioms SingularityLab.Geometry.SG27Spec.LocalCausalComparison
#print axioms SingularityLab.Geometry.SG27Spec.sigH0
#print axioms SingularityLab.Geometry.SG27Spec.sigH1
#print axioms SingularityLab.Geometry.SG27Spec.cornerH
#print axioms SingularityLab.Geometry.SG27Spec.qTH
#print axioms SingularityLab.Geometry.SG27Spec.qNH
#print axioms SingularityLab.Geometry.SG27Spec.qSH
#print axioms SingularityLab.Geometry.SG27Spec.qPH
#print axioms SingularityLab.Geometry.SG27Spec.qBH
#print axioms SingularityLab.Geometry.SG27Spec.ControlHalfCorner
#print axioms SingularityLab.Geometry.SG27Spec.ControlHalfBoundary
#print axioms SingularityLab.Geometry.SG27Spec.sigT0
#print axioms SingularityLab.Geometry.SG27Spec.sigT1
#print axioms SingularityLab.Geometry.SG27Spec.cornerT
#print axioms SingularityLab.Geometry.SG27Spec.ControlTwoChartCompare

-- no #print axioms request (axiom-free; empty closure checked by #sg_audit): SingularityLab.Geometry.logVec

#print SingularityLab.Geometry.PWC2
#print SingularityLab.Geometry.chartBallSet
#print SingularityLab.Geometry.logVec
#print SingularityLab.Geometry.LorentzSpacetimeC2.coneT
#print SingularityLab.Geometry.LorentzSpacetimeC2.coneC0
#print SingularityLab.Geometry.LorentzSpacetimeC2.coneC
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureCausalC1On
#print SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
#print SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
#print SingularityLab.Geometry.LorentzSpacetimeC2.logQ
#print SingularityLab.Geometry.LorentzSpacetimeC2.logRho
#print SingularityLab.Geometry.LorentzSpacetimeC2.logRel0
#print SingularityLab.Geometry.LorentzSpacetimeC2.logRelT
#print SingularityLab.Geometry.LorentzSpacetimeC2.radialC
#print SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
#print SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
#print SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2
#print SingularityLab.Geometry.SG27Spec.LocalCausalDataProps
#print SingularityLab.Geometry.SG27Spec.RadialVelocityProps
#print SingularityLab.Geometry.SG27Spec.QDerivProps
#print SingularityLab.Geometry.SG27Spec.SinglePieceCausalProps
#print SingularityLab.Geometry.SG27Spec.SinglePieceTimelikeProps
#print SingularityLab.Geometry.SG27Spec.PWProperTimeProps
#print SingularityLab.Geometry.SG27Spec.PWCausalCompareProps
#print SingularityLab.Geometry.SG27Spec.PWTimelikeCompareProps
#print SingularityLab.Geometry.SG27Spec.LocalConnectProps
#print SingularityLab.Geometry.SG27Spec.RadialMaxProps
#print SingularityLab.Geometry.SG27Spec.LocalComparisonAt
#print SingularityLab.Geometry.SG27Spec.LocalCausalData
#print SingularityLab.Geometry.SG27Spec.LocalPieceComparison
#print SingularityLab.Geometry.SG27Spec.PWProperTime
#print SingularityLab.Geometry.SG27Spec.LocalPWComparison
#print SingularityLab.Geometry.SG27Spec.LocalCausalComparison
#print SingularityLab.Geometry.SG27Spec.sigH0
#print SingularityLab.Geometry.SG27Spec.sigH1
#print SingularityLab.Geometry.SG27Spec.cornerH
#print SingularityLab.Geometry.SG27Spec.qTH
#print SingularityLab.Geometry.SG27Spec.qNH
#print SingularityLab.Geometry.SG27Spec.qSH
#print SingularityLab.Geometry.SG27Spec.qPH
#print SingularityLab.Geometry.SG27Spec.qBH
#print SingularityLab.Geometry.SG27Spec.ControlHalfCorner
#print SingularityLab.Geometry.SG27Spec.ControlHalfBoundary
#print SingularityLab.Geometry.SG27Spec.sigT0
#print SingularityLab.Geometry.SG27Spec.sigT1
#print SingularityLab.Geometry.SG27Spec.cornerT
#print SingularityLab.Geometry.SG27Spec.ControlTwoChartCompare

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.localCausalData
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.localPieceComparison
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTime
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.localPWComparison
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.eventually_coneT_of_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.rho_deriv_nonneg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.log_radial
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_log
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.qDerivProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_hasDerivAt
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_ne_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pw_integrable
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pw_properTime_add
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTime_congr_piece
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_cone
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_chart_coneT
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_T0_ball
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.expLogProps_mono
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_gA
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_tlPiece
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero_log
set_option pp.all true in
#check @SingularityLab.Geometry.SG27Cone.T_ne_of_causal
set_option pp.all true in
#check @SingularityLab.Geometry.SG27Cone.inner_neg_of_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.SG27Cone.inner_nonpos_of_causal
set_option pp.all true in
#check @SingularityLab.Geometry.SG27Cone.parallel_of_inner_zero
set_option pp.all true in
#check @SingularityLab.Geometry.SG27Cone.reverse_cs
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.controlHalfCorner
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.controlHalfBoundary
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.controlTwoChartCompare
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tlPiece_of_chart
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.log_half
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.expRead_small
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.line_tlPiece
set_option pp.all true in
#check @SingularityLab.Geometry.HalfSpace.line_properTime
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.rootM
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.rootP
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.cornerT_pieces
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.cornerT_in
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.cornerT_gA
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.cornerT_properTime
set_option pp.all true in
#check @SingularityLab.Geometry.TwoChart.lineT_tlPiece

#sg_audit_local
