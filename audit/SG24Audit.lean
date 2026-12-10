import SingularityLab

/-!
# SG-24 audit (whole library: SG-01 … SG-24 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg24_dep_check` — dependency layering for the eleven SG-24 modules:
   * the **core** (`C2ConjDefs`, `C2ConjAlong`, `C2ConjIndex`, `C2ConjFree`, `C2ConjMain`) reaches
     neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie in
     the Lorentz/Koszul algebra, the SG-17 … SG-23 `C²` layers, the C1 files `SG23Spec`/`SG24Spec`,
     the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/
     `ParamIntegral` modules — only the listed metric-independent tools (the old smooth
     second/length variation, non-maximality, conjugate and index-form modules are never reached);
   * the **controls** (`C2ConjCtlPW`, `C2ConjCtlTwo`, `C2ConjCtlHalf`) never reach the old smooth
     SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm/Jacobi/AlongFrame/flow/exp/HP
     modules; only the plane-wave controls use the one-way smooth→`C²` bridge;
   * the **bridge** `C2ConjBridge` (smooth ↔ `C²` conjugacy) reaches no old smooth variation /
     non-maximality / focal / index-form / flow / exp / causal / HP module;
   * no SG-24 post-C1 production theorem is stored in an input construction, an internal
     construction or a C1 target/property block;
   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;
   * positive controls: the main root calls the broken-Jacobi index, the splice and the actual
     parallel transport; the index calls the SG-20 product rule, chart dictionaries, double-initial-
     value uniqueness, the C² tidal symmetry and the Lorentz positivity; the splice calls the SG-23
     general root/tube/proper-time tools and `lt_of_deriv2_pos`; the controls call the general roots.
3. `#sg24_regularity_inputs` — premise input audit of the seven general C1 targets.
4. `#print axioms` of every SG-24 declaration whose name has no apostrophe, `#print` of the
   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at
   C1 = 63a9a48 (`SG24Spec.lean`, `SG24CtlSpec.lean`, `C2ConjDefs.lean`, before any main proof) and
   are closed by `audit/SG24Expected.lean`.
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
elab "#sg24_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2ConjDefs,
    `SingularityLab.Geometry.C2ConjAlong,
    `SingularityLab.Geometry.C2ConjIndex,
    `SingularityLab.Geometry.C2ConjFree,
    `SingularityLab.Geometry.C2ConjMain,
    `SingularityLab.Geometry.C2ConjCtlPW,
    `SingularityLab.Geometry.C2ConjCtlTwo,
    `SingularityLab.Geometry.C2ConjCtlHalf,
    `SingularityLab.Geometry.C2ConjBridge,
    `SingularityLab.Geometry.SG24Spec,
    `SingularityLab.Geometry.SG24CtlSpec]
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
  -- (1) the general SG-24 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file (SG24Spec, C2ConjDefs) and core, the
  -- matrix-ODE vocabulary, and -- from the frozen modules `Spacetime`/`Along`/`AlongODE`/`Frame`/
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
  let coreAll : List Name := [``SingularityLab.Geometry.conjBump,
    ``SingularityLab.Geometry.conjCorrector,
    ``SingularityLab.Geometry.conjEps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal,
    ``SingularityLab.Geometry.jacobiParallelC1,
    ``SingularityLab.Geometry.jacobiTangentAffine,
    ``SingularityLab.Geometry.conjugateOrthogonal,
    ``SingularityLab.Geometry.rep_fsmul,
    ``SingularityLab.Geometry.rep_add_smul,
    ``SingularityLab.Geometry.c1Along_fsmul,
    ``SingularityLab.Geometry.c1Along_add_smul,
    ``SingularityLab.Geometry.c1Along_smul,
    ``SingularityLab.Geometry.C1Along.alongDiffAt,
    ``SingularityLab.Geometry.contDiff_conjBump,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi,
    ``SingularityLab.Geometry.brokenJacobiIndex,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps,
    ``SingularityLab.Geometry.timelikeFreeVariation,
    ``SingularityLab.Geometry.timelikeSplice,
    ``SingularityLab.Geometry.rep_zero_field,
    ``SingularityLab.Geometry.c1Along_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic,
    ``SingularityLab.Geometry.conjugateLonger]
  let ctlAll : List Name := [``SingularityLab.Geometry.PlaneWave.covDA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_jPW,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi,
    ``SingularityLab.Geometry.PlaneWave.ev_two_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_pi,
    ``SingularityLab.Geometry.PlaneWave.pw_conj,
    ``SingularityLab.Geometry.PlaneWave.pw_unit,
    ``SingularityLab.Geometry.PlaneWave.pw_fut,
    ``SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw,
    ``SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine,
    ``SingularityLab.Geometry.PlaneWave.famPW_eq,
    ``SingularityLab.Geometry.PlaneWave.radialVar_jPW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_jPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW,
    ``SingularityLab.Geometry.PlaneWave.vel_famPW,
    ``SingularityLab.Geometry.PlaneWave.energy_jPW,
    ``SingularityLab.Geometry.PlaneWave.future_famPW,
    ``SingularityLab.Geometry.controlPWConjugate,
    ``SingularityLab.Geometry.negativeEndConjugate,
    ``SingularityLab.Geometry.controlTwoChartSplice,
    ``SingularityLab.Geometry.flat_jacobi_zero,
    ``SingularityLab.Geometry.negativeFlatNoConjugate]
  let specAll : List Name := [``SingularityLab.Geometry.SG24Spec.ConjugateBridge,
    ``SingularityLab.Geometry.SG24Spec.JacobiParallelC1,
    ``SingularityLab.Geometry.SG24Spec.JacobiTangentAffine,
    ``SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal,
    ``SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex,
    ``SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps,
    ``SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation,
    ``SingularityLab.Geometry.SG24Spec.SpliceProps,
    ``SingularityLab.Geometry.SG24Spec.TimelikeSplice,
    ``SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps,
    ``SingularityLab.Geometry.SG24Spec.ConjugateLonger,
    ``SingularityLab.Geometry.SG24Spec.jPW,
    ``SingularityLab.Geometry.SG24Spec.famPW,
    ``SingularityLab.Geometry.SG24Spec.ControlPWConjugate,
    ``SingularityLab.Geometry.SG24Spec.NegativeEndConjugate,
    ``SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice,
    ``SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate]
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
  -- old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP; except the plane-wave controls (one-way
  -- smooth→C² bridge over the frozen smooth plane wave permitted), they stay inside core + SG-17 …
  -- SG-23 layers + their targets (StrictC2, TwoChart, two-chart control modules, the frozen pointwise
  -- Minkowski form, the SG-22 half-space input, the SG-23 controls) + reuse list, with no bridge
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
  let pwAll : List Name := [``SingularityLab.Geometry.PlaneWave.covDA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_jPW,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi,
    ``SingularityLab.Geometry.PlaneWave.ev_two_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_pi,
    ``SingularityLab.Geometry.PlaneWave.pw_conj,
    ``SingularityLab.Geometry.PlaneWave.pw_unit,
    ``SingularityLab.Geometry.PlaneWave.pw_fut,
    ``SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw,
    ``SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine,
    ``SingularityLab.Geometry.PlaneWave.famPW_eq,
    ``SingularityLab.Geometry.PlaneWave.radialVar_jPW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_jPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW,
    ``SingularityLab.Geometry.PlaneWave.vel_famPW,
    ``SingularityLab.Geometry.PlaneWave.energy_jPW,
    ``SingularityLab.Geometry.PlaneWave.future_famPW,
    ``SingularityLab.Geometry.controlPWConjugate,
    ``SingularityLab.Geometry.negativeEndConjugate]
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
    `SingularityLab.Geometry.C2ConjCtlPW,
    `SingularityLab.Geometry.C2ConjCtlTwo,
    `SingularityLab.Geometry.C2ConjCtlHalf]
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
  -- (2b) the smooth↔C² conjugacy bridge may reach the smooth layer (its statement is about the
  -- smooth predicate) but never the old smooth variation/non-maximality/focal/index-form/flow/exp/
  -- causal/HP modules
  let bridgeBannedMods : List Name := [`SingularityLab.Geometry.SecondVariation,
    `SingularityLab.Geometry.LengthVariation,
    `SingularityLab.Geometry.NonMaximal,
    `SingularityLab.Geometry.ConjugateNonMax,
    `SingularityLab.Geometry.NullNonMax,
    `SingularityLab.Geometry.Focal,
    `SingularityLab.Geometry.IndexForm,
    `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.GeodesicFamily,
    `SingularityLab.Geometry.GeodesicFamilyP,
    `SingularityLab.Geometry.ExpMap,
    `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP,
    `SingularityLab.Geometry.Causal,
    `SingularityLab.Geometry.CausalCurve,
    `SingularityLab.Analysis.FlowSmooth,
    `SingularityLab.Analysis.Nemytskii]
  let bridgeAll : List Name := [``SingularityLab.Geometry.conjugateBridge]
  for r in bridgeAll do
    let (ds, _, _) := sgDepsMod env r
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if bridgeBannedMods.contains m then
            throwError m!"SG-DEP FAIL: bridge constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: bridge constant {r} reaches audit-local {n}"
  -- (3) no SG-24 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := [``SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal,
    ``SingularityLab.Geometry.jacobiParallelC1,
    ``SingularityLab.Geometry.jacobiTangentAffine,
    ``SingularityLab.Geometry.conjugateOrthogonal,
    ``SingularityLab.Geometry.rep_fsmul,
    ``SingularityLab.Geometry.rep_add_smul,
    ``SingularityLab.Geometry.c1Along_fsmul,
    ``SingularityLab.Geometry.c1Along_add_smul,
    ``SingularityLab.Geometry.c1Along_smul,
    ``SingularityLab.Geometry.C1Along.alongDiffAt,
    ``SingularityLab.Geometry.contDiff_conjBump,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi,
    ``SingularityLab.Geometry.brokenJacobiIndex,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps,
    ``SingularityLab.Geometry.timelikeFreeVariation,
    ``SingularityLab.Geometry.timelikeSplice,
    ``SingularityLab.Geometry.rep_zero_field,
    ``SingularityLab.Geometry.c1Along_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic,
    ``SingularityLab.Geometry.conjugateLonger,
    ``SingularityLab.Geometry.PlaneWave.covDA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.riemA_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2,
    ``SingularityLab.Geometry.PlaneWave.covDA_jPW,
    ``SingularityLab.Geometry.PlaneWave.riemA_jPW,
    ``SingularityLab.Geometry.PlaneWave.jPW_jacobi,
    ``SingularityLab.Geometry.PlaneWave.ev_two_ne_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_zero,
    ``SingularityLab.Geometry.PlaneWave.jPW_pi,
    ``SingularityLab.Geometry.PlaneWave.pw_conj,
    ``SingularityLab.Geometry.PlaneWave.pw_unit,
    ``SingularityLab.Geometry.PlaneWave.pw_fut,
    ``SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw,
    ``SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine,
    ``SingularityLab.Geometry.PlaneWave.famPW_eq,
    ``SingularityLab.Geometry.PlaneWave.radialVar_jPW,
    ``SingularityLab.Geometry.PlaneWave.radialSlice_jPW,
    ``SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW,
    ``SingularityLab.Geometry.PlaneWave.vel_famPW,
    ``SingularityLab.Geometry.PlaneWave.energy_jPW,
    ``SingularityLab.Geometry.PlaneWave.future_famPW,
    ``SingularityLab.Geometry.controlPWConjugate,
    ``SingularityLab.Geometry.negativeEndConjugate,
    ``SingularityLab.Geometry.controlTwoChartSplice,
    ``SingularityLab.Geometry.flat_jacobi_zero,
    ``SingularityLab.Geometry.negativeFlatNoConjugate,
    ``SingularityLab.Geometry.conjugateBridge]
  for r in [``SingularityLab.Geometry.conjBump,
    ``SingularityLab.Geometry.conjCorrector,
    ``SingularityLab.Geometry.conjEps,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity] ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {r} reaches the production theorem {hits}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  -- (5) positive controls: the general SG-24 roots really call the broken-Jacobi index, the splice,
  -- the actual parallel transport, the SG-20 chart dictionaries/first-order Jacobi system/product
  -- rule/double-initial-value uniqueness, the C² tidal symmetry, the Lorentz positivity, the SG-23
  -- general root/tube/proper-time tools and lt_of_deriv2_pos; the controls call the general roots
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.conjugateLonger, ``SingularityLab.Geometry.brokenJacobiIndex),
    (``SingularityLab.Geometry.conjugateLonger, ``SingularityLab.Geometry.timelikeSplice),
    (``SingularityLab.Geometry.conjugateLonger, ``SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong),
    (``SingularityLab.Geometry.conjugateLonger, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field, ``SingularityLab.Geometry.LorentzSpacetimeC2.radialVar_of_zero),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel),
    (``SingularityLab.Geometry.brokenJacobiIndex, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.gA_const),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul, ``SingularityLab.Geometry.LorentzMetricC2.tidal_form_symm),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable, ``SingularityLab.Geometry.radialSecondVariation),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal, ``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal, ``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal, ``SingularityLab.Geometry.IsLorentzian.pos_of_perp_timelike),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine, ``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine, ``SingularityLab.Geometry.LorentzMetricC2.g_riem_tangent),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi, ``SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi, ``SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.hasDerivAt_sys),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel, ``SingularityLab.Geometry.LorentzSpacetimeC2.parallelAt_iff_chart),
    (``SingularityLab.Geometry.timelikeSplice, ``SingularityLab.Geometry.timelikeFreeVariation),
    (``SingularityLab.Geometry.timelikeSplice, ``SingularityLab.Analysis.lt_of_deriv2_pos),
    (``SingularityLab.Geometry.timelikeFreeVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps),
    (``SingularityLab.Geometry.timelikeFreeVariation, ``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.future_tube),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.gPU_zero_eq_zero),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps, ``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps, ``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv),
    (``SingularityLab.Geometry.controlPWConjugate, ``SingularityLab.Geometry.conjugateLonger),
    (``SingularityLab.Geometry.controlPWConjugate, ``SingularityLab.Geometry.PlaneWave.pw_conj),
    (``SingularityLab.Geometry.PlaneWave.pw_conj, ``SingularityLab.Geometry.PlaneWave.jPW_jacobi),
    (``SingularityLab.Geometry.PlaneWave.jPW_jacobi, ``SingularityLab.Geometry.PlaneWave.riemA_pw_e2),
    (``SingularityLab.Geometry.PlaneWave.riemA_pw_e2, ``SingularityLab.Geometry.PlaneWave.riem_eq),
    (``SingularityLab.Geometry.PlaneWave.covDA_pw_e2, ``SingularityLab.Geometry.PlaneWave.Γ_axis),
    (``SingularityLab.Geometry.negativeEndConjugate, ``SingularityLab.Geometry.timelikeSecondVariation),
    (``SingularityLab.Geometry.negativeEndConjugate, ``SingularityLab.Geometry.PlaneWave.radialVar_jPW),
    (``SingularityLab.Geometry.PlaneWave.radialVar_jPW, ``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec),
    (``SingularityLab.Geometry.PlaneWave.radialVar_jPW, ``SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine),
    (``SingularityLab.Geometry.controlTwoChartSplice, ``SingularityLab.Geometry.timelikeSplice),
    (``SingularityLab.Geometry.controlTwoChartSplice, ``SingularityLab.Geometry.control_twoChart),
    (``SingularityLab.Geometry.negativeFlatNoConjugate, ``SingularityLab.Geometry.flat_jacobi_zero),
    (``SingularityLab.Geometry.conjugateBridge, ``SingularityLab.Geometry.LorentzSpacetime.toC2_isJacobiAlong_iff),
    (``SingularityLab.Geometry.conjugateBridge, ``SingularityLab.Geometry.LorentzSpacetime.toC2_isSpacetimeGeodesic_iff)]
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
  logInfo m!"SG-DEP PASS: SG-24 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: {reusedCore.size}, all on the reuse list; Lorentz/LeviCivita algebra constants: {frozenCore.size}); {ctlAll.length} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls ({pwAll.length} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-23 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {bridgeAll.length} bridge constants reach no old smooth variation / non-maximality / focal / index-form / flow / exp / causal / HP module; 6 constructions and {specAll.length} C1 targets/blocks/inputs store no SG-24 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {pos.length} positive calls"


open SingularityLab.Geometry in
elab "#sg24_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.indexForm, ``LorentzSpacetimeC2.indexBilin, ``SG24Spec.ProperTimeFreeProps,
    ``SG24Spec.SpliceProps, ``SG24Spec.PiecewiseLongerProps, ``conjEps, ``conjCorrector,
    ``conjBump]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets); the smooth↔C² bridge target is not a
  -- general C² root and is audited by `#sg24_dep_check` (2b)
  let targets : List (Name × Name) := [(``SG24Spec.ConjugateLonger, ``conjugateLonger),
    (``SG24Spec.BrokenJacobiIndex, ``brokenJacobiIndex),
    (``SG24Spec.TimelikeSplice, ``timelikeSplice),
    (``SG24Spec.TimelikeFreeVariation, ``timelikeFreeVariation),
    (``SG24Spec.ConjugateOrthogonal, ``conjugateOrthogonal),
    (``SG24Spec.JacobiParallelC1, ``jacobiParallelC1),
    (``SG24Spec.JacobiTangentAffine, ``jacobiTangentAffine)]
  let ex : List Name := [``SingularityLab.Geometry.controlPWConjugate,
    ``SingularityLab.Geometry.negativeEndConjugate,
    ``SingularityLab.Geometry.controlTwoChartSplice,
    ``SingularityLab.Geometry.negativeFlatNoConjugate]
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
          else if hd == ``Ne then cls := "nontriviality D_tJ(t₀) ≠ 0"
          else if hd == ``LE.le then cls := "order of the parameters (degenerate first piece allowed)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))"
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
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-24 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23 or SG-24 property-block / LocRep / famC / radial-family / energy / proper-time / index / corrector premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {nC1} C1Along binders (single-piece and splice targets); the conjugacy input is the pure C² predicate or the actual Jacobi witness"

#sg_audit

#sg24_dep_check

#sg24_regularity_inputs

#print axioms SingularityLab.Geometry.conjBump
#print axioms SingularityLab.Geometry.conjCorrector
#print axioms SingularityLab.Geometry.conjEps
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal
#print axioms SingularityLab.Geometry.jacobiParallelC1
#print axioms SingularityLab.Geometry.jacobiTangentAffine
#print axioms SingularityLab.Geometry.conjugateOrthogonal
#print axioms SingularityLab.Geometry.rep_fsmul
#print axioms SingularityLab.Geometry.rep_add_smul
#print axioms SingularityLab.Geometry.c1Along_fsmul
#print axioms SingularityLab.Geometry.c1Along_add_smul
#print axioms SingularityLab.Geometry.c1Along_smul
#print axioms SingularityLab.Geometry.C1Along.alongDiffAt
#print axioms SingularityLab.Geometry.contDiff_conjBump
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi
#print axioms SingularityLab.Geometry.brokenJacobiIndex
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps
#print axioms SingularityLab.Geometry.timelikeFreeVariation
#print axioms SingularityLab.Geometry.timelikeSplice
#print axioms SingularityLab.Geometry.rep_zero_field
#print axioms SingularityLab.Geometry.c1Along_zero_field
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic
#print axioms SingularityLab.Geometry.conjugateLonger
#print axioms SingularityLab.Geometry.PlaneWave.covDA_pw_e2
#print axioms SingularityLab.Geometry.PlaneWave.riemA_pw_e2
#print axioms SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2
#print axioms SingularityLab.Geometry.PlaneWave.covDA_jPW
#print axioms SingularityLab.Geometry.PlaneWave.riemA_jPW
#print axioms SingularityLab.Geometry.PlaneWave.jPW_jacobi
#print axioms SingularityLab.Geometry.PlaneWave.ev_two_ne_zero
#print axioms SingularityLab.Geometry.PlaneWave.jPW_zero
#print axioms SingularityLab.Geometry.PlaneWave.jPW_pi
#print axioms SingularityLab.Geometry.PlaneWave.pw_conj
#print axioms SingularityLab.Geometry.PlaneWave.pw_unit
#print axioms SingularityLab.Geometry.PlaneWave.pw_fut
#print axioms SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw
#print axioms SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine
#print axioms SingularityLab.Geometry.PlaneWave.famPW_eq
#print axioms SingularityLab.Geometry.PlaneWave.radialVar_jPW
#print axioms SingularityLab.Geometry.PlaneWave.radialSlice_jPW
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW
#print axioms SingularityLab.Geometry.PlaneWave.vel_famPW
#print axioms SingularityLab.Geometry.PlaneWave.energy_jPW
#print axioms SingularityLab.Geometry.PlaneWave.future_famPW
#print axioms SingularityLab.Geometry.controlPWConjugate
#print axioms SingularityLab.Geometry.negativeEndConjugate
#print axioms SingularityLab.Geometry.controlTwoChartSplice
#print axioms SingularityLab.Geometry.flat_jacobi_zero
#print axioms SingularityLab.Geometry.negativeFlatNoConjugate
#print axioms SingularityLab.Geometry.conjugateBridge
#print axioms SingularityLab.Geometry.SG24Spec.ConjugateBridge
#print axioms SingularityLab.Geometry.SG24Spec.JacobiParallelC1
#print axioms SingularityLab.Geometry.SG24Spec.JacobiTangentAffine
#print axioms SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal
#print axioms SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex
#print axioms SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps
#print axioms SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation
#print axioms SingularityLab.Geometry.SG24Spec.SpliceProps
#print axioms SingularityLab.Geometry.SG24Spec.TimelikeSplice
#print axioms SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps
#print axioms SingularityLab.Geometry.SG24Spec.ConjugateLonger
#print axioms SingularityLab.Geometry.SG24Spec.jPW
#print axioms SingularityLab.Geometry.SG24Spec.famPW
#print axioms SingularityLab.Geometry.SG24Spec.ControlPWConjugate
#print axioms SingularityLab.Geometry.SG24Spec.NegativeEndConjugate
#print axioms SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice
#print axioms SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate


#print SingularityLab.Geometry.conjBump
#print SingularityLab.Geometry.conjCorrector
#print SingularityLab.Geometry.conjEps
#print SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong
#print SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin
#print SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity
#print SingularityLab.Geometry.SG24Spec.ConjugateBridge
#print SingularityLab.Geometry.SG24Spec.JacobiParallelC1
#print SingularityLab.Geometry.SG24Spec.JacobiTangentAffine
#print SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal
#print SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex
#print SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps
#print SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation
#print SingularityLab.Geometry.SG24Spec.SpliceProps
#print SingularityLab.Geometry.SG24Spec.TimelikeSplice
#print SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps
#print SingularityLab.Geometry.SG24Spec.ConjugateLonger
#print SingularityLab.Geometry.SG24Spec.jPW
#print SingularityLab.Geometry.SG24Spec.famPW
#print SingularityLab.Geometry.SG24Spec.ControlPWConjugate
#print SingularityLab.Geometry.SG24Spec.NegativeEndConjugate
#print SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice
#print SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.conjugateLonger
set_option pp.all true in
#check @SingularityLab.Geometry.brokenJacobiIndex
set_option pp.all true in
#check @SingularityLab.Geometry.timelikeSplice
set_option pp.all true in
#check @SingularityLab.Geometry.timelikeFreeVariation
set_option pp.all true in
#check @SingularityLab.Geometry.jacobiParallelC1
set_option pp.all true in
#check @SingularityLab.Geometry.jacobiTangentAffine
set_option pp.all true in
#check @SingularityLab.Geometry.conjugateOrthogonal
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.rep_fsmul
set_option pp.all true in
#check @SingularityLab.Geometry.rep_add_smul
set_option pp.all true in
#check @SingularityLab.Geometry.c1Along_fsmul
set_option pp.all true in
#check @SingularityLab.Geometry.c1Along_add_smul
set_option pp.all true in
#check @SingularityLab.Geometry.c1Along_smul
set_option pp.all true in
#check @SingularityLab.Geometry.C1Along.alongDiffAt
set_option pp.all true in
#check @SingularityLab.Geometry.contDiff_conjBump
set_option pp.all true in
#check @SingularityLab.Geometry.rep_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.c1Along_zero_field
set_option pp.all true in
#check @SingularityLab.Geometry.controlPWConjugate
set_option pp.all true in
#check @SingularityLab.Geometry.negativeEndConjugate
set_option pp.all true in
#check @SingularityLab.Geometry.controlTwoChartSplice
set_option pp.all true in
#check @SingularityLab.Geometry.negativeFlatNoConjugate
set_option pp.all true in
#check @SingularityLab.Geometry.conjugateBridge
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.covDA_pw_e2
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.riemA_pw_e2
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.jPW_jacobi
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.pw_conj
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.radialVar_jPW
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.energy_jPW
set_option pp.all true in
#check @SingularityLab.Geometry.flat_jacobi_zero

#sg_audit_local
