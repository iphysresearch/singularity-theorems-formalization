import SingularityLab

/-!
# SG-31 audit (whole library: SG-01 … SG-31 modules)

1. `#sg_audit` — whole-library constant enumeration, closures, elision classification.
2. `#sg31_dep_check` — dependency layering of the nine SG-31 modules: the core never reaches
   the smooth layer, the C1 constructions/targets store no production theorem, and
   `LorentzSpacetimeC2` keeps exactly its seven SG-19 fields.
3. `#sg31_regularity_inputs` — premise input audit of the thirteen general C1 targets (every
   binder printed; the per-target exemptions fixed by the SG-31 contract — the HP genericity /
   non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer,
   the caller's continuous weight profile — are printed on use), plus the private-constant
   control inside `#sg31_dep_check`.
4. Closure prints of every SG-31 declaration (no SG-31 name contains an apostrophe).
5. `#print` of the constructions and `pp.all` of the headline roots.
6. `#sg_audit_local`.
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
elab "#sg31_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.SG31Generic,
    `SingularityLab.Geometry.SG31Conj,
    `SingularityLab.Geometry.SG31Focus,
    `SingularityLab.Geometry.SG31Budget,
    `SingularityLab.Geometry.SG31Consumer,
    `SingularityLab.Geometry.SG31Main,
    `SingularityLab.Geometry.SG31Ctl,
    `SingularityLab.Geometry.SG31Spec,
    `SingularityLab.Geometry.SG31CtlSpec]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_tangent,
    ``SingularityLab.Geometry.LorentzMetricC2.genTensorC2_smul,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_smul,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_g_eq_one,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_null,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_smul_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_tidalFormC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_right,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_left,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA_comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.frame_comb_ne_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_null_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuous_tidalA_univ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isMaximal_of_univ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA_diag,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_perp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_mats,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.screen_components_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero_surface,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.sg31FocusingParts,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.completeTimelike_focus_noMax]
  for r in coreAll do
    let (ds, _, _) := sgDepsMod env r
    for bad in [``LorentzMetric, ``LorentzSpacetime] do
      if ds.contains bad then
        throwError m!"SG-DEP FAIL: core constant {r} reaches the smooth object {bad}"
  let prodAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_left,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_right,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_tangent,
    ``SingularityLab.Geometry.LorentzMetricC2.genTensorC2_smul,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_smul,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_g_eq_one,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_timelike,
    ``SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_null,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_smul_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_smul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_tidalFormC2,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_timelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_null,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_right,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_left,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.ricA_comp_mul,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.frame_comb_ne_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_null_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuous_tidalA_univ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.isMaximal_of_univ,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA_diag,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_perp,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_mats,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.screen_components_zero,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero_surface,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike_of_along,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.sg31FocusingParts,
    ``SingularityLab.Geometry.LorentzSpacetimeC2.completeTimelike_focus_noMax,
    ``SingularityLab.Geometry.SG31Spec.ctl_ricA_gamT,
    ``SingularityLab.Geometry.SG31Spec.ctl_ricA_gamN,
    ``SingularityLab.Geometry.SG31Spec.ctl_gA_gamN,
    ``SingularityLab.Geometry.SG31Spec.ctl_vel_gamN_ne,
    ``SingularityLab.Geometry.SG31Spec.ctl_maximal_gamT,
    ``SingularityLab.Geometry.SG31Spec.ctl_maximal_gamN,
    ``SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK,
    ``SingularityLab.Geometry.SG31Spec.ctlPWNull30PK,
    ``SingularityLab.Geometry.SG31Spec.ctlNonGenericK,
    ``SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw]
  for r in [``SingularityLab.Geometry.SG31Spec.tidalFormC2,
    ``SingularityLab.Geometry.SG31Spec.genTensorC2,
    ``SingularityLab.Geometry.SG31Spec.IsGenericVecC2,
    ``SingularityLab.Geometry.SG31Spec.IsGenericAtC2,
    ``SingularityLab.Geometry.SG31Spec.IsNullFocalForData,
    ``SingularityLab.Geometry.SG31Spec.IsTLFocalForData,
    ``SingularityLab.Geometry.SG31Spec.C2ReconvergingAt,
    ``SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike,
    ``SingularityLab.Geometry.SG31Spec.DetZeroConjNull,
    ``SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj,
    ``SingularityLab.Geometry.SG31Spec.GenericTidalIff,
    ``SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing,
    ``SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing,
    ``SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike,
    ``SingularityLab.Geometry.SG31Spec.BudgetFocusingNull,
    ``SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull,
    ``SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike,
    ``SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer,
    ``SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax,
    ``SingularityLab.Geometry.SG31Spec.SG31MainRoot,
    ``SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK,
    ``SingularityLab.Geometry.SG31Spec.CtlPWNull30PK,
    ``SingularityLab.Geometry.SG31Spec.CtlNonGenericK,
    ``SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw] do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodAll.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: SG-31 definition/target {r} reaches the production theorem {hits}"
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {fs}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module traversal {ownW} / prefix {ownP}"
  for (m, n) in counts do logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"SG-DEP PASS: SG-31 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; the {coreAll.length} core constants never reach the smooth LorentzMetric or LorentzSpacetime; 24 C1 constructions/targets store no SG-31 production theorem; LorentzSpacetimeC2 keeps exactly the seven SG-19 fields"


open SingularityLab.Geometry in
elab "#sg31_regularity_inputs" : command => do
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
  -- the thirteen general SG-31 C1 targets (their values, i.e. the actual hypotheses) and the
  -- production theorems closing them (whose types must be exactly these targets)
  let targets : List (Name × Name) := [
    (``SG31Spec.DetZeroConjTimelike, ``LorentzSpacetimeC2.detZeroConjTimelike),
    (``SG31Spec.DetZeroConjNull, ``LorentzSpacetimeC2.detZeroConjNull),
    (``SG31Spec.TangentJacobiNoConj, ``LorentzSpacetimeC2.tangentJacobiNoConj),
    (``SG31Spec.GenericTidalIff, ``LorentzSpacetimeC2.genericTidalIff),
    (``SG31Spec.C2ActualTimelikeFocusing, ``LorentzSpacetimeC2.c2ActualTimelikeFocusing),
    (``SG31Spec.C2ActualNullFocusing, ``LorentzSpacetimeC2.c2ActualNullFocusing),
    (``SG31Spec.BudgetFocusingTimelike, ``LorentzSpacetimeC2.budgetFocusingTimelike),
    (``SG31Spec.BudgetFocusingNull, ``LorentzSpacetimeC2.budgetFocusingNull),
    (``SG31Spec.SurfaceDataFocalNull, ``LorentzSpacetimeC2.surfaceDataFocalNull),
    (``SG31Spec.SurfaceDataFocalTimelike, ``LorentzSpacetimeC2.surfaceDataFocalTimelike),
    (``SG31Spec.C2ActualFocusingConsumer, ``LorentzSpacetimeC2.c2ActualFocusingConsumer),
    (``SG31Spec.CompleteFocusNoMax, ``LorentzSpacetimeC2.completeFocusNoMax),
    (``SG31Spec.SG31MainRoot, ``LorentzSpacetimeC2.sg31MainRoot)]
  let pieceData : List Name := [``LorentzSpacetimeC2.CCPiece, ``SG29Spec.LengthMaxIn]
  -- per-target exemptions fixed by the SG-31 contract (each use is printed; no other target sees them):
  --   * `Exists` in C2ActualTimelikeFocusing / C2ActualNullFocusing / CompleteFocusNoMax: the HP
  --     genericity hypothesis "some point of γ is generic" (HP condition (ii) form) and, for the
  --     null / complete targets, the non-degeneracy "some velocity of γ is non-zero";
  --   * `IsMaximalSpacetimeGeodesic` in C2ActualFocusingConsumer: the declared maximal affine
  --     domain of the caller's own geodesic (contract M3 data; the consumer's conclusion is stated
  --     on that actual maximal domain, never on a coordinate interval);
  --   * `ContinuousOn` in the four budget / surface-data targets: continuity of the caller's own
  --     weight profile α on the segment (the Ricci lower-bound profile of the budget hypothesis),
  --     a hypothesis about caller data, never a field-regularity premise.
  let extraBinder : List (Name × Name) := [
    (``SG31Spec.C2ActualTimelikeFocusing, ``Exists), (``SG31Spec.C2ActualNullFocusing, ``Exists),
    (``SG31Spec.CompleteFocusNoMax, ``Exists),
    (``SG31Spec.C2ActualFocusingConsumer, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic)]
  let extraReg : List (Name × Name) := [
    (``SG31Spec.BudgetFocusingTimelike, ``ContinuousOn), (``SG31Spec.BudgetFocusingNull, ``ContinuousOn),
    (``SG31Spec.SurfaceDataFocalNull, ``ContinuousOn), (``SG31Spec.SurfaceDataFocalTimelike, ``ContinuousOn)]
  let ex : List Name := [``SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK,
    ``SingularityLab.Geometry.SG31Spec.ctlPWNull30PK,
    ``SingularityLab.Geometry.SG31Spec.ctlNonGenericK,
    ``SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw]
  let mut nBind := 0
  let mut nEx := 0
  for (tgt, thm) in targets do
    let some ci := env.find? tgt | throwError m!"SG-REG-INPUT FAIL: missing {tgt}"
    let some v := ci.value? | throwError m!"SG-REG-INPUT FAIL: {tgt} is not a definition"
    let some ct := env.find? thm | throwError m!"SG-REG-INPUT FAIL: missing {thm}"
    let okT ← liftTermElabM <| forallTelescope ct.type fun _ b => pure (b.getAppFn.constName? == some tgt)
    unless okT do
      throwError m!"SG-REG-INPUT FAIL: {thm} does not have the C1 target type {tgt}"
    let (ls, nb, ne) ← liftTermElabM <| lambdaTelescope v fun ps pbody => do
      unless ps.size > 0 && (← inferType ps[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {tgt} does not quantify over the model space first"
      forallTelescope pbody fun xs body => do
        let mut out : Array String := #[]
        let mut ne := 0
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
              ne := ne + 1
              logInfo m!"[reg-input] allowed contract hypothesis of {tgt} (exempted for this target only, never an output): {x} : {c}"
          let hd := t.getAppFn.constName?.getD .anonymous
          let mut cls := "data"
          if t.isSort then cls := "type"
          else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
          else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
            cls := "given space-time geodesic (data, not existence)"
          else if hd == ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic then
            cls := "declared maximal affine domain of the caller's geodesic (contract M3 data, exempted per target)"
          else if hd == ``LorentzSpacetimeC2.IsTimelikeFrameAlong then cls := "parallel orthonormal timelike frame along γ (data)"
          else if hd == ``LorentzSpacetimeC2.IsNullFrameAlong then cls := "parallel null screen frame along γ (data)"
          else if hd == ``LorentzSpacetimeC2.IsConjugateAlong then
            cls := "C² point-point conjugacy (pure geometric input definition)"
          else if hd == ``LorentzSpacetimeC2.IsJacobiAlong then
            cls := "actual C² Jacobi field (data)"
          else if hd == ``LorentzSpacetimeC2.IsParallelAlong then
            cls := "actual parallel field (construction data)"
          else if hd == ``SG31Spec.C2ReconvergingAt then
            cls := "declared reconvergence data at t₁ with expansion θ₁ (contract M3 initial data)"
          else if hd == ``SG31Spec.IsGenericAtC2 then cls := "pointwise C² genericity (input definition)"
          else if hd.toString.endsWith "PlateauAverageNonneg" then
            cls := "frozen plateau-average Ricci condition along γ (contract input)"
          else if hd == ``Exists then cls := "existence hypothesis of the contract (exempted per target, printed)"
          else if hd == ``ContinuousOn then
            cls := "caller weight profile α continuous on the segment (exempted per target, printed)"
          else if hd == ``Ne then cls := "non-degeneracy (non-zero velocity / non-zero determinant)"
          else if hd == ``Not then cls := "negated hypothesis (data)"
          else if hd == ``LE.le then cls := "order of the parameters"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "strict order of the parameters / positive dimension / strict budget"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)"
          if regFamily.contains hd && !extraReg.contains (tgt, hd) then
            throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} is a regularity premise"
          if extraReg.contains (tgt, hd) then
            ne := ne + 1
            logInfo m!"[reg-input] allowed caller weight-profile continuity of {tgt} (exempted for this target only): {x} : {← ppExpr t}"
          out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
        for c in body.getUsedConstants do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {tgt} conclusion mentions {c}"
        return (out, xs.size, ne)
    nBind := nBind + nb
    nEx := nEx + ne
    logInfo m!"[reg-input] target {tgt} (closed by {thm})\n{"\n".intercalate ls.toList}"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    logInfo m!"[reg-input] control {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general SG-31 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-27 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / uniqueness / EqOn / germ / Lipschitz premise or a field-regularity premise; the {nEx} per-target exemptions fixed by the SG-31 contract (HP genericity / non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer, the caller's continuous weight profile α) are each printed above"


#sg_audit

#sg31_dep_check

#sg31_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_left
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_left
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_left
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_right
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_right
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_right
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_left
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_right
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_left
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_right
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_tangent
#print axioms SingularityLab.Geometry.LorentzMetricC2.genTensorC2_smul
#print axioms SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_smul
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_g_eq_one
#print axioms SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff
#print axioms SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_timelike
#print axioms SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_null
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_smul_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_smul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_tidalFormC2
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_null
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_right
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_left
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.ricA_comp_mul
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.frame_comb_ne_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuous_tidalA_univ
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.isMaximal_of_univ
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA_diag
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_perp
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_mats
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike_of_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull_of_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.screen_components_zero
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero_surface
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike_of_along
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.sg31FocusingParts
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.completeTimelike_focus_noMax
#print axioms SingularityLab.Geometry.SG31Spec.ctl_ricA_gamT
#print axioms SingularityLab.Geometry.SG31Spec.ctl_ricA_gamN
#print axioms SingularityLab.Geometry.SG31Spec.ctl_gA_gamN
#print axioms SingularityLab.Geometry.SG31Spec.ctl_vel_gamN_ne
#print axioms SingularityLab.Geometry.SG31Spec.ctl_maximal_gamT
#print axioms SingularityLab.Geometry.SG31Spec.ctl_maximal_gamN
#print axioms SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK
#print axioms SingularityLab.Geometry.SG31Spec.ctlPWNull30PK
#print axioms SingularityLab.Geometry.SG31Spec.ctlNonGenericK
#print axioms SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw
#print axioms SingularityLab.Geometry.SG31Spec.tidalFormC2
#print axioms SingularityLab.Geometry.SG31Spec.genTensorC2
#print axioms SingularityLab.Geometry.SG31Spec.IsGenericVecC2
#print axioms SingularityLab.Geometry.SG31Spec.IsGenericAtC2
#print axioms SingularityLab.Geometry.SG31Spec.IsNullFocalForData
#print axioms SingularityLab.Geometry.SG31Spec.IsTLFocalForData
#print axioms SingularityLab.Geometry.SG31Spec.C2ReconvergingAt
#print axioms SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike
#print axioms SingularityLab.Geometry.SG31Spec.DetZeroConjNull
#print axioms SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj
#print axioms SingularityLab.Geometry.SG31Spec.GenericTidalIff
#print axioms SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing
#print axioms SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing
#print axioms SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike
#print axioms SingularityLab.Geometry.SG31Spec.BudgetFocusingNull
#print axioms SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull
#print axioms SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike
#print axioms SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer
#print axioms SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax
#print axioms SingularityLab.Geometry.SG31Spec.SG31MainRoot
#print axioms SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK
#print axioms SingularityLab.Geometry.SG31Spec.CtlPWNull30PK
#print axioms SingularityLab.Geometry.SG31Spec.CtlNonGenericK
#print axioms SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw


#print SingularityLab.Geometry.SG31Spec.tidalFormC2
#print SingularityLab.Geometry.SG31Spec.genTensorC2
#print SingularityLab.Geometry.SG31Spec.IsGenericVecC2
#print SingularityLab.Geometry.SG31Spec.IsGenericAtC2
#print SingularityLab.Geometry.SG31Spec.IsNullFocalForData
#print SingularityLab.Geometry.SG31Spec.IsTLFocalForData
#print SingularityLab.Geometry.SG31Spec.C2ReconvergingAt
#print SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike
#print SingularityLab.Geometry.SG31Spec.DetZeroConjNull
#print SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj
#print SingularityLab.Geometry.SG31Spec.GenericTidalIff
#print SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing
#print SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing
#print SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike
#print SingularityLab.Geometry.SG31Spec.BudgetFocusingNull
#print SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull
#print SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike
#print SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer
#print SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax
#print SingularityLab.Geometry.SG31Spec.SG31MainRoot
#print SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK
#print SingularityLab.Geometry.SG31Spec.CtlPWNull30PK
#print SingularityLab.Geometry.SG31Spec.CtlNonGenericK
#print SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax
set_option pp.all true in
#check @SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK
set_option pp.all true in
#check @SingularityLab.Geometry.SG31Spec.ctlPWNull30PK
set_option pp.all true in
#check @SingularityLab.Geometry.SG31Spec.ctlNonGenericK
set_option pp.all true in
#check @SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw

#sg_audit_local
