import SingularityLab

/-!
# SG-14 audit (whole library: SG-01 … SG-14 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG13Audit.lean`.)
2. `#sg14_dep_check` — dependency layering for the four SG-14 modules (`CosmicFlrwMetric`,
   `CosmicFlrwCurvature`, `CosmicFlrwRigidity`, `CosmicFlrwControls`):
   * every target module must exist and be non-empty;
   * **model data** (`g`, `metric`, `tf`, `spacetime`, `line`, the candidates `Gam`/`DGam`/`Rf`,
     the matrix data `matA`/`matP`/`matK`, the screen frame `scr`) must not reach any curvature
     object, any convergence/average/genericity/chronology/completeness/trapping notion, any HP
     conclusion or the matrix-layer conclusions: the curvature of `S_a` is computed, never
     prescribed;
   * **non-circularity of the rigidity**: the main iff and the matrix route must not reach any HP
     theorem or conclusion, genericity, chronology, trapping, completeness, any pointwise Ricci
     convergence notion, or the point-source (SG-12-type) index lemmas;
   * the exclusion and the controls must not reach any HP theorem or conclusion, nor the
     point-source lemmas; the direct `a = exp` evidence (`exp_not_TPA`, `Q ≤ −6R`) must not reach
     the main iff or the matrix route (independent of the rigidity proof);
   * positive controls: the actual Koszul `Γ`, `riem`, trace `ricci`, `genTensor`, the comoving
     lines and the Ricci bridge, `index_nonneg_regular`, `tidal_eq_zero_of_index_avg`,
     `plateauAverageNonneg_of_nonneg`, the full-line slope argument, the direct `Q ≤ −6R`
     evidence, `eta_apply`, and the SG-13 scope results are on the proof paths.
3. `#print axioms` of every SG-14 declaration, `#print` of the new definitions, `pp.all` of the
   headline types; the fixed expected-type harness is `audit/SG14Expected.lean`.
4. `#sg_audit_local` (audit source self-coverage).

SG13Audit / SG13Expected / SG12Audit / SG12Expected / SG11RAudit / SG11RExpected / SG11Audit /
SG10…SG06 remain regressions, executed by `scripts/sg14_verify.sh`.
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
elab "#sg14_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.CosmicFlrwMetric,
    `SingularityLab.Geometry.CosmicFlrwCurvature, `SingularityLab.Geometry.CosmicFlrwRigidity,
    `SingularityLab.Geometry.CosmicFlrwControls]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- HP conclusions and the global/causal hypotheses of the HP theorems (as in the SG-13 audit)
  let hpConcl : List Name := [``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.exists_incomplete_end, ``LorentzSpacetime.AllCausalGeodesicsConjugate,
    ``LorentzSpacetime.IsFutureTrapped, ``LorentzSpacetime.hawking_penrose,
    ``LorentzSpacetime.hawking_penrose_classical, ``LorentzSpacetime.hawking_penrose_halfline,
    ``LorentzSpacetime.hawking_penrose_halfline_witness]
  -- the package notions and the physics layers (as in the SG-13 audit)
  let notions : List Name := [``LorentzSpacetime.RicciConvergence,
    ``LorentzSpacetime.NullRicciConvergence, ``LorentzSpacetime.TimelikeRicciConvergence,
    ``LorentzSpacetime.TimelikePlateauAverage, ``LorentzSpacetime.NullHalfLinePlateauAverage,
    ``LorentzSpacetime.CausalGeneric, ``LorentzSpacetime.IsGenericAt,
    ``LorentzSpacetime.IsChronological, ``LorentzSpacetime.HPTrappingCondition,
    ``LorentzSpacetime.IsClosedTrappedSurface, ``LorentzSpacetime.SpacelikePatch.IsTrappedPatch,
    ``LorentzSpacetime.EinsteinEquation, ``LorentzSpacetime.ScalarEinsteinEquation,
    ``LorentzSpacetime.KleinGordon, ``LorentzSpacetime.EinsteinKGSystem,
    ``SingularityLab.MatrixODE.PlateauFocusingBudget,
    ``LorentzSpacetime.HPFiniteBudgetTrappingCondition]
  -- curvature objects the model data must not be built from
  let curv : List Name := [``LorentzMetric.Γ, ``LorentzMetric.riem, ``LorentzMetric.ricci,
    ``LorentzMetric.Rm, ``LorentzMetric.tidalForm, ``LorentzMetric.genTensor]
  -- matrix-layer conclusions the model data must not be built from
  let matConcl : List Name := [``SingularityLab.MatrixODE.index_nonneg_regular,
    ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg,
    ``SingularityLab.MatrixODE.PlateauAverageNonneg, ``SingularityLab.MatrixODE.indexForm]
  -- point-source (SG-12-type) lemmas the regular route must not use
  let pointSrc : List Name := [``SingularityLab.MatrixODE.tendsto_q_point_source,
    ``SingularityLab.MatrixODE.index_nonneg_point_source]
  -- notions the rigidity must not use (non-circularity)
  let noncirc : List Name := [``LorentzSpacetime.CausalGeneric, ``LorentzSpacetime.IsGenericAt,
    ``LorentzSpacetime.IsChronological, ``LorentzSpacetime.HPTrappingCondition,
    ``LorentzSpacetime.IsClosedTrappedSurface, ``LorentzSpacetime.RicciConvergence,
    ``LorentzSpacetime.NullRicciConvergence, ``LorentzSpacetime.TimelikeRicciConvergence]
  let coreDefs : List Name := [``SingularityLab.Geometry.CosmicFlrw.g,
    ``SingularityLab.Geometry.CosmicFlrw.metric,
    ``SingularityLab.Geometry.CosmicFlrw.tf,
    ``SingularityLab.Geometry.CosmicFlrw.spacetime,
    ``SingularityLab.Geometry.CosmicFlrw.line,
    ``SingularityLab.Geometry.CosmicFlrw.Gam,
    ``SingularityLab.Geometry.CosmicFlrw.DGam,
    ``SingularityLab.Geometry.CosmicFlrw.Rf,
    ``SingularityLab.Geometry.CosmicFlrw.matA,
    ``SingularityLab.Geometry.CosmicFlrw.matP,
    ``SingularityLab.Geometry.CosmicFlrw.matK,
    ``SingularityLab.Geometry.CosmicFlrw.scr]
  for r in coreDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ notions ++ curv ++ matConcl).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: model definition {r} reaches {hits}"
  let rig : List Name := [``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.const_of_deriv2_eq_zero, ``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.Geometry.CosmicFlrw.ricA_line, ``SingularityLab.Geometry.CosmicFlrw.ricA_line_eq_trace, ``SingularityLab.Geometry.CosmicFlrw.line_geodesic, ``SingularityLab.Geometry.CosmicFlrw.line_unit, ``SingularityLab.Geometry.CosmicFlrw.line_maximal, ``SingularityLab.Geometry.CosmicFlrw.met_ricci_eq_zero_of_const, ``SingularityLab.Geometry.CosmicFlrw.riem_eq_zero_of_const, ``SingularityLab.Geometry.CosmicFlrw.ricci_eq, ``SingularityLab.Geometry.CosmicFlrw.riem_eq, ``SingularityLab.Geometry.CosmicFlrw.Γ_eq, ``SingularityLab.Geometry.CosmicFlrw.tidal_screen, ``SingularityLab.Geometry.CosmicFlrw.exists_complete_unit_timeline]
  for r in rig do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ noncirc ++ pointSrc).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: rigidity result {r} reaches {hits}"
  let exc : List Name := [``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.no_H_new_not_old, ``SingularityLab.Geometry.CosmicFlrw.line_not_generic, ``SingularityLab.Geometry.CosmicFlrw.not_isGenericAt_e0, ``SingularityLab.Geometry.CosmicFlrw.genTensor_e0_zero, ``SingularityLab.Geometry.CosmicFlrw.one_new, ``SingularityLab.Geometry.CosmicFlrw.one_not_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.one_line, ``SingularityLab.Geometry.CosmicFlrw.one_g_eq_eta, ``SingularityLab.Geometry.CosmicFlrw.exp_ricA_line, ``SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le, ``SingularityLab.Geometry.CosmicFlrw.not_plateauAverage_negThree, ``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA, ``SingularityLab.Geometry.CosmicFlrw.exp_not_const, ``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA_via_iff, ``SingularityLab.Geometry.CosmicFlrw.sg13_clock_range, ``SingularityLab.Geometry.CosmicFlrw.sg13_scope, ``SingularityLab.Geometry.CosmicFlrw.sg14_package]
  for r in exc do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ pointSrc).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: exclusion/control result {r} reaches {hits}"
  -- independence of the direct a = exp evidence from the main iff and the matrix route
  let direct : List Name := [``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA, ``SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le,
    ``SingularityLab.Geometry.CosmicFlrw.not_plateauAverage_negThree, ``SingularityLab.Geometry.CosmicFlrw.exp_ricA_line]
  let route : List Name := [``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg,
    ``SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.const_of_deriv2_eq_zero,
    ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg, ``SingularityLab.MatrixODE.index_nonneg_regular]
  for r in direct do
    let (ds, _, _) := sgDepsMod env r
    let hits := route.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: direct a = exp evidence {r} reaches {hits}"
  -- positive controls: the actual objects are on the proof paths
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.CosmicFlrw.Γ_eq, ``LorentzMetric.g_Γ),
    (``SingularityLab.Geometry.CosmicFlrw.riem_eq, ``LorentzMetric.riem),
    (``SingularityLab.Geometry.CosmicFlrw.riem_eq, ``SingularityLab.Geometry.CosmicFlrw.fderiv_Γ_apply),
    (``SingularityLab.Geometry.CosmicFlrw.riem_eq, ``SingularityLab.Geometry.CosmicFlrw.Γ_eq),
    (``SingularityLab.Geometry.CosmicFlrw.fderiv_Γ_apply, ``SingularityLab.Geometry.CosmicFlrw.hasDerivAt_Gam_line),
    (``SingularityLab.Geometry.CosmicFlrw.ricci_eq, ``LorentzMetric.ricci),
    (``SingularityLab.Geometry.CosmicFlrw.ricci_eq, ``SingularityLab.Geometry.CosmicFlrw.riem_eq),
    (``SingularityLab.Geometry.CosmicFlrw.tidalForm_e0, ``SingularityLab.Geometry.CosmicFlrw.riem_eq),
    (``SingularityLab.Geometry.CosmicFlrw.tidal_screen, ``SingularityLab.Geometry.CosmicFlrw.tidalForm_e0),
    (``SingularityLab.Geometry.CosmicFlrw.met_ricci, ``SingularityLab.Geometry.CosmicFlrw.ricci_eq),
    (``SingularityLab.Geometry.CosmicFlrw.line_geodesic, ``SingularityLab.Geometry.CosmicFlrw.Γ_coord),
    (``SingularityLab.Geometry.CosmicFlrw.line_geodesic, ``SingularityLab.Geometry.CosmicFlrw.isSpacetimeGeodesic_iff),
    (``SingularityLab.Geometry.CosmicFlrw.line_unit, ``SingularityLab.Geometry.CosmicFlrw.isFutureVec_iff),
    (``SingularityLab.Geometry.CosmicFlrw.ricA_line, ``SingularityLab.Geometry.CosmicFlrw.met_ricci),
    (``SingularityLab.Geometry.CosmicFlrw.ricA_line_eq_trace, ``SingularityLab.Geometry.CosmicFlrw.trace_matK),
    (``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.MatrixODE.index_nonneg_regular),
    (``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.Geometry.CosmicFlrw.hasMDerivAt_matA),
    (``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.Geometry.CosmicFlrw.hasMDerivAt_matP),
    (``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.Geometry.CosmicFlrw.expTensor_symm),
    (``SingularityLab.Geometry.CosmicFlrw.index_nonneg, ``SingularityLab.Geometry.CosmicFlrw.det_matA),
    (``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg, ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg),
    (``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.index_nonneg),
    (``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.continuous_matK),
    (``SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg),
    (``SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg, ``SingularityLab.Geometry.CosmicFlrw.trace_matK),
    (``SingularityLab.Geometry.CosmicFlrw.const_of_deriv2_eq_zero, ``is_const_of_deriv_eq_zero),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.line_geodesic),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.line_unit),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.ricA_line),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.const_of_deriv2_eq_zero),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.Geometry.CosmicFlrw.met_ricci_eq_zero_of_const),
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff, ``SingularityLab.MatrixODE.plateauAverageNonneg_of_nonneg),
    (``SingularityLab.Geometry.CosmicFlrw.met_ricci_eq_zero_of_const, ``SingularityLab.Geometry.CosmicFlrw.met_ricci),
    (``SingularityLab.Geometry.CosmicFlrw.riem_eq_zero_of_const, ``SingularityLab.Geometry.CosmicFlrw.riem_eq),
    (``SingularityLab.Geometry.CosmicFlrw.genTensor_e0_zero, ``LorentzMetric.genTensor),
    (``SingularityLab.Geometry.CosmicFlrw.genTensor_e0_zero, ``SingularityLab.Geometry.CosmicFlrw.tidalForm_e0),
    (``SingularityLab.Geometry.CosmicFlrw.line_not_generic, ``SingularityLab.Geometry.CosmicFlrw.not_isGenericAt_e0),
    (``SingularityLab.Geometry.CosmicFlrw.not_isGenericAt_e0, ``SingularityLab.Geometry.CosmicFlrw.genTensor_e0_zero),
    (``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff),
    (``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.line_maximal),
    (``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.line_not_generic),
    (``SingularityLab.Geometry.CosmicFlrw.no_H_new_not_old, ``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric),
    (``SingularityLab.Geometry.CosmicFlrw.one_g_eq_eta, ``SingularityLab.Geometry.Minkowski.eta_apply),
    (``SingularityLab.Geometry.CosmicFlrw.one_new, ``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff),
    (``SingularityLab.Geometry.CosmicFlrw.one_new, ``LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.CosmicFlrw.one_new, ``SingularityLab.Geometry.CosmicFlrw.met_ricci_eq_zero_of_const),
    (``SingularityLab.Geometry.CosmicFlrw.one_not_causalGeneric, ``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric),
    (``SingularityLab.Geometry.CosmicFlrw.one_line, ``SingularityLab.Geometry.CosmicFlrw.line_maximal),
    (``SingularityLab.Geometry.CosmicFlrw.exp_ricA_line, ``SingularityLab.Geometry.CosmicFlrw.ricA_line),
    (``SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le, ``SingularityLab.MatrixODE.bumpAt_eq_one),
    (``SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le, ``intervalIntegral.integral_mono_interval),
    (``SingularityLab.Geometry.CosmicFlrw.not_plateauAverage_negThree, ``SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA, ``SingularityLab.Geometry.CosmicFlrw.exp_ricA_line),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA, ``SingularityLab.Geometry.CosmicFlrw.not_plateauAverage_negThree),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA, ``SingularityLab.Geometry.CosmicFlrw.line_geodesic),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA_via_iff, ``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_TPA_via_iff, ``SingularityLab.Geometry.CosmicFlrw.exp_not_const),
    (``SingularityLab.Geometry.CosmicFlrw.sg13_clock_range, ``SingularityLab.Geometry.Flrw.clock_neg),
    (``SingularityLab.Geometry.CosmicFlrw.sg13_scope, ``SingularityLab.Geometry.Flrw.no_complete_future_timelike_geodesic),
    (``SingularityLab.Geometry.CosmicFlrw.sg13_scope, ``SingularityLab.Geometry.CosmicFlrw.sg13_clock_range),
    (``SingularityLab.Geometry.CosmicFlrw.sg13_scope, ``SingularityLab.Geometry.CosmicFlrw.line_maximal),
    (``SingularityLab.Geometry.CosmicFlrw.sg14_package, ``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff),
    (``SingularityLab.Geometry.CosmicFlrw.sg14_package, ``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric),
    (``SingularityLab.Geometry.CosmicFlrw.sg14_package, ``SingularityLab.Geometry.CosmicFlrw.ricA_line)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control (copied from the SG-13 audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-14 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreDefs.length} model definitions free of curvature objects, package notions, HP conclusions and matrix-layer conclusions; {rig.length} rigidity results free of HP theorems, genericity/chronology/trapping, pointwise Ricci convergence and point-source lemmas; {exc.length} exclusion/control results free of HP theorems and point-source lemmas; {direct.length} direct a = exp results free of the main iff and the matrix route; {pos.length} positive controls (Koszul Γ, riem, trace Ricci, genTensor, comoving lines and Ricci bridge, index_nonneg_regular, tidal_eq_zero_of_index_avg, plateauAverageNonneg_of_nonneg, slope argument, direct Q ≤ −6R, eta_apply, SG-13 scope)"

#sg_audit

#sg14_dep_check

#print axioms SingularityLab.Geometry.CosmicFlrw.g
#print axioms SingularityLab.Geometry.CosmicFlrw.g_apply
#print axioms SingularityLab.Geometry.CosmicFlrw.g_symm
#print axioms SingularityLab.Geometry.CosmicFlrw.isLorentzian_g
#print axioms SingularityLab.Geometry.CosmicFlrw.contDiff_g
#print axioms SingularityLab.Geometry.CosmicFlrw.metric
#print axioms SingularityLab.Geometry.CosmicFlrw.tf
#print axioms SingularityLab.Geometry.CosmicFlrw.g_tf_tf
#print axioms SingularityLab.Geometry.CosmicFlrw.spacetime
#print axioms SingularityLab.Geometry.CosmicFlrw.line
#print axioms SingularityLab.Geometry.CosmicFlrw.Gam
#print axioms SingularityLab.Geometry.CosmicFlrw.DGam
#print axioms SingularityLab.Geometry.CosmicFlrw.Rf
#print axioms SingularityLab.Geometry.CosmicFlrw.matA
#print axioms SingularityLab.Geometry.CosmicFlrw.matP
#print axioms SingularityLab.Geometry.CosmicFlrw.matK
#print axioms SingularityLab.Geometry.CosmicFlrw.scr
#print axioms SingularityLab.Geometry.CosmicFlrw.differentiable_a
#print axioms SingularityLab.Geometry.CosmicFlrw.contDiff_deriv_a
#print axioms SingularityLab.Geometry.CosmicFlrw.differentiable_deriv_a
#print axioms SingularityLab.Geometry.CosmicFlrw.continuous_deriv2_a
#print axioms SingularityLab.Geometry.CosmicFlrw.hasDerivAt_time_line
#print axioms SingularityLab.Geometry.CosmicFlrw.g_eq_sp
#print axioms SingularityLab.Geometry.CosmicFlrw.fderiv_g
#print axioms SingularityLab.Geometry.CosmicFlrw.fderiv_g_apply
#print axioms SingularityLab.Geometry.CosmicFlrw.metric_g
#print axioms SingularityLab.Geometry.CosmicFlrw.g_Γ_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.sdot_ev_zero
#print axioms SingularityLab.Geometry.CosmicFlrw.Γ_apply_zero
#print axioms SingularityLab.Geometry.CosmicFlrw.Γ_apply_succ
#print axioms SingularityLab.Geometry.CosmicFlrw.Γ_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.Γ_coord
#print axioms SingularityLab.Geometry.CosmicFlrw.hasDerivAt_ratio_line
#print axioms SingularityLab.Geometry.CosmicFlrw.hasDerivAt_Gam_line
#print axioms SingularityLab.Geometry.CosmicFlrw.fderiv_Γ_apply
#print axioms SingularityLab.Geometry.CosmicFlrw.riem_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.ricci_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.tidalForm_e0
#print axioms SingularityLab.Geometry.CosmicFlrw.scr_orthonormal
#print axioms SingularityLab.Geometry.CosmicFlrw.tidal_screen
#print axioms SingularityLab.Geometry.CosmicFlrw.trace_matK
#print axioms SingularityLab.Geometry.CosmicFlrw.spacetime_met
#print axioms SingularityLab.Geometry.CosmicFlrw.met_g_apply
#print axioms SingularityLab.Geometry.CosmicFlrw.met_ricci
#print axioms SingularityLab.Geometry.CosmicFlrw.timeAt_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.isFutureVec_iff
#print axioms SingularityLab.Geometry.CosmicFlrw.hasDerivAt_line
#print axioms SingularityLab.Geometry.CosmicFlrw.deriv_line
#print axioms SingularityLab.Geometry.CosmicFlrw.line_time
#print axioms SingularityLab.Geometry.CosmicFlrw.isSpacetimeGeodesic_iff
#print axioms SingularityLab.Geometry.CosmicFlrw.line_geodesic
#print axioms SingularityLab.Geometry.CosmicFlrw.line_maximal
#print axioms SingularityLab.Geometry.CosmicFlrw.line_unit
#print axioms SingularityLab.Geometry.CosmicFlrw.ricA_line
#print axioms SingularityLab.Geometry.CosmicFlrw.ricA_line_eq_trace
#print axioms SingularityLab.Geometry.CosmicFlrw.exists_complete_unit_timeline
#print axioms SingularityLab.Geometry.CosmicFlrw.hasMDerivAt_matA
#print axioms SingularityLab.Geometry.CosmicFlrw.neg_matK_mul_matA
#print axioms SingularityLab.Geometry.CosmicFlrw.hasMDerivAt_matP
#print axioms SingularityLab.Geometry.CosmicFlrw.continuous_matK
#print axioms SingularityLab.Geometry.CosmicFlrw.matK_symm
#print axioms SingularityLab.Geometry.CosmicFlrw.inv_matA
#print axioms SingularityLab.Geometry.CosmicFlrw.expTensor_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.expTensor_symm
#print axioms SingularityLab.Geometry.CosmicFlrw.det_matA
#print axioms SingularityLab.Geometry.CosmicFlrw.index_nonneg
#print axioms SingularityLab.Geometry.CosmicFlrw.matK_eq_zero_of_avg
#print axioms SingularityLab.Geometry.CosmicFlrw.deriv2_eq_zero_of_avg
#print axioms SingularityLab.Geometry.CosmicFlrw.const_of_deriv2_eq_zero
#print axioms SingularityLab.Geometry.CosmicFlrw.deriv_eq_zero_of_const
#print axioms SingularityLab.Geometry.CosmicFlrw.met_ricci_eq_zero_of_const
#print axioms SingularityLab.Geometry.CosmicFlrw.riem_eq_zero_of_const
#print axioms SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff
#print axioms SingularityLab.Geometry.CosmicFlrw.genTensor_e0_zero
#print axioms SingularityLab.Geometry.CosmicFlrw.not_isGenericAt_e0
#print axioms SingularityLab.Geometry.CosmicFlrw.line_not_generic
#print axioms SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric
#print axioms SingularityLab.Geometry.CosmicFlrw.no_H_new_not_old
#print axioms SingularityLab.Geometry.CosmicFlrw.one_g_eq_eta
#print axioms SingularityLab.Geometry.CosmicFlrw.one_line
#print axioms SingularityLab.Geometry.CosmicFlrw.one_const
#print axioms SingularityLab.Geometry.CosmicFlrw.one_new
#print axioms SingularityLab.Geometry.CosmicFlrw.one_not_causalGeneric
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_ricA_line
#print axioms SingularityLab.Geometry.CosmicFlrw.plateauQ_negThree_le
#print axioms SingularityLab.Geometry.CosmicFlrw.not_plateauAverage_negThree
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_not_TPA
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_not_const
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_not_TPA_via_iff
#print axioms SingularityLab.Geometry.CosmicFlrw.sg13_clock_range
#print axioms SingularityLab.Geometry.CosmicFlrw.sg13_scope
#print axioms SingularityLab.Geometry.CosmicFlrw.sg14_package

#print SingularityLab.Geometry.CosmicFlrw.g
#print SingularityLab.Geometry.CosmicFlrw.metric
#print SingularityLab.Geometry.CosmicFlrw.tf
#print SingularityLab.Geometry.CosmicFlrw.spacetime
#print SingularityLab.Geometry.CosmicFlrw.line
#print SingularityLab.Geometry.CosmicFlrw.Gam
#print SingularityLab.Geometry.CosmicFlrw.DGam
#print SingularityLab.Geometry.CosmicFlrw.Rf
#print SingularityLab.Geometry.CosmicFlrw.matA
#print SingularityLab.Geometry.CosmicFlrw.matP
#print SingularityLab.Geometry.CosmicFlrw.matK
#print SingularityLab.Geometry.CosmicFlrw.scr

open SingularityLab.Geometry

set_option pp.all true in
#check @CosmicFlrw.timelikePlateauAverage_iff
set_option pp.all true in
#check @CosmicFlrw.not_TPA_and_causalGeneric
set_option pp.all true in
#check @CosmicFlrw.no_H_new_not_old
set_option pp.all true in
#check @CosmicFlrw.line_maximal
set_option pp.all true in
#check @CosmicFlrw.line_unit
set_option pp.all true in
#check @CosmicFlrw.ricA_line
set_option pp.all true in
#check @CosmicFlrw.ricci_eq
set_option pp.all true in
#check @CosmicFlrw.Γ_coord
set_option pp.all true in
#check @CosmicFlrw.tidal_screen
set_option pp.all true in
#check @CosmicFlrw.index_nonneg
set_option pp.all true in
#check @CosmicFlrw.matK_eq_zero_of_avg
set_option pp.all true in
#check @CosmicFlrw.const_of_deriv2_eq_zero
set_option pp.all true in
#check @CosmicFlrw.line_not_generic
set_option pp.all true in
#check @CosmicFlrw.one_g_eq_eta
set_option pp.all true in
#check @CosmicFlrw.one_new
set_option pp.all true in
#check @CosmicFlrw.one_not_causalGeneric
set_option pp.all true in
#check @CosmicFlrw.exp_ricA_line
set_option pp.all true in
#check @CosmicFlrw.plateauQ_negThree_le
set_option pp.all true in
#check @CosmicFlrw.exp_not_TPA
set_option pp.all true in
#check @CosmicFlrw.sg13_scope
set_option pp.all true in
#check @CosmicFlrw.sg14_package

#sg_audit_local
