import SingularityLab

/-!
# SG-13 audit (whole library: SG-01 … SG-13 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG12Audit.lean`.)
2. `#sg13_dep_check` — dependency layering for the five SG-13 modules (`FlrwMetric`,
   `FlrwCurvature`, `FlrwCausal`, `FlrwTrapped`, `FlrwPackage`):
   * every target module must exist and be non-empty;
   * **model data** (`sdot`, `g`, `metric`, `tf`, `spacetime`, `clock`, `sphere`, the stereographic
     maps, `kOut`/`kIn`, the explicit candidates `Gam`/`DGam`/`Rf`/`gMat`/`ginvMat`, `ctrlG`) must
     not reach any curvature object (`Γ`, `riem`, `ricci`, `Rm`, tidal/genericity tensors), any
     convergence/average/genericity/chronology/completeness/trapping notion or any HP conclusion:
     the curvature of `S₂` is computed, never prescribed;
   * **independence of the vacuity diagnostic**: the no-complete-causal-geodesic theorems and the
     conserved quantities must not reach any HP theorem, completeness, the averaged conditions,
     genericity, chronology or trapping notions (no reverse inference from the HP root);
   * chronology, genericity, trapping, `¬Old` and NCC must not reach any HP conclusion;
   * positive controls: the actual Koszul `Γ`, the trace definition of `ricci`, `isGenericVec_iff`,
     the geodesic equation and `gA_vel_const`, `null_normal_dichotomy`, the stereographic patch, the
     actual SG-06 root and witness, `RicciConvergence.average_and_halfline`, and the vacuity
     mechanism of `timelikePlateauAverage` are on the proof paths; `controlP_scope` records
     `¬CausalGeneric`.
3. `#print axioms` of every SG-13 declaration, `#print` of the new definitions, `pp.all` of the
   headline types; the fixed expected-type harness is `audit/SG13Expected.lean`.
4. `#sg_audit_local` (audit source self-coverage).

SG12Audit / SG12Expected / SG11RAudit / SG11RExpected / SG11Audit / SG10…SG06 remain regressions,
executed by `scripts/sg13_verify.sh`.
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
elab "#sg13_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.FlrwMetric,
    `SingularityLab.Geometry.FlrwCurvature, `SingularityLab.Geometry.FlrwCausal,
    `SingularityLab.Geometry.FlrwTrapped, `SingularityLab.Geometry.FlrwPackage]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- HP conclusions and the global/causal hypotheses of the HP theorems
  let hpConcl : List Name := [``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.exists_incomplete_end, ``LorentzSpacetime.AllCausalGeodesicsConjugate,
    ``LorentzSpacetime.IsFutureTrapped, ``LorentzSpacetime.hawking_penrose,
    ``LorentzSpacetime.hawking_penrose_classical, ``LorentzSpacetime.hawking_penrose_halfline,
    ``LorentzSpacetime.hawking_penrose_halfline_witness]
  -- the package notions and the physics layers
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
  let coreDefs : List Name := [``SingularityLab.Geometry.Flrw.sdot,
    ``SingularityLab.Geometry.Flrw.g,
    ``SingularityLab.Geometry.Flrw.metric,
    ``SingularityLab.Geometry.Flrw.tf,
    ``SingularityLab.Geometry.Flrw.spacetime,
    ``SingularityLab.Geometry.Flrw.clock,
    ``SingularityLab.Geometry.Flrw.sphere,
    ``SingularityLab.Geometry.Flrw.stQ,
    ``SingularityLab.Geometry.Flrw.stPhi,
    ``SingularityLab.Geometry.Flrw.stPsi,
    ``SingularityLab.Geometry.Flrw.stU,
    ``SingularityLab.Geometry.Flrw.kOut,
    ``SingularityLab.Geometry.Flrw.kIn,
    ``SingularityLab.Geometry.Flrw.Gam,
    ``SingularityLab.Geometry.Flrw.DGam,
    ``SingularityLab.Geometry.Flrw.Rf,
    ``SingularityLab.Geometry.Flrw.gMat,
    ``SingularityLab.Geometry.Flrw.ginvMat,
    ``SingularityLab.Geometry.Flrw.ctrlG]
  for r in coreDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ notions ++ curv).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: model definition {r} reaches {hits}"
  -- the vacuity diagnostic is independent of every HP theorem and every package notion
  let indep : List Name := [``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic,
    ``SingularityLab.Geometry.Flrw.no_complete_future_timelike_geodesic,
    ``SingularityLab.Geometry.Flrw.no_complete_future_null_geodesic,
    ``SingularityLab.Geometry.Flrw.geod_momentum,
    ``SingularityLab.Geometry.Flrw.geod_energy,
    ``SingularityLab.Geometry.Flrw.clock_deriv_sq,
    ``SingularityLab.Geometry.Flrw.clock_hasDerivAt,
    ``SingularityLab.Geometry.Flrw.false_of_deriv_ge,
    ``SingularityLab.Geometry.Flrw.ctrl_geodesic]
  for r in indep do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ notions).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: vacuity diagnostic {r} reaches {hits}"
  -- chronology, genericity, trapping, ¬Old and NCC do not use any HP conclusion
  let hypo : List Name := [``SingularityLab.Geometry.Flrw.isChronological,
    ``SingularityLab.Geometry.Flrw.clock_lt_of_causalCurve,
    ``SingularityLab.Geometry.Flrw.causalGeneric,
    ``SingularityLab.Geometry.Flrw.isGenericAt_of_ne,
    ``SingularityLab.Geometry.Flrw.isClosedTrappedSurface_one,
    ``SingularityLab.Geometry.Flrw.hpTrappingCondition,
    ``SingularityLab.Geometry.Flrw.isTrappedPatch_one,
    ``SingularityLab.Geometry.Flrw.not_ricciConvergence,
    ``SingularityLab.Geometry.Flrw.nullRicciConvergence,
    ``SingularityLab.Geometry.Flrw.not_isClosedTrappedSurface_quarter,
    ``SingularityLab.Geometry.Flrw.quarter_bad]
  for r in hypo do
    let (ds, _, _) := sgDepsMod env r
    let hits := hpConcl.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: hypothesis proof {r} reaches {hits}"
  -- positive controls: the actual objects are on the proof paths
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.Flrw.Γ_eq, ``LorentzMetric.g_Γ),
    (``SingularityLab.Geometry.Flrw.riem_eq, ``LorentzMetric.riem),
    (``SingularityLab.Geometry.Flrw.riem_eq, ``SingularityLab.Geometry.Flrw.fderiv_Γ_apply),
    (``SingularityLab.Geometry.Flrw.riem_eq, ``SingularityLab.Geometry.Flrw.Γ_eq),
    (``SingularityLab.Geometry.Flrw.ricci_eq, ``LorentzMetric.ricci),
    (``SingularityLab.Geometry.Flrw.ricci_eq, ``SingularityLab.Geometry.Flrw.riem_eq),
    (``SingularityLab.Geometry.Flrw.scalar_eq, ``SingularityLab.Geometry.Flrw.ricci_eq),
    (``SingularityLab.Geometry.Flrw.not_ricciConvergence, ``SingularityLab.Geometry.Flrw.negRicci_witness),
    (``SingularityLab.Geometry.Flrw.negRicci_witness, ``SingularityLab.Geometry.Flrw.ricci_eq),
    (``SingularityLab.Geometry.Flrw.nullRicciConvergence, ``SingularityLab.Geometry.Flrw.ricci_null),
    (``SingularityLab.Geometry.Flrw.ricci_null, ``SingularityLab.Geometry.Flrw.ricci_eq),
    (``SingularityLab.Geometry.Flrw.isChronological, ``SingularityLab.Geometry.Flrw.clock_lt_of_causalCurve),
    (``SingularityLab.Geometry.Flrw.clock_lt_of_causalCurve, ``SingularityLab.Geometry.Flrw.coord_lt_of_piece),
    (``SingularityLab.Geometry.Flrw.coord_lt_of_piece, ``strictAntiOn_of_deriv_neg),
    (``SingularityLab.Geometry.Flrw.coord_lt_of_piece, ``SingularityLab.Geometry.Flrw.isFutureVec_iff),
    (``SingularityLab.Geometry.Flrw.causalGeneric, ``SingularityLab.Geometry.Flrw.isGenericAt_of_cCone),
    (``SingularityLab.Geometry.Flrw.isGenericAt_of_ne, ``LorentzMetric.isGenericVec_iff),
    (``SingularityLab.Geometry.Flrw.isGenericAt_of_ne, ``SingularityLab.Geometry.Flrw.tidalForm_self),
    (``SingularityLab.Geometry.Flrw.tidalForm_self, ``SingularityLab.Geometry.Flrw.riem_eq),
    (``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic, ``SingularityLab.Geometry.Flrw.geod_momentum),
    (``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic, ``SingularityLab.Geometry.Flrw.geod_energy),
    (``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic, ``SingularityLab.Geometry.Flrw.clock_deriv_sq),
    (``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic, ``SingularityLab.Geometry.Flrw.false_of_deriv_ge),
    (``SingularityLab.Geometry.Flrw.geod_energy, ``LorentzSpacetime.IsSpacetimeGeodesic.gA_vel_const),
    (``SingularityLab.Geometry.Flrw.geod_momentum, ``SingularityLab.Geometry.Flrw.hasDerivAt_deriv_coord),
    (``SingularityLab.Geometry.Flrw.hasDerivAt_deriv_coord, ``SingularityLab.Geometry.Flrw.Γ_eq),
    (``SingularityLab.Geometry.Flrw.timelikePlateauAverage, ``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic),
    (``SingularityLab.Geometry.Flrw.nullHalfLinePlateauAverage, ``LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.Flrw.nullHalfLinePlateauAverage, ``SingularityLab.Geometry.Flrw.nullRicciConvergence),
    (``SingularityLab.Geometry.Flrw.ctrl_geodesic, ``SingularityLab.Geometry.Flrw.Γ_eq),
    (``SingularityLab.Geometry.Flrw.isTrappedPatch_one, ``SingularityLab.Geometry.Flrw.future_null_normal_trace),
    (``SingularityLab.Geometry.Flrw.future_null_normal_trace, ``SingularityLab.Geometry.Flrw.normal_trace),
    (``SingularityLab.Geometry.Flrw.normal_trace, ``SingularityLab.Geometry.Flrw.secondFF_diag),
    (``SingularityLab.Geometry.Flrw.secondFF_diag, ``SingularityLab.Geometry.Flrw.Γ_eq),
    (``SingularityLab.Geometry.Flrw.normal_trace, ``SingularityLab.Geometry.Flrw.patch_second),
    (``SingularityLab.Geometry.Flrw.null_normal_cases, ``SingularityLab.Geometry.IsLorentzian.null_normal_dichotomy),
    (``SingularityLab.Geometry.Flrw.isClosedTrappedSurface_one, ``SingularityLab.Geometry.Flrw.isSpacelikeSubmanifold_sphere),
    (``SingularityLab.Geometry.Flrw.isSpacelikeSubmanifold_sphere, ``SingularityLab.Geometry.Flrw.stPatch),
    (``SingularityLab.Geometry.Flrw.stPhi_spacelike, ``SingularityLab.Geometry.Flrw.fderiv_stPhi),
    (``SingularityLab.Geometry.Flrw.isClosedTrappedSurface_one, ``SingularityLab.Geometry.Flrw.isCompact_sphere),
    (``SingularityLab.Geometry.Flrw.not_isClosedTrappedSurface_quarter, ``SingularityLab.Geometry.Flrw.quarter_bad),
    (``SingularityLab.Geometry.Flrw.quarter_bad, ``SingularityLab.Geometry.Flrw.patch_exists_orthonormal),
    (``SingularityLab.Geometry.Flrw.quarter_bad, ``SingularityLab.Geometry.Flrw.normal_trace),
    (``SingularityLab.Geometry.Flrw.flrw_sg06_root, ``LorentzSpacetime.hawking_penrose_halfline),
    (``SingularityLab.Geometry.Flrw.flrw_sg06_root, ``LorentzSpacetime.hawking_penrose_halfline_witness),
    (``SingularityLab.Geometry.Flrw.flrw_sg06_root, ``SingularityLab.Geometry.Flrw.hpTrappingCondition),
    (``SingularityLab.Geometry.Flrw.package_strict, ``LorentzSpacetime.RicciConvergence.average_and_halfline),
    (``SingularityLab.Geometry.Flrw.package_strict, ``SingularityLab.Geometry.Flrw.flrw_H_new_not_old),
    (``SingularityLab.Geometry.Flrw.flrw_H_new_not_old, ``SingularityLab.Geometry.Flrw.causalGeneric),
    (``SingularityLab.Geometry.Flrw.flrw_H_new_not_old, ``SingularityLab.Geometry.Flrw.isChronological),
    (``SingularityLab.Geometry.Flrw.flrw_H_new_not_old, ``SingularityLab.Geometry.Flrw.not_ricciConvergence),
    (``SingularityLab.Geometry.Flrw.vacuous_strictness, ``SingularityLab.Geometry.Flrw.no_complete_future_null_geodesic),
    (``SingularityLab.Geometry.Flrw.quarter_control, ``SingularityLab.Geometry.Flrw.not_isClosedTrappedSurface_quarter),
    (``SingularityLab.Geometry.Flrw.controlP_scope, ``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness),
    (``SingularityLab.Geometry.Flrw.controlP_scope, ``SingularityLab.Geometry.PlaneWave.not_causalGeneric),
    (``SingularityLab.Geometry.Flrw.sg13_package, ``SingularityLab.Geometry.Flrw.flrw_sg06_root),
    (``SingularityLab.Geometry.Flrw.sg13_package, ``SingularityLab.Geometry.Flrw.vacuous_strictness)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control (copied from the SG-12 audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-13 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreDefs.length} model definitions free of curvature objects, package notions and HP conclusions; {indep.length} vacuity-diagnostic results free of HP theorems and package notions; {hypo.length} hypothesis proofs free of HP conclusions; {pos.length} positive controls (Koszul Γ, trace Ricci, genericity iff, geodesic equation/energy, null-normal dichotomy, stereographic patch, SG-06 root and witness, Old⇒New, vacuity mechanism, controlP scope)"

#sg_audit

#sg13_dep_check

#print axioms SingularityLab.Geometry.Flrw.sdot
#print axioms SingularityLab.Geometry.Flrw.g
#print axioms SingularityLab.Geometry.Flrw.g_apply
#print axioms SingularityLab.Geometry.Flrw.g_symm
#print axioms SingularityLab.Geometry.Flrw.sdot_self_nonneg
#print axioms SingularityLab.Geometry.Flrw.isLorentzian_g
#print axioms SingularityLab.Geometry.Flrw.contDiff_g
#print axioms SingularityLab.Geometry.Flrw.metric
#print axioms SingularityLab.Geometry.Flrw.tf
#print axioms SingularityLab.Geometry.Flrw.g_tf_tf
#print axioms SingularityLab.Geometry.Flrw.spacetime
#print axioms SingularityLab.Geometry.Flrw.clock
#print axioms SingularityLab.Geometry.Flrw.sphere
#print axioms SingularityLab.Geometry.Flrw.stQ
#print axioms SingularityLab.Geometry.Flrw.stPhi
#print axioms SingularityLab.Geometry.Flrw.stPsi
#print axioms SingularityLab.Geometry.Flrw.stU
#print axioms SingularityLab.Geometry.Flrw.kOut
#print axioms SingularityLab.Geometry.Flrw.kIn
#print axioms SingularityLab.Geometry.Flrw.Gam
#print axioms SingularityLab.Geometry.Flrw.DGam
#print axioms SingularityLab.Geometry.Flrw.Rf
#print axioms SingularityLab.Geometry.Flrw.gMat
#print axioms SingularityLab.Geometry.Flrw.ginvMat
#print axioms SingularityLab.Geometry.Flrw.ctrlG
#print axioms SingularityLab.Geometry.Flrw.exp4_eq
#print axioms SingularityLab.Geometry.Flrw.exp2_mul_neg
#print axioms SingularityLab.Geometry.Flrw.exp4_mul_neg
#print axioms SingularityLab.Geometry.Flrw.exp_sq
#print axioms SingularityLab.Geometry.Flrw.exp_four
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_exp_line
#print axioms SingularityLab.Geometry.Flrw.sp
#print axioms SingularityLab.Geometry.Flrw.sp_apply
#print axioms SingularityLab.Geometry.Flrw.g_eq_sp
#print axioms SingularityLab.Geometry.Flrw.fderiv_g
#print axioms SingularityLab.Geometry.Flrw.fderiv_g_apply
#print axioms SingularityLab.Geometry.Flrw.metric_g
#print axioms SingularityLab.Geometry.Flrw.g_Γ_eq
#print axioms SingularityLab.Geometry.Flrw.sdot_ev_zero
#print axioms SingularityLab.Geometry.Flrw.Γ_apply_zero
#print axioms SingularityLab.Geometry.Flrw.Γ_apply_succ
#print axioms SingularityLab.Geometry.Flrw.Γ_eq
#print axioms SingularityLab.Geometry.Flrw.Γ_coord
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_Gam_line
#print axioms SingularityLab.Geometry.Flrw.fderiv_Γ_apply
#print axioms SingularityLab.Geometry.Flrw.riem_eq
#print axioms SingularityLab.Geometry.Flrw.ricci_eq
#print axioms SingularityLab.Geometry.Flrw.ricci_coord
#print axioms SingularityLab.Geometry.Flrw.gMat_mul_ginvMat
#print axioms SingularityLab.Geometry.Flrw.scalar_eq
#print axioms SingularityLab.Geometry.Flrw.spacetime_metric
#print axioms SingularityLab.Geometry.Flrw.spacetime_met
#print axioms SingularityLab.Geometry.Flrw.met_g_apply
#print axioms SingularityLab.Geometry.Flrw.met_ricci
#print axioms SingularityLab.Geometry.Flrw.timeAt_eq
#print axioms SingularityLab.Geometry.Flrw.g_negev_left
#print axioms SingularityLab.Geometry.Flrw.isFutureVec_iff
#print axioms SingularityLab.Geometry.Flrw.clock_neg
#print axioms SingularityLab.Geometry.Flrw.g_clock_form
#print axioms SingularityLab.Geometry.Flrw.negRicci_witness
#print axioms SingularityLab.Geometry.Flrw.not_ricciConvergence
#print axioms SingularityLab.Geometry.Flrw.ricci_null
#print axioms SingularityLab.Geometry.Flrw.nullRicciConvergence
#print axioms SingularityLab.Geometry.Flrw.clock_lt_of_coord_lt
#print axioms SingularityLab.Geometry.Flrw.coord_lt_of_piece
#print axioms SingularityLab.Geometry.Flrw.clock_lt_of_causalCurve
#print axioms SingularityLab.Geometry.Flrw.isChronological
#print axioms SingularityLab.Geometry.Flrw.tidalForm_self
#print axioms SingularityLab.Geometry.Flrw.exists_perp_spatial
#print axioms SingularityLab.Geometry.Flrw.isGenericAt_of_ne
#print axioms SingularityLab.Geometry.Flrw.isGenericAt_of_cCone
#print axioms SingularityLab.Geometry.Flrw.causalGeneric
#print axioms SingularityLab.Geometry.Flrw.isSpacetimeGeodesic_iff
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_coord
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_deriv_coord
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_momentum
#print axioms SingularityLab.Geometry.Flrw.geod_momentum
#print axioms SingularityLab.Geometry.Flrw.gA_eq
#print axioms SingularityLab.Geometry.Flrw.geod_energy
#print axioms SingularityLab.Geometry.Flrw.clock_hasDerivAt
#print axioms SingularityLab.Geometry.Flrw.clock_deriv_sq
#print axioms SingularityLab.Geometry.Flrw.false_of_deriv_ge
#print axioms SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic
#print axioms SingularityLab.Geometry.Flrw.no_complete_future_timelike_geodesic
#print axioms SingularityLab.Geometry.Flrw.no_complete_future_null_geodesic
#print axioms SingularityLab.Geometry.Flrw.timelikePlateauAverage
#print axioms SingularityLab.Geometry.Flrw.nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.Flrw.ctrlV
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_ctrlG
#print axioms SingularityLab.Geometry.Flrw.deriv_ctrlG
#print axioms SingularityLab.Geometry.Flrw.exp_two_log
#print axioms SingularityLab.Geometry.Flrw.ctrl_geodesic
#print axioms SingularityLab.Geometry.Flrw.sphere_nonempty
#print axioms SingularityLab.Geometry.Flrw.sphere_sq_le
#print axioms SingularityLab.Geometry.Flrw.isCompact_sphere
#print axioms SingularityLab.Geometry.Flrw.stQ_pos
#print axioms SingularityLab.Geometry.Flrw.contDiff_coord
#print axioms SingularityLab.Geometry.Flrw.contDiff_stQ
#print axioms SingularityLab.Geometry.Flrw.contDiff_stPhi
#print axioms SingularityLab.Geometry.Flrw.ydot
#print axioms SingularityLab.Geometry.Flrw.stD
#print axioms SingularityLab.Geometry.Flrw.line_coord
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_stQ_line
#print axioms SingularityLab.Geometry.Flrw.stQ_line_zero
#print axioms SingularityLab.Geometry.Flrw.hasDerivAt_stPhi_line
#print axioms SingularityLab.Geometry.Flrw.fderiv_stPhi
#print axioms SingularityLab.Geometry.Flrw.stD_sq
#print axioms SingularityLab.Geometry.Flrw.stPhi_zero
#print axioms SingularityLab.Geometry.Flrw.stPhi_spacelike
#print axioms SingularityLab.Geometry.Flrw.stPhi_mem
#print axioms SingularityLab.Geometry.Flrw.stPhi_stPsi
#print axioms SingularityLab.Geometry.Flrw.stPhi_den
#print axioms SingularityLab.Geometry.Flrw.stPsi_stPhi
#print axioms SingularityLab.Geometry.Flrw.isOpen_stU
#print axioms SingularityLab.Geometry.Flrw.stPsi_continuousOn
#print axioms SingularityLab.Geometry.Flrw.stPhi_image
#print axioms SingularityLab.Geometry.Flrw.stPatch
#print axioms SingularityLab.Geometry.Flrw.isSpacelikeSubmanifold_sphere
#print axioms SingularityLab.Geometry.Flrw.patch_e
#print axioms SingularityLab.Geometry.Flrw.patch_mem
#print axioms SingularityLab.Geometry.Flrw.patch_hasFDerivAt
#print axioms SingularityLab.Geometry.Flrw.patch_hasFDerivAt2
#print axioms SingularityLab.Geometry.Flrw.patch_d0
#print axioms SingularityLab.Geometry.Flrw.patch_dd0
#print axioms SingularityLab.Geometry.Flrw.patch_sdot_d
#print axioms SingularityLab.Geometry.Flrw.patch_second
#print axioms SingularityLab.Geometry.Flrw.patch_sdot_dd
#print axioms SingularityLab.Geometry.Flrw.g_sphere
#print axioms SingularityLab.Geometry.Flrw.secondFF_eq
#print axioms SingularityLab.Geometry.Flrw.secondFF_diag
#print axioms SingularityLab.Geometry.Flrw.patch_injective
#print axioms SingularityLab.Geometry.Flrw.sdot_kOut
#print axioms SingularityLab.Geometry.Flrw.sdot_kIn
#print axioms SingularityLab.Geometry.Flrw.sphere_sdot
#print axioms SingularityLab.Geometry.Flrw.kOut_null
#print axioms SingularityLab.Geometry.Flrw.kIn_null
#print axioms SingularityLab.Geometry.Flrw.kOut_kIn
#print axioms SingularityLab.Geometry.Flrw.kOut_normal
#print axioms SingularityLab.Geometry.Flrw.kIn_normal
#print axioms SingularityLab.Geometry.Flrw.null_normal_cases
#print axioms SingularityLab.Geometry.Flrw.null_normal_parallel
#print axioms SingularityLab.Geometry.Flrw.orthonormal_sdot
#print axioms SingularityLab.Geometry.Flrw.patch_exists_orthonormal
#print axioms SingularityLab.Geometry.Flrw.normal_trace
#print axioms SingularityLab.Geometry.Flrw.future_null_normal_trace
#print axioms SingularityLab.Geometry.Flrw.isTrappedPatch_one
#print axioms SingularityLab.Geometry.Flrw.isClosedTrappedSurface_one
#print axioms SingularityLab.Geometry.Flrw.hpTrappingCondition
#print axioms SingularityLab.Geometry.Flrw.quarter_bad
#print axioms SingularityLab.Geometry.Flrw.not_isTrappedPatch_quarter
#print axioms SingularityLab.Geometry.Flrw.not_isClosedTrappedSurface_quarter
#print axioms SingularityLab.Geometry.Flrw.flrw_H_new_not_old
#print axioms SingularityLab.Geometry.Flrw.flrw_sg06_root
#print axioms SingularityLab.Geometry.Flrw.package_strict
#print axioms SingularityLab.Geometry.Flrw.vacuous_strictness
#print axioms SingularityLab.Geometry.Flrw.quarter_control
#print axioms SingularityLab.Geometry.Flrw.controlP_scope
#print axioms SingularityLab.Geometry.Flrw.sg13_package

#print SingularityLab.Geometry.Flrw.sdot
#print SingularityLab.Geometry.Flrw.g
#print SingularityLab.Geometry.Flrw.metric
#print SingularityLab.Geometry.Flrw.tf
#print SingularityLab.Geometry.Flrw.spacetime
#print SingularityLab.Geometry.Flrw.clock
#print SingularityLab.Geometry.Flrw.sphere
#print SingularityLab.Geometry.Flrw.stQ
#print SingularityLab.Geometry.Flrw.stPhi
#print SingularityLab.Geometry.Flrw.stPsi
#print SingularityLab.Geometry.Flrw.stU
#print SingularityLab.Geometry.Flrw.kOut
#print SingularityLab.Geometry.Flrw.kIn
#print SingularityLab.Geometry.Flrw.Gam
#print SingularityLab.Geometry.Flrw.DGam
#print SingularityLab.Geometry.Flrw.Rf
#print SingularityLab.Geometry.Flrw.gMat
#print SingularityLab.Geometry.Flrw.ginvMat
#print SingularityLab.Geometry.Flrw.ctrlG
#print SingularityLab.Geometry.Flrw.sp
#print SingularityLab.Geometry.Flrw.ctrlV
#print SingularityLab.Geometry.Flrw.ydot
#print SingularityLab.Geometry.Flrw.stD
#print SingularityLab.Geometry.Flrw.stPatch

open SingularityLab.Geometry

set_option pp.all true in
#check @Flrw.flrw_H_new_not_old
set_option pp.all true in
#check @Flrw.flrw_sg06_root
set_option pp.all true in
#check @Flrw.package_strict
set_option pp.all true in
#check @Flrw.vacuous_strictness
set_option pp.all true in
#check @Flrw.quarter_control
set_option pp.all true in
#check @Flrw.controlP_scope
set_option pp.all true in
#check @Flrw.no_complete_future_causal_geodesic
set_option pp.all true in
#check @Flrw.isChronological
set_option pp.all true in
#check @Flrw.causalGeneric
set_option pp.all true in
#check @Flrw.isGenericAt_of_ne
set_option pp.all true in
#check @Flrw.isClosedTrappedSurface_one
set_option pp.all true in
#check @Flrw.hpTrappingCondition
set_option pp.all true in
#check @Flrw.normal_trace
set_option pp.all true in
#check @Flrw.future_null_normal_trace
set_option pp.all true in
#check @Flrw.not_isClosedTrappedSurface_quarter
set_option pp.all true in
#check @Flrw.ricci_eq
set_option pp.all true in
#check @Flrw.not_ricciConvergence
set_option pp.all true in
#check @Flrw.nullRicciConvergence
set_option pp.all true in
#check @Flrw.timelikePlateauAverage
set_option pp.all true in
#check @Flrw.nullHalfLinePlateauAverage
set_option pp.all true in
#check @Flrw.ctrl_geodesic
set_option pp.all true in
#check @Flrw.Γ_eq

#sg_audit_local
