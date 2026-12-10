import SingularityLab

/-!
# SG-12 audit (whole library: SG-01 … SG-12 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG11RAudit.lean`.)
2. `#sg12_dep_check` — dependency layering for the four SG-12 modules (`PointConeVariation`,
   `PointConeArea`, `PointConeTrigger`, `ConeAreaControls`):
   * every target module must exist and be non-empty;
   * **core definitions** (`coneDir`, `IsConeFrame`, `coneFamily`, `coneSlice`, `coneJ`, `coneGram`,
     `coneArea`, `coneTheta`, `AreaReconvergingWith`, `AreaReconvergingDir`, the cone predicates)
     must not reach the old reconvergence/conjugate predicates, any HP conclusion, Ricci/NCC,
     averages, genericity, chronology, completeness, EFE/KG or budgets, and must reach the actual
     family (`geodAt`, `varField`), the metric pairing `gA`, `Matrix.det`, `Real.sqrt`, `deriv`,
     `Real.log`;
   * **the bridge** (`areaReconvergingDir_iff`, its two directions, the cone iffs, the trigger iff)
     must not reach Ricci/NCC, averages, genericity, chronology, completeness, EFE/KG, budgets or an
     HP conclusion, and must reach `geodFamily_jacobi`, Jacobi uniqueness, the area/θ identities, the
     first-caustic argument and the old predicates it is compared with;
   * the classical area root must pass through `hawking_penrose_classical`;
   * the q = 2 and Minkowski controls must call the general bridge and the actual Jacobi
     uniqueness/realisation path.
3. `#print axioms` of every SG-12 declaration (128), `#print` of the new definitions, `pp.all` of
   the headline types; the fixed expected-type harness is `audit/SG12Expected.lean`.
4. `#sg_audit_local` (audit source self-coverage).

SG11RAudit / SG11Audit / SG10…SG06 remain regressions, executed by `scripts/sg12_verify.sh`.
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
elab "#sg12_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.PointConeVariation,
    `SingularityLab.Geometry.PointConeArea, `SingularityLab.Geometry.PointConeTrigger,
    `SingularityLab.Geometry.ConeAreaControls]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- physics / causality / global hypotheses the bridge must not consume
  let physics : List Name := [``LorentzSpacetime.RicciConvergence,
    ``LorentzSpacetime.NullRicciConvergence, ``LorentzSpacetime.TimelikeRicciConvergence,
    ``LorentzSpacetime.TimelikePlateauAverage, ``LorentzSpacetime.NullHalfLinePlateauAverage,
    ``LorentzSpacetime.CausalGeneric, ``LorentzSpacetime.IsGenericAt,
    ``LorentzSpacetime.IsChronological, ``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.EinsteinEquation, ``LorentzSpacetime.ScalarEinsteinEquation,
    ``LorentzSpacetime.KleinGordon, ``LorentzSpacetime.EinsteinKGSystem,
    ``SingularityLab.MatrixODE.PlateauFocusingBudget,
    ``LorentzSpacetime.HPFiniteBudgetTrappingCondition,
    ``LorentzSpacetime.IsFutureTrapped, ``LorentzSpacetime.hawking_penrose,
    ``LorentzSpacetime.AllCausalGeodesicsConjugate, ``LorentzSpacetime.hawking_penrose_classical]
  -- the core definitions must in addition not reach the old trigger or conjugate predicates
  let oldPred : List Name := [``LorentzSpacetime.IsReconvergingDir,
    ``LorentzSpacetime.IsFutureReconvergingCone, ``LorentzSpacetime.IsPastReconvergingCone,
    ``LorentzSpacetime.IsConjugateAlong, ``LorentzMetric.IsConjugate,
    ``LorentzSpacetime.HPTrappingCondition]
  let coreDefs : List Name := [``SingularityLab.Geometry.coneDir, ``LorentzSpacetime.IsConeFrame,
    ``LorentzSpacetime.coneFamily, ``LorentzSpacetime.coneSlice, ``LorentzSpacetime.coneJ,
    ``LorentzSpacetime.coneGram, ``LorentzSpacetime.coneArea, ``LorentzSpacetime.coneTheta,
    ``LorentzSpacetime.AreaReconvergingWith, ``LorentzSpacetime.AreaReconvergingDir,
    ``LorentzSpacetime.IsFutureAreaReconvergingCone, ``LorentzSpacetime.IsPastAreaReconvergingCone]
  for r in coreDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (physics ++ oldPred).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: core definition {r} reaches {hits}"
  let bridge : List Name := [``LorentzSpacetime.areaReconvergingDir_iff,
    ``LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir,
    ``LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir,
    ``LorentzSpacetime.isFutureAreaReconvergingCone_iff,
    ``LorentzSpacetime.isPastAreaReconvergingCone_iff,
    ``LorentzSpacetime.hpTrappingConditionArea_iff,
    ``LorentzSpacetime.hpTrappingConditionAreaDual_iff,
    ``LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff,
    ``LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff,
    ``LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero,
    ``LorentzSpacetime.IsConeFrame.exists_vertex_divergence,
    ``LorentzSpacetime.IsConeFrame.coneArea_frame_indep,
    ``LorentzSpacetime.IsConeFrame.coneTheta_smul,
    ``LorentzSpacetime.HPTrappingConditionArea]
  for r in bridge do
    let (ds, _, _) := sgDepsMod env r
    let hits := physics.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: bridge {r} reaches {hits}"
  -- positive controls: the actual objects are on the proof paths
  let pos : List (Name × Name) := [
    (``LorentzSpacetime.coneJ, ``SingularityLab.Geometry.LorentzSpacetime.varField),
    (``LorentzSpacetime.coneJ, ``LorentzSpacetime.geodAt),
    (``LorentzSpacetime.coneGram, ``LorentzSpacetime.gA),
    (``LorentzSpacetime.coneArea, ``Matrix.det),
    (``LorentzSpacetime.coneArea, ``Real.sqrt),
    (``LorentzSpacetime.coneTheta, ``deriv),
    (``LorentzSpacetime.coneTheta, ``Real.log),
    (``LorentzSpacetime.AreaReconvergingDir, ``LorentzSpacetime.coneTheta),
    (``LorentzSpacetime.AreaReconvergingDir, ``LorentzSpacetime.geodDom),
    (``LorentzSpacetime.coneJ_jacobi, ``LorentzSpacetime.geodFamily_jacobi),
    (``LorentzSpacetime.coneFamily_goodPt, ``LorentzSpacetime.geodFamilyP_good),
    (``LorentzSpacetime.IsConeFrame.coneGram_eq, ``LorentzMetric.null_expand),
    (``LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea, ``SingularityLab.MatrixODE.hasDerivAt_det_theta),
    (``LorentzSpacetime.IsConeFrame.tendsto_coneMatA_div, ``LorentzSpacetime.point_source_matricesA),
    (``LorentzSpacetime.IsConeFrame.coneJ_frame_change, ``LorentzSpacetime.IsJacobiAlong.eqOn),
    (``LorentzSpacetime.coneJ_smul, ``LorentzSpacetime.geodAt_smul),
    (``LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff, ``LorentzSpacetime.conjugate_of_det_zero_null_along),
    (``LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff, ``LorentzSpacetime.IsJacobiAlong.eqOn),
    (``LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff, ``LorentzSpacetime.IsConjugateAlong),
    (``LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero, ``exists_deriv_eq_slope),
    (``LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero, ``LorentzSpacetime.IsConeFrame.exists_vertex_divergence),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.IsReconvergingDir),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.IsConeFrame.coneTheta_eq_theta),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.coneJ_jacobi),
    (``LorentzSpacetime.areaReconvergingDir_iff, ``LorentzSpacetime.geodFamily_jacobi),
    (``LorentzSpacetime.isPastAreaReconvergingCone_iff, ``LorentzSpacetime.rev),
    (``LorentzSpacetime.hawking_penrose_classical_area, ``LorentzSpacetime.hawking_penrose_classical),
    (``LorentzSpacetime.hawking_penrose_classical_area, ``LorentzSpacetime.hpTrappingConditionArea_iff),
    (``LorentzSpacetime.hawking_penrose_classical_area_witness, ``LorentzSpacetime.exists_incomplete_end),
    (``LorentzSpacetime.HPTrappingConditionArea, ``LorentzSpacetime.IsClosedTrappedSurface),
    (``LorentzSpacetime.HPTrappingConditionArea, ``LorentzSpacetime.IsPastAreaReconvergingCone),
    (``LorentzSpacetime.HPTrappingConditionArea, ``LorentzSpacetime.IsCompactSpacelikeHypersurface),
    (``SingularityLab.Geometry.PlaneWave.pw_coneJ, ``LorentzSpacetime.coneJ_jacobi),
    (``SingularityLab.Geometry.PlaneWave.pw_coneJ, ``LorentzSpacetime.geodFamily_jacobi),
    (``SingularityLab.Geometry.PlaneWave.pw_coneJ, ``LorentzSpacetime.IsJacobiAlong.eqOn),
    (``SingularityLab.Geometry.PlaneWave.pw_coneJ, ``SingularityLab.Geometry.PlaneWave.isJacobi_sin),
    (``SingularityLab.Geometry.PlaneWave.pw_coneArea, ``LorentzSpacetime.IsConeFrame.coneArea_eq_abs_det),
    (``SingularityLab.Geometry.PlaneWave.pw_coneTheta, ``LorentzSpacetime.IsConeFrame.coneTheta_eq_theta),
    (``SingularityLab.Geometry.PlaneWave.pw_caustic_pi, ``LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff),
    (``SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area, ``LorentzSpacetime.areaReconvergingDir_iff),
    (``SingularityLab.Geometry.Minkowski.mink_coneJ, ``LorentzSpacetime.coneJ_jacobi),
    (``SingularityLab.Geometry.Minkowski.mink_coneJ, ``LorentzSpacetime.IsJacobiAlong.eqOn),
    (``SingularityLab.Geometry.Minkowski.mink_not_areaReconvergingDir, ``LorentzSpacetime.IsConeFrame.coneTheta_frame_indep),
    (``SingularityLab.Geometry.Minkowski.mink_not_isReconvergingDir, ``LorentzSpacetime.areaReconvergingDir_iff),
    (``SingularityLab.Geometry.Minkowski.mink_vertex_not_conjugate, ``LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff),
    (``SingularityLab.Geometry.Minkowski.mink_coneArea_two, ``LorentzSpacetime.coneArea_smul),
    (``SingularityLab.Geometry.Minkowski.mink_coneTheta_two, ``LorentzSpacetime.IsConeFrame.coneTheta_smul),
    (``SingularityLab.Geometry.Minkowski.mink_coneArea_reflect, ``LorentzSpacetime.IsConeFrame.coneArea_frame_indep)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  -- the q = 2 control is not causally generic (scope), recorded
  let (dsScope, _, _) := sgDepsMod env ``SingularityLab.Geometry.PlaneWave.pw_cone_scope
  unless dsScope.contains ``SingularityLab.Geometry.PlaneWave.not_causalGeneric_qTwo do
    throwError m!"SG-DEP FAIL: pw_cone_scope does not record ¬CausalGeneric"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control (copied from the SG-11R audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-12 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreDefs.length} core definitions free of the old trigger/conjugate predicates, HP conclusions and physics/causality/global hypotheses; {bridge.length} bridge results free of physics/causality/global hypotheses and HP conclusions; {pos.length} positive controls (actual family, Jacobi realisation/uniqueness, area/θ identities, first caustic, general bridge in both controls)"

#sg_audit

#sg12_dep_check

#print axioms SingularityLab.Geometry.coneDir
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneFamily
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneSlice
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneJ
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneGram
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneArea
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneTheta
#print axioms SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingWith
#print axioms SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone
#print axioms SingularityLab.Geometry.coneDir_zero
#print axioms SingularityLab.Geometry.coneDir_single
#print axioms SingularityLab.Geometry.contDiff_coneDir
#print axioms SingularityLab.Geometry.trD_coneDir
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_coneFrame
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneDir_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.eventually_cCone
#print axioms SingularityLab.Geometry.LorentzSpacetime.dataPP_cone
#print axioms SingularityLab.Geometry.LorentzSpacetime.dataVP_cone
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneFamily_goodPt
#print axioms SingularityLab.Geometry.LorentzSpacetime.dataP_slice
#print axioms SingularityLab.Geometry.LorentzSpacetime.dataV_slice
#print axioms SingularityLab.Geometry.LorentzSpacetime.contDiff_slice_data
#print axioms SingularityLab.Geometry.LorentzSpacetime.slice_family_eq
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneSlice_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneSlice_goodPt
#print axioms SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_coneDir_single
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneJ_jacobi
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneSlice_curveDiffAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.rep_coneJ_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneFamily_chart_data
#print axioms SingularityLab.MatrixODE.HasMDerivAt.matrixContinuousAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.gA_geodAt_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_frameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp0
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_decomp
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneGram_eq
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_abs_det
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.matrix_data
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eventuallyEq
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.continuousAt_coneArea
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_eq_theta
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea_theta
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_coneArea
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.point_source
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneMatA_div
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneArea_div_sq
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_mul_coneTheta
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_vertex_divergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.add_tangent
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_frame_change
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.frameMatrix_orth
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_frame_indep
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_frame_indep
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_congr
#print axioms SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff_forall
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneGram_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.mem_geodDom_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneDir_single_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneJ_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneArea_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionAreaDual
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.ne_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.coneArea_nonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.gA_vel_affine
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.isConeFrame_of_frameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir
#print axioms SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureAreaReconvergingCone_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastAreaReconvergingCone_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionArea_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionAreaDual_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual_witness
#print axioms SingularityLab.Geometry.PlaneWave.pw_geodAt_spec
#print axioms SingularityLab.Geometry.PlaneWave.pw_geodDom
#print axioms SingularityLab.Geometry.PlaneWave.pw_geodAt
#print axioms SingularityLab.Geometry.PlaneWave.pw_mem
#print axioms SingularityLab.Geometry.PlaneWave.pw_frameAlong
#print axioms SingularityLab.Geometry.PlaneWave.pw_isConeFrame
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneJ
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneJ_eq
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneArea
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneTheta
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneTheta_pi_div_four
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneTheta_three_pi_div_four
#print axioms SingularityLab.Geometry.PlaneWave.pw_coneArea_pos
#print axioms SingularityLab.Geometry.PlaneWave.pw_caustic_pi
#print axioms SingularityLab.Geometry.PlaneWave.pw_areaReconvergingDir
#print axioms SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area
#print axioms SingularityLab.Geometry.PlaneWave.pw_cone_scope
#print axioms SingularityLab.Geometry.Minkowski.mink_g
#print axioms SingularityLab.Geometry.Minkowski.mink_rep
#print axioms SingularityLab.Geometry.Minkowski.mink_covDA
#print axioms SingularityLab.Geometry.Minkowski.mink_riemA
#print axioms SingularityLab.Geometry.Minkowski.mink_isJacobi_lin
#print axioms SingularityLab.Geometry.Minkowski.mink_isGeodesic_nullline
#print axioms SingularityLab.Geometry.Minkowski.mink_vel
#print axioms SingularityLab.Geometry.Minkowski.mink_geodAt_spec
#print axioms SingularityLab.Geometry.Minkowski.mink_mem
#print axioms SingularityLab.Geometry.Minkowski.mink_isConeFrame
#print axioms SingularityLab.Geometry.Minkowski.mink_coneJ
#print axioms SingularityLab.Geometry.Minkowski.mink_coneGram
#print axioms SingularityLab.Geometry.Minkowski.mink_coneArea
#print axioms SingularityLab.Geometry.Minkowski.mink_coneTheta
#print axioms SingularityLab.Geometry.Minkowski.mink_cCone
#print axioms SingularityLab.Geometry.Minkowski.mink_not_areaReconvergingDir
#print axioms SingularityLab.Geometry.Minkowski.mink_not_isReconvergingDir
#print axioms SingularityLab.Geometry.Minkowski.mink_vertex_not_conjugate
#print axioms SingularityLab.Geometry.Minkowski.mink_mem_two
#print axioms SingularityLab.Geometry.Minkowski.mink_coneArea_two
#print axioms SingularityLab.Geometry.Minkowski.mink_coneTheta_two
#print axioms SingularityLab.Geometry.Minkowski.mink_coneArea_reflect

#print SingularityLab.Geometry.coneDir
#print SingularityLab.Geometry.LorentzSpacetime.IsConeFrame
#print SingularityLab.Geometry.LorentzSpacetime.coneFamily
#print SingularityLab.Geometry.LorentzSpacetime.coneSlice
#print SingularityLab.Geometry.LorentzSpacetime.coneJ
#print SingularityLab.Geometry.LorentzSpacetime.coneGram
#print SingularityLab.Geometry.LorentzSpacetime.coneArea
#print SingularityLab.Geometry.LorentzSpacetime.coneTheta
#print SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingWith
#print SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionAreaDual

open SingularityLab.Geometry

set_option pp.all true in
#check @LorentzSpacetime.areaReconvergingDir_iff
set_option pp.all true in
#check @LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir
set_option pp.all true in
#check @LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir
set_option pp.all true in
#check @LorentzSpacetime.isFutureAreaReconvergingCone_iff
set_option pp.all true in
#check @LorentzSpacetime.isPastAreaReconvergingCone_iff
set_option pp.all true in
#check @LorentzSpacetime.hpTrappingConditionArea_iff
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_classical_area
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_classical_area_witness
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff
set_option pp.all true in
#check @LorentzSpacetime.coneJ_jacobi
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.coneGram_eq
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.exists_vertex_divergence
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.coneArea_frame_indep
set_option pp.all true in
#check @LorentzSpacetime.coneArea_smul
set_option pp.all true in
#check @LorentzSpacetime.IsConeFrame.coneTheta_smul
set_option pp.all true in
#check @PlaneWave.pw_isReconvergingDir_via_area
set_option pp.all true in
#check @Minkowski.mink_not_isReconvergingDir

#sg_audit_local
