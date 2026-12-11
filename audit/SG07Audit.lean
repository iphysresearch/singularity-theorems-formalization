import SingularityLab

/-!
# SG-07 audit (whole library: SG-01 … SG-07 modules)

1. `#sg_audit` (code unchanged from SG-04 … SG-06): every constant of every `SingularityLab` module
   in the actual import closure of this file — public, private and generated — is enumerated, its
   axiom closure is computed and the audit **fails** on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`; public constants are printed
   with kind/type/axioms and every elision `⋯` of the default print is classified.
2. `#sg07_dep_check` (module-membership traversal of SG-06, through private/generated constants):
   * tier A — every constant declared in the five SG-07 modules except the five strictness
     statements (whose types necessarily contain the old predicates) must not reach the pointwise
     `RicciConvergence`, `TimelikeRicciConvergence`, `NullRicciConvergence`,
     `ricciConvergence_iff_timelike`, nor any old pointwise ⇒ average comparison shortcut;
   * tier B — the strictness statements must not reach the comparison shortcuts
     (`NullRicciConvergence.nullHalfLinePlateauAverage`, `RicciConvergence.null_and_average`,
     `RicciConvergence.average_and_halfline`, `RicciConvergence.timelikePlateauAverage`,
     `RicciConvergence.nullRicciConvergence`, `TimelikeRicciConvergence.null_and_average`);
   * positive controls: the Minkowski comparison proofs do reach the shortcuts; the strictness root
     reaches `NullRicciConvergence`; the plane-wave results reach the actual constructions
     (`LorentzMetric.g_Γ`, `LorentzMetric.ricci`, `LorentzMetric.genTensor`, `u_affine`, the SG-06
     affine bridge); the private-constant control of SG-06.
3. `#print axioms` of the SG-07 results; deep `#print` of the new definitions and of the reused
   definitions they are bound to; `pp.all` of the new definitions/instance and the headline types.
4. `#sg_audit_local` (audit source self-coverage).

Earlier audit files (SG-01 … SG-06) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG07Audit.lean`.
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
constant declared in a `SingularityLab` module (constants of other modules cannot refer back to
`SingularityLab`, the import graph being acyclic).  Returns the closure, the number of project
constants traversed and the number of those whose name is not under the `SingularityLab`
namespace (private / `_root_` / other generated names). -/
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

/-- The SG-05 namespace-prefix traversal (for the private-constant positive control only). -/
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


elab "#sg07_dep_check" : command => do
  let env ← getEnv
  let shortcuts : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.timelikePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence.null_and_average]
  let pointwise : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike]
  let newMods : List Name := [`SingularityLab.Geometry.PlaneWaveMetric,
    `SingularityLab.Geometry.PlaneWaveCurvature, `SingularityLab.Geometry.PlaneWaveGeodesic,
    `SingularityLab.Geometry.PlaneWaveAverage, `SingularityLab.Geometry.PlaneWaveControls]
  -- strictness statements: their types contain the negated old predicates (tier B)
  let strictness : List Name := [
    ``SingularityLab.Geometry.PlaneWave.controlP_not_nullRicciConvergence,
    ``SingularityLab.Geometry.PlaneWave.controlP_not_timelikeRicciConvergence,
    ``SingularityLab.Geometry.PlaneWave.controlP_not_ricciConvergence,
    ``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness,
    ``SingularityLab.Geometry.PlaneWave.exists_spacetime_curvature_pair_strictness]
  let mut tierA : Array Name := #[]
  let mut tierB : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless newMods.contains mod do continue
    for n in env.header.moduleData[i]!.constNames do
      if strictness.any (fun c => c.isPrefixOf n) then tierB := tierB.push n
      else tierA := tierA.push n
  let forbiddenA := pointwise ++ shortcuts
  let mut offTotal := 0
  for r in tierA do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbiddenA.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {forbiddenA.length} forbidden"
  for r in tierB do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := shortcuts.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: strictness statement {r} depends on comparison shortcut {hits}"
    unless r.isInternal do
      logInfo m!"[dep-strict] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the {shortcuts.length} comparison shortcuts"
  -- positive controls: the checker sees the shortcuts / old predicates / actual constructions
  let controls : List (Name × Name) := [
    (``SingularityLab.Geometry.minkowski_timelikePlateauAverage,
      ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average),
    (``SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage,
      ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness, ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence),
    (``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness, ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence),
    (``SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness, ``SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage),
    (``SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff),
    (``SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage,
      ``SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous),
    (``SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage, ``SingularityLab.Geometry.PlaneWave.u_affine),
    (``SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage, ``SingularityLab.MatrixODE.twoSidedHalf_controlP),
    (``SingularityLab.Geometry.PlaneWave.u_affine, ``SingularityLab.Geometry.PlaneWave.Γ_apply_zero),
    (``SingularityLab.Geometry.PlaneWave.Γ_apply_zero, ``SingularityLab.Geometry.LorentzMetric.g_Γ),
    (``SingularityLab.Geometry.PlaneWave.ricci_eq, ``SingularityLab.Geometry.LorentzMetric.ricci),
    (``SingularityLab.Geometry.PlaneWave.ricci_eq, ``SingularityLab.Geometry.PlaneWave.fderiv_Γ_apply),
    (``SingularityLab.Geometry.PlaneWave.not_causalGeneric, ``SingularityLab.Geometry.PlaneWave.riem_ev_one),
    (``SingularityLab.Geometry.PlaneWave.not_causalGeneric, ``SingularityLab.Geometry.LorentzMetric.genTensor),
    (``SingularityLab.Geometry.PlaneWave.spacetime, ``SingularityLab.Geometry.LorentzMetric.globalSpacetime)]
  for (r, f) in controls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  -- private-constant control (as in SG-06)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix traversal {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace (private: {priv}); namespace-prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: tier A {tierA.size} constants (all constants of the 5 SG-07 modules except the strictness statements) avoid {forbiddenA.length} forbidden constants {forbiddenA}; tier B {tierB.size} strictness constants avoid {shortcuts.length} comparison shortcuts; {offTotal} off-namespace project constants traversed in total; {controls.length} positive controls OK"

#sg_audit

#sg07_dep_check

-- SG-07 results
#print axioms SingularityLab.Geometry.PlaneWave.isLorentzian_g
#print axioms SingularityLab.Geometry.PlaneWave.g_symm
#print axioms SingularityLab.Geometry.PlaneWave.g_tau_tau
#print axioms SingularityLab.Geometry.PlaneWave.g_self_of_perp
#print axioms SingularityLab.Geometry.PlaneWave.contDiff_H
#print axioms SingularityLab.Geometry.PlaneWave.contDiff_g
#print axioms SingularityLab.Geometry.PlaneWave.contDiff_tau
#print axioms SingularityLab.Geometry.PlaneWave.continuous_tau
#print axioms SingularityLab.Geometry.PlaneWave.gMat_mul_ginvMat
#print axioms SingularityLab.Geometry.PlaneWave.fderiv_H
#print axioms SingularityLab.Geometry.PlaneWave.fderiv_g
#print axioms SingularityLab.Geometry.PlaneWave.g_Γ_eq
#print axioms SingularityLab.Geometry.PlaneWave.Γ_apply_zero
#print axioms SingularityLab.Geometry.PlaneWave.Γ_apply_one
#print axioms SingularityLab.Geometry.PlaneWave.Γ_apply_two
#print axioms SingularityLab.Geometry.PlaneWave.Γ_apply_three
#print axioms SingularityLab.Geometry.PlaneWave.Γ_eq
#print axioms SingularityLab.Geometry.PlaneWave.Γ_ev_one
#print axioms SingularityLab.Geometry.PlaneWave.Γ_axis
#print axioms SingularityLab.Geometry.PlaneWave.hasDerivAt_Gam_line
#print axioms SingularityLab.Geometry.PlaneWave.fderiv_Γ_apply
#print axioms SingularityLab.Geometry.PlaneWave.riem_eq
#print axioms SingularityLab.Geometry.PlaneWave.riem_ev_one
#print axioms SingularityLab.Geometry.PlaneWave.ricci_eq
#print axioms SingularityLab.Geometry.PlaneWave.spacetime_metric
#print axioms SingularityLab.Geometry.PlaneWave.spacetime_met
#print axioms SingularityLab.Geometry.PlaneWave.timeAt_eq
#print axioms SingularityLab.Geometry.PlaneWave.vel_eq
#print axioms SingularityLab.Geometry.PlaneWave.met_g_apply
#print axioms SingularityLab.Geometry.PlaneWave.met_ricci
#print axioms SingularityLab.Geometry.PlaneWave.spacetime_ricci
#print axioms SingularityLab.Geometry.PlaneWave.ricA_eq
#print axioms SingularityLab.Geometry.PlaneWave.gA_eq
#print axioms SingularityLab.Geometry.PlaneWave.isGeodesic_of_spacetime
#print axioms SingularityLab.Geometry.PlaneWave.isSpacetimeGeodesic_of_isGeodesic
#print axioms SingularityLab.Geometry.PlaneWave.isSpacetimeGeodesic_iff
#print axioms SingularityLab.Geometry.PlaneWave.u_affine
#print axioms SingularityLab.Geometry.PlaneWave.ricA_affine
#print axioms SingularityLab.Geometry.PlaneWave.isGeodesic_axisLine
#print axioms SingularityLab.Geometry.PlaneWave.twoSidedHalf_ricA
#print axioms SingularityLab.Geometry.PlaneWave.continuous_ricA
#print axioms SingularityLab.Geometry.PlaneWave.plateauAverage_ricA
#print axioms SingularityLab.Geometry.PlaneWave.timelikePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.isMaximal_gamT
#print axioms SingularityLab.Geometry.PlaneWave.isMaximal_gamN
#print axioms SingularityLab.Geometry.PlaneWave.isMaximal_gamK
#print axioms SingularityLab.Geometry.PlaneWave.gamT_timelike
#print axioms SingularityLab.Geometry.PlaneWave.gamN_null
#print axioms SingularityLab.Geometry.PlaneWave.gamK_null
#print axioms SingularityLab.Geometry.PlaneWave.ricA_gamN
#print axioms SingularityLab.Geometry.PlaneWave.ricA_gamT
#print axioms SingularityLab.Geometry.PlaneWave.ricA_gamK
#print axioms SingularityLab.Geometry.PlaneWave.covD_ev_one
#print axioms SingularityLab.Geometry.PlaneWave.tidalForm_vK
#print axioms SingularityLab.Geometry.PlaneWave.genTensor_vK
#print axioms SingularityLab.Geometry.PlaneWave.not_isGenericAt_vK
#print axioms SingularityLab.Geometry.PlaneWave.gamK_not_generic
#print axioms SingularityLab.Geometry.PlaneWave.not_causalGeneric
#print axioms SingularityLab.Geometry.PlaneWave.controlP_ricci_vN
#print axioms SingularityLab.Geometry.PlaneWave.controlP_ricci_vT
#print axioms SingularityLab.Geometry.PlaneWave.controlP_not_nullRicciConvergence
#print axioms SingularityLab.Geometry.PlaneWave.controlP_not_timelikeRicciConvergence
#print axioms SingularityLab.Geometry.PlaneWave.controlP_not_ricciConvergence
#print axioms SingularityLab.Geometry.PlaneWave.halfQ_negOne_le
#print axioms SingularityLab.Geometry.PlaneWave.not_forwardHalf_negOne
#print axioms SingularityLab.Geometry.PlaneWave.not_plateauAverage_negOne
#print axioms SingularityLab.Geometry.PlaneWave.negOne_not_nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.negOne_not_timelikePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness
#print axioms SingularityLab.Geometry.PlaneWave.exists_spacetime_curvature_pair_strictness

-- SG-07 definitions and the reused definitions they are bound to (deep print)
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.proofs true
#print SingularityLab.Geometry.PlaneWave.cf
#print SingularityLab.Geometry.PlaneWave.H
#print SingularityLab.Geometry.PlaneWave.g0
#print SingularityLab.Geometry.PlaneWave.g
#print SingularityLab.Geometry.PlaneWave.tau
#print SingularityLab.Geometry.PlaneWave.metric
#print SingularityLab.Geometry.PlaneWave.spacetime
#print SingularityLab.Geometry.PlaneWave.Hu
#print SingularityLab.Geometry.PlaneWave.Hx
#print SingularityLab.Geometry.PlaneWave.Hy
#print SingularityLab.Geometry.PlaneWave.dH
#print SingularityLab.Geometry.PlaneWave.dHu
#print SingularityLab.Geometry.PlaneWave.dHx
#print SingularityLab.Geometry.PlaneWave.dHy
#print SingularityLab.Geometry.PlaneWave.Gam
#print SingularityLab.Geometry.PlaneWave.DGam
#print SingularityLab.Geometry.PlaneWave.Rf
#print SingularityLab.Geometry.PlaneWave.gMat
#print SingularityLab.Geometry.PlaneWave.ginvMat
#print SingularityLab.Geometry.PlaneWave.vT
#print SingularityLab.Geometry.PlaneWave.vN
#print SingularityLab.Geometry.PlaneWave.vK
#print SingularityLab.Geometry.PlaneWave.gamT
#print SingularityLab.Geometry.PlaneWave.gamN
#print SingularityLab.Geometry.PlaneWave.gamK
#print SingularityLab.Geometry.LorentzMetric.globalSpacetime
#print SingularityLab.Geometry.LorentzMetric.Γ
#print SingularityLab.Geometry.koszulL
#print SingularityLab.Geometry.LorentzMetric.nabla
#print SingularityLab.Geometry.LorentzMetric.riem
#print SingularityLab.Geometry.LorentzMetric.riemOp
#print SingularityLab.Geometry.LorentzMetric.ricci
#print SingularityLab.Geometry.LorentzMetric.Rm
#print SingularityLab.Geometry.LorentzMetric.covD
#print SingularityLab.Geometry.LorentzMetric.IsGeodesic
#print SingularityLab.Geometry.LorentzMetric.tidalForm
#print SingularityLab.Geometry.LorentzMetric.genTensor
#print SingularityLab.Geometry.LorentzMetric.IsGenericVec
#print SingularityLab.Geometry.IsLorentzian
#print SingularityLab.Geometry.LorentzSpacetime.met
#print SingularityLab.Geometry.vel
#print SingularityLab.Geometry.LorentzSpacetime.ricA
#print SingularityLab.Geometry.LorentzSpacetime.gA
#print SingularityLab.Geometry.LorentzSpacetime.timeAt
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureVec
#print SingularityLab.Geometry.LorentzSpacetime.TCone
#print SingularityLab.Geometry.LorentzSpacetime.CCone
#print SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
#print SingularityLab.Geometry.LorentzSpacetime.IsGenericAt
#print SingularityLab.MatrixODE.controlP
#print SingularityLab.MatrixODE.halfQ
#print SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
#print SingularityLab.MatrixODE.PlateauAverageNonneg

-- the actual metric, space-time instance and wrapper, fully elaborated (`pp.all`)
set_option pp.all true in
#print SingularityLab.Geometry.PlaneWave.H
set_option pp.all true in
#print SingularityLab.Geometry.PlaneWave.g
set_option pp.all true in
#print SingularityLab.Geometry.PlaneWave.tau
set_option pp.all true in
#print SingularityLab.Geometry.PlaneWave.metric
set_option pp.all true in
#print SingularityLab.Geometry.PlaneWave.spacetime
set_option pp.all true in
#print SingularityLab.Geometry.LorentzMetric.globalSpacetime

-- SG-07 headline types (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.exists_spacetime_curvature_pair_strictness
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.twoSidedHalf_ricA
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.u_affine
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.ricA_affine
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.ricci_eq
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.riem_eq
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.Γ_eq
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.isLorentzian_g
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.not_causalGeneric
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlP_not_nullRicciConvergence
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlP_not_timelikeRicciConvergence
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.negOne_not_nullHalfLinePlateauAverage
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.negOne_not_timelikePlateauAverage

#sg_audit_local
