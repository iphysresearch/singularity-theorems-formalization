import SingularityLab

/-!
# SG-05 audit (whole library: SG-01 … SG-05 modules)

1. `#sg_audit` (as in SG-04): every constant of every `SingularityLab` module in the **actual
   import closure** of this file is enumerated (no hand-written module list), its kind and type
   are printed, its axiom closure is computed (`Lean.collectAxioms`) and the audit **fails** on any
   axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`; every elision
   `⋯` of the default print is classified (proof argument vs deep-term truncation, deep print
   logged), and a `pp.proofs` print must contain no `⋯`.
2. `#sg05_dep_check`: the transitive constant-dependency closure (types **and** proof terms,
   traversed through all `SingularityLab` constants) of every SG-05 root must not contain
   `RicciConvergence`, `TimelikeRicciConvergence`, `ricciConvergence_iff_timelike` or the pointwise
   timelike tidal lemma `tidalA_eq_zero_timelike`; positive control: the SG-04 root
   `hawking_penrose_classical` does contain `RicciConvergence` (so the checker can see it).
3. `#print axioms` of the SG-05 results; deep and `pp.all` prints of the SG-05 definitions
   (`plateau`, `bumpAt`, `plateauQ`, `PlateauAverageNonneg`, `NullRicciConvergence`,
   `TimelikePlateauAverage`, `ricA`, `vel`), the unchanged SG-04 hypothesis and trigger predicates,
   and the final SG-05 roots.
4. `#sg_audit_local` checks the constants declared in this file (audit source self-coverage).

Earlier audit files (SG-01 … SG-04) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG05Audit.lean`.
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

/-- Transitive constant-dependency closure of `root` (type and value), traversing through every
constant whose name is in the `SingularityLab` namespace (constants outside it cannot refer back
to `SingularityLab`).  Returns the closure and the number of `SingularityLab` constants visited. -/
def sgDeps (env : Environment) (root : Name) : NameSet × Nat := Id.run do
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

elab "#sg05_dep_check" : command => do
  let env ← getEnv
  let forbidden : List Name := [``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike,
    ``SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_timelike]
  let roots : List Name := [``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_dual,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_witness,
    ``SingularityLab.Geometry.LorentzSpacetime.average_core,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_timelike_avg,
    ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg]
  for r in roots do
    let (ds, own) := sgDeps env r
    let hits := forbidden.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on {hits}"
    logInfo m!"[dep] {r}: {own} SingularityLab constants in the closure; none of the forbidden"
  -- the matrix theorem must not depend on its pointwise corollary
  let (dm, _) := sgDeps env ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
  if dm.contains ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg then
    throwError "SG-DEP FAIL: tidal_eq_zero_of_index_avg uses tidal_eq_zero_of_index_nonneg"
  -- positive control: the checker sees `RicciConvergence` in the SG-04 root
  let (dc, _) := sgDeps env ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical
  unless dc.contains ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence do
    throwError "SG-DEP FAIL: positive control (hawking_penrose_classical ∌ RicciConvergence)"
  logInfo m!"SG-DEP PASS: {roots.length} SG-05 roots/interfaces have no dependency on {forbidden}; tidal_eq_zero_of_index_avg does not use its pointwise corollary; positive control hawking_penrose_classical ∋ RicciConvergence"

#sg_audit

#sg05_dep_check

-- SG-05 results
#print axioms SingularityLab.MatrixODE.plateauAverageNonneg_of_nonneg
#print axioms SingularityLab.MatrixODE.plateau_neg
#print axioms SingularityLab.MatrixODE.plateauQ_comp_affine
#print axioms SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine
#print axioms SingularityLab.MatrixODE.plateauAverageNonneg_comp_affine_iff
#print axioms SingularityLab.MatrixODE.sum_indexForm_wide_le
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg
#print axioms SingularityLab.MatrixODE.contDiff_controlQ
#print axioms SingularityLab.MatrixODE.hasCompactSupport_controlQ
#print axioms SingularityLab.MatrixODE.controlQ_five
#print axioms SingularityLab.MatrixODE.bumpAt_eq_one_on_support
#print axioms SingularityLab.MatrixODE.integral_controlQ_pos
#print axioms SingularityLab.MatrixODE.plateauQ_controlQ
#print axioms SingularityLab.MatrixODE.plateauAverageNonneg_controlQ
#print axioms SingularityLab.MatrixODE.scalar_strictness
#print axioms SingularityLab.MatrixODE.matrix_strictness
#print axioms SingularityLab.MatrixODE.controlK_exists_neg_index
#print axioms SingularityLab.Geometry.LorentzMetric.ricci_smul_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricA_eq_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.plateauAverage_ricA_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricA_comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetime.plateauAverage_ricA_comp_affine_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelike_comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_unit
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.rev
#print axioms SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.rev
#print axioms SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.nullRicciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.timelikePlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average
#print axioms SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence.null_and_average
#print axioms SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_timelike_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_complete
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.average_core
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_average
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical
#print axioms SingularityLab.Geometry.minkowski_nullRicciConvergence
#print axioms SingularityLab.Geometry.minkowski_timelikePlateauAverage

-- definitions (deep print)
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.proofs true
#print SingularityLab.MatrixODE.plateau
#print SingularityLab.MatrixODE.bumpAt
#print SingularityLab.MatrixODE.plateauQ
#print SingularityLab.MatrixODE.PlateauAverageNonneg
#print SingularityLab.MatrixODE.controlQ
#print SingularityLab.MatrixODE.controlK
#print SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.ricA
#print SingularityLab.Geometry.vel
#print SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
#print SingularityLab.Geometry.LorentzSpacetime.IsGenericAt
#print SingularityLab.Geometry.LorentzMetric.IsGenericVec
#print SingularityLab.Geometry.LorentzMetric.genTensor
#print SingularityLab.Geometry.LorentzMetric.tidalForm
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch
#print SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface
#print SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological
#print SingularityLab.Geometry.LorentzSpacetime.CCone
#print SingularityLab.Geometry.LorentzSpacetime.TCone

-- final SG-05 roots and main lemmas, fully elaborated (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_dual
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_avg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_avg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_avg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.null_and_average
set_option pp.all true in
#check @SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
set_option pp.all true in
#check @SingularityLab.MatrixODE.scalar_strictness
set_option pp.all true in
#check @SingularityLab.MatrixODE.matrix_strictness

-- the averaged conditions and the trigger/completeness predicates unfolded once with `pp.all`
set_option pp.all true in
#print SingularityLab.MatrixODE.PlateauAverageNonneg
set_option pp.all true in
#print SingularityLab.MatrixODE.plateauQ
set_option pp.all true in
#print SingularityLab.MatrixODE.bumpAt
set_option pp.all true in
#print SingularityLab.MatrixODE.plateau
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.ricA
set_option pp.all true in
#print SingularityLab.Geometry.vel
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological

#sg_audit_local
