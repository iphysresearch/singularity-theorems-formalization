import SingularityLab

/-!
# SG-04 audit (whole library: SG-01 … SG-04 modules)

1. `#sg_audit` enumerates every constant of every module under `SingularityLab` in the **actual
   import closure** of this file (no hand-written module list), prints its kind and type, computes
   the axiom closure (`Lean.collectAxioms`) and **fails** on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   Elisions `⋯` of the default print are classified per constant: the type is re-printed with
   `pp.deepTerms true` (and a large `pp.maxSteps`); if that print differs from the default one,
   the default print had a **deep-term (proposition/data) truncation** and the deep print is logged
   in full (`[deep]`); the `⋯` remaining in the deep print are **proof arguments** (`pp.proofs`).
   A third print with `pp.proofs true` must contain no `⋯` at all, otherwise the audit fails.
2. `#print axioms` of the SG-04 results; deep `#print` of the SG-04 definitions and trigger
   predicates; `pp.all` types of the final public roots and `pp.all` `#print` of the trigger
   predicate, the completeness notion and every hypothesis definition they use.
3. `#sg_audit_local` checks the constants declared in this file (audit source self-coverage).

The SG-01/02/03 audit files are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG04Audit.lean`.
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

#sg_audit

-- SG-04 results
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.past
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_incomplete_end
#print axioms SingularityLab.Geometry.LorentzMetric.isGenericVec_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_complete
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_classical
#print axioms SingularityLab.Geometry.LorentzSpacetime.no_descending_chain
#print axioms SingularityLab.Geometry.LorentzSpacetime.EFut_inner
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_inner
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_inner
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_null_geodesic_of_not_chron
#print axioms SingularityLab.Geometry.LorentzSpacetime.continuousAt_geodFamily
#print axioms SingularityLab.Geometry.LorentzSpacetime.energy_neg_of_chartVar
#print axioms SingularityLab.Geometry.LorentzSpacetime.chartVarAt_surfVar
#print axioms SingularityLab.Geometry.LorentzSpacetime.surfVar_start
#print axioms SingularityLab.Geometry.LorentzSpacetime.chron_from_curve
#print axioms SingularityLab.MatrixODE.focal_index_matrix
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_screen_degenerate
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_of_exits
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodDom_eq_univ
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point
#print axioms SingularityLab.Geometry.LorentzMetric.UNData.hasFDerivAt_Φ_diag
#print axioms SingularityLab.Geometry.LorentzMetric.UNData.spacelike_local
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_nonnormal
#print axioms SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.exists_nhds_param
#print axioms SingularityLab.Geometry.LorentzSpacetime.isLocallyAchronal_of_patches
#print axioms SingularityLab.Geometry.exists_not_perp_hypersurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.EFut_subset_hypersurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_hypersurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_hypersurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_surfaceJacobiData
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal
#print axioms SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.isCompact_unitNullBundle
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.Rm_trD
#print axioms SingularityLab.Geometry.LorentzSpacetime.genTensor_trD
#print axioms SingularityLab.Geometry.LorentzSpacetime.isGenericVec_trD
#print axioms SingularityLab.Geometry.LorentzSpacetime.isGenericAt_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_chart
#print axioms SingularityLab.Geometry.LorentzMetric.isGenericVec_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.classical_core
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_maximal_causal
#print axioms SingularityLab.Geometry.minkowski_ricciConvergence
#print axioms SingularityLab.Geometry.minkowski_not_isGenericAt
#print axioms SingularityLab.Geometry.minkowski_not_causalGeneric
#print axioms SingularityLab.MatrixODE.generic_not_trace_pos

-- SG-04 definitions and trigger predicates (deep print)
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.proofs true
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
#print SingularityLab.Geometry.LorentzMetric.tidalForm
#print SingularityLab.Geometry.LorentzMetric.genTensor
#print SingularityLab.Geometry.LorentzMetric.IsGenericVec
#print SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.IsGenericAt
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
#print SingularityLab.Geometry.LorentzSpacetime.IsLocallyAchronal
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch
#print SingularityLab.Geometry.LorentzSpacetime.IsSpacelikeSubmanifold
#print SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch
#print SingularityLab.Geometry.LorentzSpacetime.secondFFv
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual
#print SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.unitNullBundle
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureTrapped
#print SingularityLab.Geometry.LorentzSpacetime.IsPastTrapped
#print SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological
#print SingularityLab.Geometry.LorentzSpacetime.CCone
#print SingularityLab.Geometry.LorentzSpacetime.TCone

-- final public roots, fully elaborated (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_timelike
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_dual
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface

-- the trigger predicate and the completeness notion, unfolded once with `pp.all`
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
-- every remaining trigger predicate and hypothesis definition, unfolded with `pp.all`
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.secondFFv
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsGenericAt
set_option pp.all true in
#print SingularityLab.Geometry.LorentzMetric.IsGenericVec
set_option pp.all true in
#print SingularityLab.Geometry.LorentzMetric.genTensor
set_option pp.all true in
#print SingularityLab.Geometry.LorentzMetric.tidalForm
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological

-- the structure printer elides Prop-instance arguments even under `pp.proofs`; the constructor
-- types (all fields) are therefore also printed with `pp.all` + `pp.proofs` (no `⋯` expected)
set_option pp.all true in
set_option pp.proofs true in
#check @SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.mk
set_option pp.all true in
set_option pp.proofs true in
#check @SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.mk

#sg_audit_local
