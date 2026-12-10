import SingularityLab

/-!
# SG-03 audit (whole library: SG-01/SG-02 modules + SG-03 modules)

1. `#sg_audit` enumerates every constant declared in a module under `SingularityLab` (all modules
   imported by the root file), prints kind and full type, computes the axiom closure
   (`Lean.collectAxioms`) and **fails** on any axiom outside `{propext, Classical.choice, Quot.sound}`
   or any declared `axiom`.
2. `#print axioms` of the SG-03 main results and `#print` of the SG-03 definitions.
3. `#sg_audit_local` checks the constants declared in this file.

The SG-01/SG-02 audit files `audit/SingularityLabAudit.lean`, `audit/SG02Audit.lean` are kept
unchanged.  Run: `lake env lean -DautoImplicit=false audit/SG03Audit.lean`.
-/

open Lean Elab Command Meta

elab "#sg_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut printed := 0
  let mut bad : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SingularityLab).isPrefixOf mod do continue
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
        logInfo m!"[{mod}] {kind} {n} :\n  {ty}\n  axioms: {axs.toList}"
        printed := printed + 1
  if bad.isEmpty then
    logInfo m!"SG-AUDIT PASS: {count} constants checked ({printed} public listed); every axiom closure ⊆ {allowed}"
  else
    throwError m!"SG-AUDIT FAIL: {bad.toList}"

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

-- SG-03 main results
#print axioms SingularityLab.Geometry.LorentzMetric.gauss
#print axioms SingularityLab.Geometry.LorentzMetric.exists_UNData
#print axioms SingularityLab.Geometry.LorentzSpacetime.chron_open_len
#print axioms SingularityLab.Geometry.LorentzSpacetime.chron_open
#print axioms SingularityLab.Geometry.LorentzSpacetime.Caus.trans_chron
#print axioms SingularityLab.Geometry.LorentzSpacetime.Chron.trans_caus
#print axioms SingularityLab.Geometry.LorentzSpacetime.local_timelike_piece
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelike_perturbation
#print axioms SingularityLab.Geometry.LorentzSpacetime.local_causal_piece
#print axioms SingularityLab.Geometry.LorentzSpacetime.local_corner
#print axioms SingularityLab.Geometry.LorentzSpacetime.local_corner_strict
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_lcChart
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_longer_pw_c1
#print axioms SingularityLab.Geometry.LorentzSpacetime.not_maximal_of_conjugate_c1
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_timelike_pw_null_c1
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelike_of_conjugate_null_c1
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_longer_curve_of_conjugate
#print axioms SingularityLab.Geometry.LorentzSpacetime.chron_of_conjugate_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.isAchronal_frontier_IFut
#print axioms SingularityLab.Geometry.LorentzSpacetime.EFut_subset_frontier
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.tCone_const
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.cCone_const
#print axioms SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt.not_chron_self
#print axioms SingularityLab.Geometry.LorentzSpacetime.corner_improve
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_maximal_geodesic
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_null_conj
#print axioms SingularityLab.Geometry.LorentzSpacetime.PastRay.tendsto_of_frequently
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.eventually_not_mem
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_uniform_charts
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_pastInextTimelike
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_following
#print axioms SingularityLab.Geometry.LorentzSpacetime.Caus.trans_TL
#print axioms SingularityLab.Geometry.LorentzSpacetime.TL.trans_caus
#print axioms SingularityLab.Geometry.LorentzSpacetime.quasiLimit
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_generator
#print axioms SingularityLab.Geometry.LorentzSpacetime.DPlus_subset_DPlusT
#print axioms SingularityLab.Geometry.LorentzSpacetime.mem_DPlus_of_chron
#print axioms SingularityLab.Geometry.LorentzSpacetime.subset_interior_DPlus
#print axioms SingularityLab.Geometry.LorentzSpacetime.mem_DPlusT_of_chron
#print axioms SingularityLab.Geometry.LorentzSpacetime.HPlus_eq_empty_of_isCompact
#print axioms SingularityLab.Geometry.LorentzSpacetime.not_isCompact_closure_DPlusT
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_escaping_seq
#print axioms SingularityLab.Geometry.LorentzSpacetime.causallyDisconnected_of_trapped
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_futureInext_interior_DPlus
#print axioms SingularityLab.Geometry.LorentzSpacetime.hp_2_12
#print axioms SingularityLab.Geometry.LorentzSpacetime.hp_2_12_past
#print axioms SingularityLab.Geometry.LorentzSpacetime.chron_open_len_in
#print axioms SingularityLab.Geometry.LorentzSpacetime.not_TL_of_nearMax
#print axioms SingularityLab.Geometry.LorentzSpacetime.corner_TL
#print axioms SingularityLab.Geometry.LorentzSpacetime.quasiLimit_chain
#print axioms SingularityLab.Geometry.LorentzSpacetime.Chain.bound
#print axioms SingularityLab.Geometry.LorentzSpacetime.Chain.toGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetime.no_causal_disconnection
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_HP
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.no_future_end
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.no_past_end
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_maximal_geodesic_diamond
#print axioms SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate.allCausal
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_inext

-- SG-03 definitions
#print SingularityLab.Geometry.LorentzSpacetime.TCone
#print SingularityLab.Geometry.LorentzSpacetime.CCone
#print SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
#print SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
#print SingularityLab.Geometry.LorentzSpacetime.Chron
#print SingularityLab.Geometry.LorentzSpacetime.Caus
#print SingularityLab.Geometry.LorentzSpacetime.properTime
#print SingularityLab.Geometry.LorentzSpacetime.IFut
#print SingularityLab.Geometry.LorentzSpacetime.JFut
#print SingularityLab.Geometry.LorentzSpacetime.EFut
#print SingularityLab.Geometry.LorentzSpacetime.EPast
#print SingularityLab.Geometry.LorentzSpacetime.IsAchronal
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological
#print SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
#print SingularityLab.Geometry.LorentzSpacetime.PastRay
#print SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
#print SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
#print SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureInextTimelike
#print SingularityLab.Geometry.LorentzSpacetime.TL
#print SingularityLab.Geometry.LorentzSpacetime.DPlusT
#print SingularityLab.Geometry.LorentzSpacetime.DPlus
#print SingularityLab.Geometry.LorentzSpacetime.HPlus
#print SingularityLab.Geometry.LorentzSpacetime.DMinusT
#print SingularityLab.Geometry.LorentzSpacetime.CLIn
#print SingularityLab.Geometry.LorentzSpacetime.GSeg
#print SingularityLab.Geometry.LorentzSpacetime.Chain
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureTrapped
#print SingularityLab.Geometry.LorentzSpacetime.IsPastTrapped
#print SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate
#print SingularityLab.Geometry.LorentzSpacetime.NoFutureEndIn
#print SingularityLab.Geometry.LorentzSpacetime.NoPastEndIn
#print SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
#print SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.rev

#sg_audit_local
