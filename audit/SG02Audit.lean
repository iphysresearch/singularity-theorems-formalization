import SingularityLab

/-!
# SG-02 audit (whole library: SG-01 frozen modules + SG-02 modules)

1. `#sg_audit` enumerates every constant declared in a module under `SingularityLab` (all modules
   imported by the root file), prints kind and full type, computes the axiom closure
   (`Lean.collectAxioms`) and **fails** on any axiom outside `{propext, Classical.choice, Quot.sound}`
   or any declared `axiom`.
2. `#print axioms` of the SG-02 main results and `#print` of the SG-02 definitions.
3. `#sg_audit_local` checks the constants declared in this file.

The SG-01 audit file `audit/SingularityLabAudit.lean` is kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG02Audit.lean`.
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

-- SG-02 main results
#print axioms SingularityLab.Geometry.IsLorentzian.lorentz_index_one
#print axioms SingularityLab.Geometry.IsLorentzian.pos_of_perp_timelike
#print axioms SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null
#print axioms SingularityLab.Geometry.LorentzMetric.Γ_unique
#print axioms SingularityLab.Geometry.LorentzMetric.compat
#print axioms SingularityLab.Geometry.LorentzMetric.riem_eq_nabla
#print axioms SingularityLab.Geometry.LorentzMetric.g_riem_antisymm
#print axioms SingularityLab.Geometry.LorentzMetric.Rm_pair
#print axioms SingularityLab.Geometry.LorentzMetric.hasDerivAt_g_along
#print axioms SingularityLab.Geometry.LorentzMetric.exists_geodesic
#print axioms SingularityLab.Geometry.LorentzMetric.IsGeodesic.eqOn
#print axioms SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic
#print axioms SingularityLab.Geometry.LorentzMetric.exists_parallel
#print axioms SingularityLab.Geometry.LorentzMetric.IsGeodesic.exists_unit_reparam
#print axioms SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.jacobi
#print axioms SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.covD_variation_symm
#print axioms SingularityLab.Geometry.LorentzMetric.exists_jacobi
#print axioms SingularityLab.Geometry.LorentzMetric.exists_timelike_frame
#print axioms SingularityLab.Geometry.LorentzMetric.exists_null_frame
#print axioms SingularityLab.Geometry.LorentzMetric.exists_orthonormal_perp_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.exists_null_frame_at
#print axioms SingularityLab.Geometry.LorentzMetric.tidal_symm
#print axioms SingularityLab.Geometry.LorentzMetric.tidal_trace_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.tidal_trace_null
#print axioms SingularityLab.Geometry.LorentzMetric.riem_null_well_defined
#print axioms SingularityLab.Geometry.LorentzMetric.jacobi_matrix_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.jacobi_matrix_null
#print axioms SingularityLab.Geometry.LorentzMetric.frameChange_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.frameChange_null
#print axioms SingularityLab.Geometry.LorentzMetric.invariants_of_frameChange
#print axioms SingularityLab.MatrixODE.HasMDerivAt.det
#print axioms SingularityLab.MatrixODE.HasMDerivAt.inv
#print axioms SingularityLab.MatrixODE.riccati
#print axioms SingularityLab.MatrixODE.wronskian_const
#print axioms SingularityLab.MatrixODE.B_symm
#print axioms SingularityLab.MatrixODE.trace_sq_eq
#print axioms SingularityLab.MatrixODE.raychaudhuri
#print axioms SingularityLab.MatrixODE.hasDerivAt_amplitude
#print axioms SingularityLab.MatrixODE.hasDerivAt_amplitude_deriv
#print axioms SingularityLab.MatrixODE.matrix_budget_focusing
#print axioms SingularityLab.Scalar.budget_no_positive
#print axioms SingularityLab.Scalar.budget_focusing_local
#print axioms SingularityLab.Geometry.LorentzMetric.raychaudhuri_timelike_four
#print axioms SingularityLab.Geometry.LorentzMetric.raychaudhuri_null_four
#print axioms SingularityLab.Geometry.LorentzMetric.scalar_bridge_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.focusing_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.focusing_null
#print axioms SingularityLab.Geometry.LorentzMetric.degenerate_timelike
#print axioms SingularityLab.Geometry.LorentzMetric.degenerate_null
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_budget
#print axioms SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_secondFF
#print axioms SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.normal_variation_data
#print axioms SingularityLab.Geometry.LorentzMetric.wronskian_focal
#print axioms SingularityLab.Geometry.LorentzMetric.theta_focal
#print axioms SingularityLab.Geometry.LorentzMetric.focal_of_budget
#print axioms SingularityLab.MatrixODE.picone
#print axioms SingularityLab.MatrixODE.index_nonneg_regular
#print axioms SingularityLab.MatrixODE.index_nonneg_point_source
#print axioms SingularityLab.Geometry.LorentzMetric.indexGeom_eq_frame
#print axioms SingularityLab.Geometry.LorentzMetric.jacobi_ibp
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.Γ_pullback
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.covD_pullback
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.isGeodesic_comp
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.riem_pullback
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.ricci_pullback
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.tidal_pullback
#print axioms SingularityLab.Geometry.Minkowski.eta_isLorentzian
#print axioms SingularityLab.Geometry.Minkowski.minkowski_riem
#print axioms SingularityLab.Geometry.Minkowski.geodesic_timeline
#print axioms SingularityLab.Geometry.Minkowski.variation_timelike
#print axioms SingularityLab.Geometry.Minkowski.first_degeneration_timelike
#print axioms SingularityLab.Geometry.Minkowski.theta_timelike
#print axioms SingularityLab.Geometry.Minkowski.amplitude_timelike_rpow
#print axioms SingularityLab.Geometry.Minkowski.no_C1_extension_timelike
#print axioms SingularityLab.Geometry.Minkowski.variation_null
#print axioms SingularityLab.Geometry.Minkowski.first_degeneration_null
#print axioms SingularityLab.Geometry.Minkowski.no_C1_extension_null

#print axioms SingularityLab.Geometry.IsLorentzian.negIndex_le_one
#print axioms SingularityLab.Geometry.IsLorentzian.negIndex_ge_one
#print axioms SingularityLab.Geometry.LorentzMetric.isJacobiField_tangent
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero_null
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_budget_null
#print axioms SingularityLab.Geometry.LorentzMetric.det_zero_iff_of_frameChange
#print axioms SingularityLab.Geometry.LorentzMetric.focal_of_budget_secondFF
#print axioms SingularityLab.MatrixODE.index_focal_nonneg
#print axioms SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom_quotient
#print axioms SingularityLab.Geometry.LorentzMetric.index_integrand_frame_null
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg_null
#print axioms SingularityLab.Geometry.LorentzMetric.indexGeom_quotient
#print axioms SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg_null_quot
#print axioms SingularityLab.Geometry.LorentzMetric.focal_of_index_neg
#print axioms SingularityLab.Geometry.transition_isInvertible
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodesic_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.riem_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_transition
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.chart
#print axioms SingularityLab.Geometry.Minkowski.tidal_timeline_zero
#print axioms SingularityLab.Geometry.Minkowski.amplitude_null_rpow
#print axioms SingularityLab.Geometry.Minkowski.theta_timelike_tendsto

-- definition bodies of the SG-02 geometric objects
#print SingularityLab.Geometry.IsLorentzian
#print SingularityLab.Geometry.LorentzMetric
#print SingularityLab.Geometry.LorentzMetric.Γ
#print SingularityLab.Geometry.koszulL
#print SingularityLab.Geometry.LorentzMetric.nabla
#print SingularityLab.Geometry.LorentzMetric.riem
#print SingularityLab.Geometry.LorentzMetric.ricci
#print SingularityLab.Geometry.LorentzMetric.covD
#print SingularityLab.Geometry.LorentzMetric.IsGeodesic
#print SingularityLab.Geometry.LorentzMetric.IsMaximalGeodesic
#print SingularityLab.Geometry.LorentzMetric.IsJacobiField
#print SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
#print SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
#print SingularityLab.Geometry.LorentzMetric.IsNullFrame
#print SingularityLab.Geometry.LorentzMetric.tidal
#print SingularityLab.Geometry.LorentzMetric.jacobiMat
#print SingularityLab.Geometry.LorentzMetric.jacobiMat'
#print SingularityLab.MatrixODE.HasMDerivAt
#print SingularityLab.MatrixODE.expTensor
#print SingularityLab.MatrixODE.theta
#print SingularityLab.MatrixODE.shear
#print SingularityLab.MatrixODE.frobSq
#print SingularityLab.MatrixODE.wronskian
#print SingularityLab.MatrixODE.detRatio
#print SingularityLab.MatrixODE.amplitude
#print SingularityLab.Geometry.LorentzMetric.IsConjugate
#print SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
#print SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten
#print SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.secondFF
#print SingularityLab.Geometry.LorentzMetric.IsFocalTensor
#print SingularityLab.Geometry.LorentzMetric.IsFocal
#print SingularityLab.MatrixODE.indexForm
#print SingularityLab.Geometry.LorentzMetric.indexGeom
#print SingularityLab.Geometry.LorentzMetric.ChartMap
#print SingularityLab.Geometry.LorentzMetric.ChartMap.pullback
#print SingularityLab.Geometry.Minkowski.eta
#print SingularityLab.Geometry.Minkowski.jacT
#print SingularityLab.Geometry.Minkowski.jacN

#print SingularityLab.Geometry.LorentzSpacetime
#print SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
#print SingularityLab.Geometry.minkowskiSpacetime
#print SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom

-- SG-02 closeout (checkpoints 6–12): main results
#print axioms SingularityLab.Analysis.exists_smooth_solution
#print axioms SingularityLab.Geometry.LorentzMetric.contDiffOn_flowGeod
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_parallelAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_jacobiAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.eqOn
#print axioms SingularityLab.Geometry.LorentzSpacetime.raychaudhuri_timelike_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.raychaudhuri_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.focusing_timelike_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.focusing_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_amplitude_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_det_zero_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_det_zero_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_indexA_neg
#print axioms SingularityLab.Geometry.LorentzSpacetime.length_variation
#print axioms SingularityLab.Geometry.LorentzSpacetime.length_variation_fixed
#print axioms SingularityLab.Geometry.LorentzMetric.IsVariation.hasDerivAt_energy_deriv
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_longer_pw
#print axioms SingularityLab.Geometry.LorentzSpacetime.not_maximal_of_conjugate
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_timelike_pw_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelike_of_conjugate_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_geodesicVariation_of_jacobi
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodFamily_jacobi
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.isNullFocal_iff_det
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.nullFocal_of_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.nullFocal_of_index_neg
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.surface_energy_variation
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.surface_osculation
#print axioms SingularityLab.Geometry.LorentzSpacetime.energy_variation
#print axioms SingularityLab.Geometry.LorentzSpacetime.isNullFocal_rescale
#print axioms SingularityLab.Geometry.LorentzSpacetime.normalJac_rescale
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_future_partner
#print axioms SingularityLab.Geometry.LorentzMetric.NullNormalPatch.exists_partner
#print axioms SingularityLab.Geometry.IsLorentzian.null_normal_dichotomy
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureVec_normalGeod_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.normalJac_spec
#print axioms SingularityLab.Geometry.LorentzSpacetime.ScreenData.init_data
#print axioms SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_secondFF
#print axioms SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF_symm
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodAt_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureVec_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.expVar_future
#print axioms SingularityLab.Geometry.LorentzMetric.contDiffOn_jacobiSys
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_timelikeFrameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_nullFrameAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_gA
#print axioms SingularityLab.Geometry.LorentzSpacetime.rep_covDA
#print axioms SingularityLab.Geometry.LorentzSpacetime.expS_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.expVar_local
#print axioms SingularityLab.Geometry.LorentzSpacetime.isGeodesicVariation_of_box
#print axioms SingularityLab.Geometry.LorentzSpacetime.geodFamily_good
#print axioms SingularityLab.Analysis.volterra_unique
#print axioms SingularityLab.Analysis.contDiffAt_nem_top
#print axioms SingularityLab.Analysis.hasDerivAt_integral_param
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.comp_mul
#print axioms SingularityLab.Geometry.IsLorentzian.future_of_null_pair
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_screenData
#print axioms SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.smoothAlong
#print axioms SingularityLab.Geometry.LorentzSpacetime.energy_neg_null

-- SG-02 closeout definitions
#print SingularityLab.Geometry.trD
#print SingularityLab.Geometry.rep
#print SingularityLab.Geometry.vel
#print SingularityLab.Geometry.CurveDiffAt
#print SingularityLab.Geometry.LorentzSpacetime.covDA
#print SingularityLab.Geometry.LorentzSpacetime.gA
#print SingularityLab.Geometry.LorentzSpacetime.riemA
#print SingularityLab.Geometry.LorentzSpacetime.ParallelAt
#print SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
#print SingularityLab.Geometry.LorentzSpacetime.JacobiAt
#print SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
#print SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
#print SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong
#print SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA
#print SingularityLab.Geometry.LorentzSpacetime.indexA
#print SingularityLab.Geometry.SmoothAlong
#print SingularityLab.Geometry.LorentzMetric.flowDom
#print SingularityLab.Geometry.LorentzMetric.flowGeod
#print SingularityLab.Geometry.LorentzMetric.expC
#print SingularityLab.Geometry.LorentzSpacetime.geodAt
#print SingularityLab.Geometry.LorentzSpacetime.geodDom
#print SingularityLab.Geometry.LorentzSpacetime.expS
#print SingularityLab.Geometry.LorentzSpacetime.expVar
#print SingularityLab.Geometry.LorentzSpacetime.energyV
#print SingularityLab.Geometry.LorentzSpacetime.properTime
#print SingularityLab.Geometry.LorentzSpacetime.timeAt
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureVec
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureTimelikeOn
#print SingularityLab.Geometry.LorentzSpacetime.GoodPt
#print SingularityLab.Geometry.LorentzSpacetime.varField
#print SingularityLab.Geometry.LorentzMetric.NullNormalPatch
#print SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten
#print SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF
#print SingularityLab.Geometry.LorentzMetric.NullNormalPatch.accel
#print SingularityLab.Geometry.LorentzSpacetime.normalGeod
#print SingularityLab.Geometry.LorentzSpacetime.normalDom
#print SingularityLab.Geometry.LorentzSpacetime.normalFam
#print SingularityLab.Geometry.LorentzSpacetime.normalJac
#print SingularityLab.Geometry.LorentzSpacetime.IsNullFocal
#print SingularityLab.Geometry.LorentzSpacetime.ScreenData
#print SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureNullPatch
#print SingularityLab.Analysis.nem

#print axioms SingularityLab.Geometry.LorentzSpacetime.surfJac_spec
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFocalAlong_iff_variation
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFocalAlong_of_isFocal
#print SingularityLab.Geometry.LorentzSpacetime.surfFam
#print SingularityLab.Geometry.LorentzSpacetime.IsFocalAlong

#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_indexA_neg_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_amplitude_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.index_frame_timelike_local
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_hyperData
#print axioms SingularityLab.Geometry.LorentzSpacetime.HyperData.init_data
#print axioms SingularityLab.Geometry.LorentzSpacetime.HyperData.isFocalAlong_iff_det
#print axioms SingularityLab.Geometry.LorentzSpacetime.HyperData.focalAlong_of_budget
#print axioms SingularityLab.Geometry.LorentzSpacetime.HyperData.focalAlong_of_index_neg
#print axioms SingularityLab.Geometry.LorentzSpacetime.HyperData.surface_energy_variation
#print axioms SingularityLab.Geometry.LorentzSpacetime.expand_orthonormal_hyper
#print axioms SingularityLab.Geometry.LorentzSpacetime.tidalA_trace_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetime.tidalA_trace_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelike_matrix_data_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.null_matrix_data_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.isJacobiAlong_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_spacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.jacobiMatA
#print SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'
#print SingularityLab.Geometry.LorentzSpacetime.tidalA
#print SingularityLab.Geometry.LorentzSpacetime.ricA
#print SingularityLab.Geometry.LorentzSpacetime.compsA
#print SingularityLab.Geometry.LorentzSpacetime.ChartPiece
#print SingularityLab.Geometry.LorentzMetric.IsVariation
#print SingularityLab.Geometry.LorentzMetric.IsVariation.acc
#print SingularityLab.Geometry.LorentzMetric.expVarC
#print SingularityLab.Geometry.LorentzSpacetime.dataP
#print SingularityLab.Geometry.LorentzSpacetime.dataV
#print SingularityLab.Geometry.LorentzSpacetime.surfGeod
#print SingularityLab.Geometry.LorentzSpacetime.surfDom
#print SingularityLab.Geometry.LorentzSpacetime.HyperData
#print SingularityLab.Geometry.LorentzSpacetime.indexBilinA

#sg_audit_local
