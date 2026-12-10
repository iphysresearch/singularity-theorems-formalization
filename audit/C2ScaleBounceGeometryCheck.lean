import SingularityLab

set_option autoImplicit false

open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.Minkowski (E4 ev)

#check exists_c2AtlasScaleCover
#check C2AtlasScaleCover.mass_pos
#check C2AtlasScaleCover.mass_transport
#check C2AtlasScaleCover.normalize_transport
#check C2AtlasScaleCover.continuousAt_normalize
#check C2AtlasScaleCover.continuous_lift
#check C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalData
#check C2EmbeddedFutureTrappedSurface.fixedScaleNormalData_nonempty
#check C2EmbeddedFutureTrappedSurface.fixedScaleNormalMap_mass_one
#check C2EmbeddedFutureTrappedSurface.fixedScale_normal_extension
#check C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_maximal_future_null
#check SG32Spec.surfaceExpansionRead_eq_nullExpansion
#check SG32Spec.continuousAt_surfaceExpansionRead
#check SG32Spec.exists_local_surfaceExpansion_margin
#check LorentzMetricC2.surfaceExpansionRead_comp
#check LorentzSpacetimeC2.surfaceExpansionRead_chart
#check BounceWindow.ricci_eq
#check BounceWindow.ricci_along_unit_geodesic_eq_rTL
#check BounceWindow.spacetime_geodesic_iff
#check BounceWindow.spacetime_nullHalfLinePlateauAverage
#check BounceWindow.spacetime_not_oldFixed
#check BounceWindow.spacetime_isChronological
#synth ConnectedSpace BounceWindow.Window
#synth Nonempty BounceWindow.Window

-- Actual Ricci on the same actual spacetime, rather than the former independent rTL scalar.
example : (BounceWindow.spacetime.met BounceWindow.origin).ricci
    (chartAt E4 BounceWindow.origin BounceWindow.origin) (ev 0) (ev 0) = -3 := by
  change BounceWindow.metric.ricci (0 : E4) (ev 0) (ev 0) = -3
  exact BounceWindow.ricci_unit_at_bounce BounceWindow.zero_mem_windowDomain _ rfl
    (BounceWindow.g_time_time _)

-- NCC/null averages and chronology are components. No complete-line nonemptiness or full
-- H/New/general-witness certificate is asserted by this audit.
#print axioms exists_c2AtlasScaleCover
#print axioms C2AtlasScaleCover.continuous_lift
#print axioms C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalData
#print axioms C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_maximal_future_null
#print axioms SG32Spec.continuousAt_surfaceExpansionRead
#print axioms LorentzSpacetimeC2.surfaceExpansionRead_chart
#print axioms LorentzMetricC2.surfaceExpansionRead_comp
#print axioms BounceWindow.ricci_eq
#print axioms BounceWindow.spacetime_nullHalfLinePlateauAverage
#print axioms BounceWindow.spacetime_not_oldFixed
#print axioms BounceWindow.isPathConnected_windowDomain
#print axioms BounceWindow.spacetime_isChronological
