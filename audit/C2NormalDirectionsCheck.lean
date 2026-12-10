import SingularityLab.Geometry.C2CompactNormalDirections
import SingularityLab.Geometry.C2OrientedTrappedControl

set_option autoImplicit false

open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

#check C2EmbeddedCarrierChart.exists_closedBall_restriction
#check C2EmbeddedCarrierChart.exists_contDiff_transition
#check c2_no_singleton_embedded_surface_chart
#check C2SelectedFutureNullPair.unit_pair_eq_of_same_carrier
#check c2UnitChartTransport_cocycle
#check c2UnitChartTransport_inverse
#check continuousAt_c2UnitChartTransport
#check c2ChartNormalFiber_transport_of_same_carrier
#check c2DirectionSphereCore
#check c2DirectionSphereLocalTriv_change
#check c2NormalDirectionSet_iff_in_patch
#check C2EmbeddedFutureTrappedSurface.isCompact_normalDirections
#check C2EmbeddedFutureTrappedSurface.normalDirections_nonempty
#check C2EmbeddedFutureTrappedSurface.normalDirections_image_isCompact
#check C2SelectedFutureNullPair.normalDirection_mk_mem_iff_pair

-- The actual local control has two different future unit normals. Compactness here is the
-- proved point fiber; the bowl is not asserted to be a compact trapped surface.
example :
    (C2OrientedControl.bowlTrappedPoint.toC2SelectedFutureNullPair.unitFutureNormalFiber).Nonempty ∧
      C2OrientedControl.bowlTrappedPoint.toC2SelectedFutureNullPair.unitPlus ≠
        C2OrientedControl.bowlTrappedPoint.toC2SelectedFutureNullPair.unitMinus :=
  ⟨C2SelectedFutureNullPair.unitFutureNormalFiber_nonempty _,
    C2SelectedFutureNullPair.unitPlus_ne_unitMinus _⟩

#print axioms C2EmbeddedCarrierChart.exists_closedBall_restriction
#print axioms C2EmbeddedCarrierChart.exists_contDiff_transition
#print axioms c2ChartNormalFiber_transport_of_same_carrier
#print axioms c2DirectionSphereCore
#print axioms C2EmbeddedFutureTrappedSurface.isCompact_normalDirections
#print axioms C2EmbeddedFutureTrappedSurface.normalDirections_nonempty
#print axioms C2SelectedFutureNullPair.normalDirection_mk_mem_iff_pair
