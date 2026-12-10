import SingularityLab.Geometry.C2LegacyPenroseRegression
import SingularityLab.Geometry.C2OrientedTrappedControl
import SingularityLab.Geometry.C2HP1970Statement
import SingularityLab.Geometry.C2SelectedNullRayClassification

set_option autoImplicit false

open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

#check c2_legacy_universal_future_false
#check c2_legacy_weak_penrose_data_false
#check C2Q4CauchyProjectionData.false
#check C2SelectedFutureTrappedPoint.finite_end_or_focal
#check C2SelectedFutureTrappedPoint.incomplete_or_focal
#check c2_exists_incomplete_end
#check C2HP1970CausalCoreStatement
#check C2HP1970RicciStatement
#check C2EmbeddedFutureTrappedSurface.toLocalData
#check C2EmbeddedCompactSpacelikeHypersurface.toLocal
#check C2SelectedFutureNullPair.covers_future_null_normals
#check C2SelectedFutureTrappedPoint.all_future_normal_expansion_neg
#print axioms C2SelectedFutureNullPair.covers_future_null_normals
#print axioms SG32Spec.nullExpansion_eq_mul_of_value_eq_smul
#print axioms C2SelectedFutureTrappedPoint.all_future_normal_expansion_neg

example : Nonempty (C2SelectedFutureTrappedPoint SG32Spec.Smink) :=
  C2OrientedControl.selected_future_trapped_point_nonempty

-- Both selected directions are future.  Their opposites cannot be supplied by that field.
example (P : C2SelectedFutureNullPair SG32Spec.Smink) :
    ¬ SG32Spec.Smink.IsFutureVecC2 (P.σ P.u₀) (-P.ellPlus P.u₀) := by
  fail_if_success
    have _ : SG32Spec.Smink.IsFutureVecC2 (P.σ P.u₀) (-P.ellPlus P.u₀) := P.plus_future
  intro hneg
  exact c2_not_future_and_neg_future P.plus_future hneg

#check C2OrientedControl.bowl_focal_certificate
#check C2OrientedControl.bowl_normal_domain
#check C2OrientedControl.legacyBowlSingleton
#print axioms c2_legacy_universal_future_false
#print axioms c2_legacy_weak_penrose_data_false
#print axioms C2Q4CauchyProjectionData.false
#print axioms c2_exists_incomplete_end
#print axioms C2SelectedFutureTrappedPoint.finite_end_or_focal
#print axioms C2OrientedControl.selected_future_trapped_point_nonempty
#print axioms C2OrientedControl.bowl_focal_certificate
