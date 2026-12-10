import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Actual strong-failure initial null geodesic; actual local-achronal inner extraction.
-- Strong causality is explicit in the surface consumer and is not yet derived from HP.
-- Not a proof of the faithful HP causal core or final isolated/fresh V.
#check IsMaximalSpacetimeGeodesic.extend
#check c2_ccPiece_geodesic
#check c2_caus_geodesic
#check C2ConeAt.smul
#check c2_strongFailure_bad_neighborhood
#check c2_strongFailure_sphere_return
#check c2_caus_caus_exists_midpoint
#check c2_maximal_null_through_nonchron_midpoint
#check c2_jbar_initial
#check C2IsLocallyAchronal
#check c2_no_descending_chain
#check c2IFut_subset_c2IFut_inner
#check c2_inner_nonempty_of_locallyAchronal
#check c2EFut_inner
#check c2_isFutureTrapped_inner
#check c2_spacelike_two_point_log
#check c2_localAchronal_embedded_surface
#check C2EmbeddedFutureTrappedSurface.isLocallyAchronal_of_stronglyCausal
#check C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_complete
#check c2_geodesic_normalized_null_arc
#check c2_geodesic_exists_ne_before

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}
example (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete)
    (hsc : S.C2StronglyCausal) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  D.isFutureTrapped_inner_of_complete hdim hRic hcomplete hsc
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms IsMaximalSpacetimeGeodesic.extend
#print axioms c2_ccPiece_geodesic
#print axioms c2_caus_geodesic
#print axioms C2ConeAt.smul
#print axioms c2_strongFailure_bad_neighborhood
#print axioms c2_strongFailure_sphere_return
#print axioms c2_caus_caus_exists_midpoint
#print axioms c2_maximal_null_through_nonchron_midpoint
#print axioms c2_jbar_initial
#print axioms c2_no_descending_chain
#print axioms c2IFut_subset_c2IFut_inner
#print axioms c2_inner_nonempty_of_locallyAchronal
#print axioms c2EFut_inner
#print axioms c2_isFutureTrapped_inner
#print axioms c2_spacelike_two_point_log
#print axioms c2_localAchronal_embedded_surface
#print axioms C2EmbeddedFutureTrappedSurface.isLocallyAchronal_of_stronglyCausal
#print axioms C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_complete
#print axioms c2_geodesic_normalized_null_arc
#print axioms c2_geodesic_exists_ne_before
