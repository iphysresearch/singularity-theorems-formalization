import SingularityLab

set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Actual same-carrier generator coverage and compact horismos under an explicit
-- completeness reductio. This does not supply an achronal trapped source or the HP core.
#check IsPWFutureCausalC2.caus_between
#check IsPWFutureCausalC2.achronal_image_of_not_chron
#check c2EFut_subset_frontier_c2IFut
#check IsPWFutureCausalC2.image_subset_efut
#check exists_c2_efut_achronal_curve
#check c2_boundary_initial_null_arc
#check continuousAt_tangentMaxGeo
#check continuousOn_tangentMaxGeo
#check isCompact_tangentMaxGeo_image
#check C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment_of_complete
#check c2_exit_of_nonnormal
#check c2_initial_normal_of_endpoint_mem_efut
#check c2_boundary_compact_development_on
#check c2_boundary_compact_development_forward_on
#check exists_c2_finite_boundary_development
#check exists_c2_future_null_maxGeo_to_efut
#check c2_maxGeo_comp_mul
#check C2EmbeddedFutureTrappedSurface.exists_fixedScaleNormalGeo_to_efut
#check C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_mem_jfut
#check C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_complete
#check c2_inner_nonempty_of_compact_chronological
#check c2EFut_nonempty_of_compact_chronological
#check c2_inner_closed_achronal_of_compact_chronological
#check c2IsAchronal_c2EFut
#check c2EFut_inner_superset
#check c2EFut_idempotent_of_achronal
#check C2IsFutureTrapped.isCompact

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete)
    (hchr : S.C2IsChronological) :
    IsCompact (S.C2EFut D.carrier) ∧ (S.C2EFut D.carrier).Nonempty :=
  ⟨D.isCompact_c2EFut_of_complete hdim hRic hcomplete,
    c2EFut_nonempty_of_compact_chronological D.compact D.nonempty hchr⟩
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms IsPWFutureCausalC2.caus_between
#print axioms IsPWFutureCausalC2.achronal_image_of_not_chron
#print axioms c2EFut_subset_frontier_c2IFut
#print axioms IsPWFutureCausalC2.image_subset_efut
#print axioms exists_c2_efut_achronal_curve
#print axioms c2_boundary_initial_null_arc
#print axioms continuousAt_tangentMaxGeo
#print axioms continuousOn_tangentMaxGeo
#print axioms isCompact_tangentMaxGeo_image
#print axioms C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment_of_complete
#print axioms c2_exit_of_nonnormal
#print axioms c2_initial_normal_of_endpoint_mem_efut
#print axioms c2_boundary_compact_development_on
#print axioms c2_boundary_compact_development_forward_on
#print axioms exists_c2_finite_boundary_development
#print axioms exists_c2_future_null_maxGeo_to_efut
#print axioms c2_maxGeo_comp_mul
#print axioms C2EmbeddedFutureTrappedSurface.exists_fixedScaleNormalGeo_to_efut
#print axioms C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_mem_jfut
#print axioms C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_complete
#print axioms c2_inner_nonempty_of_compact_chronological
#print axioms c2EFut_nonempty_of_compact_chronological
#print axioms c2_inner_closed_achronal_of_compact_chronological
#print axioms c2IsAchronal_c2EFut
#print axioms c2EFut_inner_superset
#print axioms c2EFut_idempotent_of_achronal
#print axioms C2IsFutureTrapped.isCompact
