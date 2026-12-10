import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Actual non-vacuous horizon/disconnection engine and stage theorem:
-- finite actual maximal affine endpoint OR same-carrier compact causal disconnection.
-- The finite endpoint can be upper or lower; no future-only incompleteness is asserted.
-- Actual two-sided near-maximal-line exclusion and the complete HP theorem remain open.
#check C2NoPastEnd.append
#check C2PastCausalRay.append
#check C2PastTimelikeRay
#check C2IsPastInextTimelike
#check C2DPlusT
#check C2HPlus
#check c2_exists_past_ray_in_closure
#check c2TLPiece_chartLine_actual
#check C2LocalChart.exists_timelike_exit_line
#check c2PastTimelikeRay_of_pieces
#check exists_c2PastInextTimelike
#check c2DPlusT_subset_c2JFut
#check C2PastTimelikeRay.append
#check IsPWFutureTimelikeC2.reparam
#check c2_exists_following
#check mem_c2DPlus_of_chron
#check exists_c2_good_ray
#check c2HPlus_eq_empty_of_isCompact
#check not_isCompact_closure_c2DPlusT
#check exists_c2_escaping_seq
#check c2_causallyDisconnected_of_trapped
#check C2IsFutureTrapped.causalDisconnection_of_HP
#check C2EmbeddedFutureTrappedSurface.causalDisconnection_of_HP_complete
#check C2EmbeddedFutureTrappedSurface.finite_affine_end_or_causal_disconnection

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}
example (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    IsCompact (S.C2EFut D.carrier) ∧ S.C2CausalDisconnectionBy (S.C2EFut D.carrier) :=
  ⟨D.isCompact_c2EFut_of_complete hdim hRic hcomplete,
    D.causalDisconnection_of_HP_complete hdim hchr hRic hgen hcomplete⟩
example {Z : Set X} (hZ : S.C2IsFutureTrapped Z)
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2CausalDisconnectionBy (S.C2EFut Z) := hZ.causalDisconnection_of_HP hchr hconj
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms C2NoPastEnd.append
#print axioms C2PastCausalRay.append
#print axioms c2_exists_past_ray_in_closure
#print axioms c2TLPiece_chartLine_actual
#print axioms C2LocalChart.exists_timelike_exit_line
#print axioms c2PastTimelikeRay_of_pieces
#print axioms exists_c2PastInextTimelike
#print axioms c2DPlusT_subset_c2JFut
#print axioms C2PastTimelikeRay.append
#print axioms IsPWFutureTimelikeC2.reparam
#print axioms c2_exists_following
#print axioms mem_c2DPlus_of_chron
#print axioms exists_c2_good_ray
#print axioms c2HPlus_eq_empty_of_isCompact
#print axioms not_isCompact_closure_c2DPlusT
#print axioms exists_c2_escaping_seq
#print axioms c2_causallyDisconnected_of_trapped
#print axioms C2IsFutureTrapped.causalDisconnection_of_HP
#print axioms C2EmbeddedFutureTrappedSurface.causalDisconnection_of_HP_complete
#print axioms C2EmbeddedFutureTrappedSurface.finite_affine_end_or_causal_disconnection
