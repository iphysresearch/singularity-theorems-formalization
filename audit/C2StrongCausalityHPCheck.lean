import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Original HP chronology + all causal conjugacy gives ACTUAL strong causality.
-- Same-carrier trapped inner under the original geometric assumptions + explicit completeness.
-- No HP p.538 horizon/line contradiction or final isolated/fresh V is asserted here.
#check c2_pw_append_caus
#check c2_null_geodesic_continues_achronal_trace
#check c2_jbar_exit_of_ne
#check c2_jbar_propagate_null
#check PWC2.reverse_c2
#check c2_vel_comp_neg
#check revC2_revC2
#check CCPiece.reverse_c2
#check TLPiece.reverse_c2
#check IsPWFutureCausalC2.reverse_c2
#check IsPWFutureTimelikeC2.reverse_c2
#check revC2_chron
#check revC2_caus
#check revC2_jbar
#check IsMaximalSpacetimeGeodesic.reverse_c2
#check revC2_cone_vel
#check revC2_null_vel
#check c2_jbar_propagate_null_back
#check c2_stronglyCausal_of_HP
#check c2_stronglyCausal_of_complete_ricci
#check C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_HP_complete

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}
example (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2StronglyCausal := c2_stronglyCausal_of_HP hchr hconj
example (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  D.isFutureTrapped_inner_of_HP_complete hdim hchr hRic hgen hcomplete
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms c2_pw_append_caus
#print axioms c2_null_geodesic_continues_achronal_trace
#print axioms c2_jbar_exit_of_ne
#print axioms c2_jbar_propagate_null
#print axioms PWC2.reverse_c2
#print axioms c2_vel_comp_neg
#print axioms revC2_revC2
#print axioms CCPiece.reverse_c2
#print axioms TLPiece.reverse_c2
#print axioms IsPWFutureCausalC2.reverse_c2
#print axioms IsPWFutureTimelikeC2.reverse_c2
#print axioms revC2_chron
#print axioms revC2_caus
#print axioms revC2_jbar
#print axioms IsMaximalSpacetimeGeodesic.reverse_c2
#print axioms revC2_cone_vel
#print axioms revC2_null_vel
#print axioms c2_jbar_propagate_null_back
#print axioms c2_stronglyCausal_of_HP
#print axioms c2_stronglyCausal_of_complete_ricci
#print axioms C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_HP_complete
