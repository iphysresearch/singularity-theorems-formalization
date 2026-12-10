import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- All three frozen typed alternatives now give actual finite maximal-affine ends.
-- The all-ray cone input is the frozen explicit Jacobi-expansion predicate.
-- Literal angular-cone area / vertex / first-caustic equivalence is a separate
-- fidelity obligation; neither that obligation nor final V is asserted here.
#check c2PointUnitNull
#check isCompact_c2PointUnitNull
#check c2PointUnitNull_cone
#check c2PointUnitNull_normalize
#check exists_c2_pointUnitNull_maxGeo_to_efut
#check famC_fixedVertex
#check continuousAt_pointMaxGeo
#check isCompact_pointMaxGeo_image
#check revC2_isMaximalSpacetimeGeodesic
#check revC2_nullFrameAlong
#check revC2_reconvergingAt
#check C2IsCausallyComplete.reverse_c2
#check C2RicciConvergence.reverse_c2
#check revC2_maxGeo_domain_eqOn
#check c2_chron_exit_of_reconverging
#check C2PastConeReconvergence.chron_exit
#check C2PastConeReconvergence.rev_chron_exit
#check c2_isCompact_EFut_of_exits
#check c2_isCompact_pointEFut_of_chron_exits
#check C2PastConeReconvergence.isCompact_c2EPast
#check C2PastConeReconvergence.isPastTrapped
#check C2PastConeReconvergence.hp_not_causallyComplete
#check C2PastConeReconvergence.hp_finite_affine_endpoint
#check c2_hp1970_ricci

#print C2PastConeReconvergence
#print C2HP1970Initial
#print C2HP1970RicciStatement

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example : S.C2HP1970CausalCoreStatement := c2_hp1970_causalCore
example : S.C2HP1970RicciStatement := c2_hp1970_ricci

example (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hinit : S.C2HP1970Initial) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_hp1970_ricci hconn hdim hchr hRic hgen hinit

example {p : X} (hrec : S.C2PastConeReconvergence p) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) : ¬ S.C2IsCausallyComplete :=
  hrec.hp_not_causallyComplete hdim hchr hRic hgen
end
example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms isCompact_c2PointUnitNull
#print axioms c2PointUnitNull_cone
#print axioms c2PointUnitNull_normalize
#print axioms exists_c2_pointUnitNull_maxGeo_to_efut
#print axioms famC_fixedVertex
#print axioms continuousAt_pointMaxGeo
#print axioms isCompact_pointMaxGeo_image
#print axioms revC2_isMaximalSpacetimeGeodesic
#print axioms revC2_nullFrameAlong
#print axioms revC2_reconvergingAt
#print axioms C2IsCausallyComplete.reverse_c2
#print axioms C2RicciConvergence.reverse_c2
#print axioms revC2_maxGeo_domain_eqOn
#print axioms c2_chron_exit_of_reconverging
#print axioms C2PastConeReconvergence.chron_exit
#print axioms C2PastConeReconvergence.rev_chron_exit
#print axioms c2_isCompact_EFut_of_exits
#print axioms c2_isCompact_pointEFut_of_chron_exits
#print axioms C2PastConeReconvergence.isCompact_c2EPast
#print axioms C2PastConeReconvergence.isPastTrapped
#print axioms C2PastConeReconvergence.hp_not_causallyComplete
#print axioms C2PastConeReconvergence.hp_finite_affine_endpoint
#print axioms c2_hp1970_ricci
