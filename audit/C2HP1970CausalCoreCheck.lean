import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Actual p.538 causal core, both trapped-set time directions, and the original
-- same embedded closed future trapped surface branch with finite affine endpoint.
-- The original all-ray cone and compact hypersurface branches remain open.
-- This incremental consumer does not perform final isolated/fresh V.
#check C2GSeg
#check C2GSeg.ccPiece
#check C2LocalChart.radialGSeg
#check C2LocalChart.radialGSeg_of_causIn
#check C2PastChain
#check c2_pastQuasiLimit_chain
#check C2PastChain.bound
#check C2GSeg.of_rev
#check C2CLIn.of_rev
#check C2FutureChain
#check c2_futureQuasiLimit_chain
#check C2FutureChain.bound
#check C2FutureChain.not_TL_vertices
#check C2PastChain.not_TL_vertices
#check c2_no_longer_mixed_vertices
#check c2_twoSidedChains_of_compact_hit
#check c2_twoSidedNearMaxChains_of_disconnection
#check IsPWFutureTimelikeC2.properTimeC2_pos
#check C2Caus.trans_C2TL
#check C2TL.trans_caus
#check c2_corner_TL
#check C2FutureChain.positive_alignment
#check C2PastChain.positive_alignment
#check c2_anchor_positive_alignment
#check C2FutureChain.exists_maximal_development
#check C2PastChain.toGeodesic
#check c2_twoSided_maximal_development
#check c2_twoSided_vertex_maximum_of_disconnection
#check C2AllCausalGeodesicsConjugate.no_twoSided_vertex_maximum
#check C2StronglyCausal.reverse_c2
#check C2CausalDisconnectionBy.of_rev
#check C2IsPastTrapped.causalDisconnection
#check c2_noCompactCausalDisconnection_of_HP
#check C2IsFutureTrapped.contradiction_of_HP
#check C2IsPastTrapped.contradiction_of_HP
#check c2_hp1970_causalCore
#check C2EmbeddedFutureTrappedSurface.hp_not_causallyComplete
#check C2EmbeddedFutureTrappedSurface.hp_finite_affine_endpoint

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example : S.C2HP1970CausalCoreStatement := c2_hp1970_causalCore

example (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate)
    (htrap : (∃ Z : Set X, S.C2IsFutureTrapped Z) ∨
      (∃ Z : Set X, S.C2IsPastTrapped Z)) : False :=
  c2_hp1970_causalCore hconn hdim hchr hconj htrap

example (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  D.hp_finite_affine_endpoint hdim hchr hRic hgen
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms C2GSeg.ccPiece
#print axioms C2LocalChart.radialGSeg
#print axioms C2LocalChart.radialGSeg_of_causIn
#print axioms c2_pastQuasiLimit_chain
#print axioms C2PastChain.bound
#print axioms C2GSeg.of_rev
#print axioms C2CLIn.of_rev
#print axioms c2_futureQuasiLimit_chain
#print axioms C2FutureChain.bound
#print axioms C2FutureChain.not_TL_vertices
#print axioms C2PastChain.not_TL_vertices
#print axioms c2_no_longer_mixed_vertices
#print axioms c2_twoSidedChains_of_compact_hit
#print axioms c2_twoSidedNearMaxChains_of_disconnection
#print axioms IsPWFutureTimelikeC2.properTimeC2_pos
#print axioms C2Caus.trans_C2TL
#print axioms C2TL.trans_caus
#print axioms c2_corner_TL
#print axioms C2FutureChain.positive_alignment
#print axioms C2PastChain.positive_alignment
#print axioms c2_anchor_positive_alignment
#print axioms C2FutureChain.exists_maximal_development
#print axioms C2PastChain.toGeodesic
#print axioms c2_twoSided_maximal_development
#print axioms c2_twoSided_vertex_maximum_of_disconnection
#print axioms C2AllCausalGeodesicsConjugate.no_twoSided_vertex_maximum
#print axioms C2StronglyCausal.reverse_c2
#print axioms C2CausalDisconnectionBy.of_rev
#print axioms C2IsPastTrapped.causalDisconnection
#print axioms c2_noCompactCausalDisconnection_of_HP
#print axioms C2IsFutureTrapped.contradiction_of_HP
#print axioms C2IsPastTrapped.contradiction_of_HP
#print axioms c2_hp1970_causalCore
#print axioms C2EmbeddedFutureTrappedSurface.hp_not_causallyComplete
#print axioms C2EmbeddedFutureTrappedSurface.hp_finite_affine_endpoint
