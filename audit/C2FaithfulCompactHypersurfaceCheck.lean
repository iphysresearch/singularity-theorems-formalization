import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- The faithful same-carrier compact spacelike hypersurface branch, with
-- actual original EFut, original p538 core, and actual finite maximal-affine end.
-- The old weak Local-carrier input is not substituted for the actual embedding.
-- All-ray cone and the full original p544 total theorem remain open; not final V.
#check c2_exit_of_nonnormal_spacelike
#check c2_initial_normal_of_endpoint_mem_efut_spacelike
#check c2_localAchronal_embedded_spacelike
#check C2EmbeddedCompactSpacelikeHypersurface.isLocallyAchronal_of_stronglyCausal
#check c2_exit_of_nonnormal_nullNormal_wrapper
#check c2_localAchronal_nullNormal_wrapper
#check c2_exists_not_perp_spacelike_hyperplane
#check c2_exists_not_perp_spacelike_hypersurface
#check C2EmbeddedCompactSpacelikeHypersurface.c2EFut_subset_carrier
#check C2EmbeddedCompactSpacelikeHypersurface.c2EFut_eq_inner
#check C2EmbeddedCompactSpacelikeHypersurface.isCompact_c2EFut
#check C2EmbeddedCompactSpacelikeHypersurface.isFutureTrapped_inner
#check C2EmbeddedCompactSpacelikeHypersurface.contradiction_of_HP
#check C2EmbeddedCompactSpacelikeHypersurface.hp_not_causallyComplete
#check C2EmbeddedCompactSpacelikeHypersurface.hp_finite_affine_endpoint

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4) :
    S.C2EFut D.carrier ⊆ D.carrier := D.c2EFut_subset_carrier hdim

example (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  D.hp_finite_affine_endpoint hdim hchr hRic hgen

example : S.C2HP1970CausalCoreStatement := c2_hp1970_causalCore
end
example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms c2_exit_of_nonnormal_spacelike
#print axioms c2_initial_normal_of_endpoint_mem_efut_spacelike
#print axioms c2_localAchronal_embedded_spacelike
#print axioms C2EmbeddedCompactSpacelikeHypersurface.isLocallyAchronal_of_stronglyCausal
#print axioms c2_exit_of_nonnormal_nullNormal_wrapper
#print axioms c2_localAchronal_nullNormal_wrapper
#print axioms c2_exists_not_perp_spacelike_hyperplane
#print axioms c2_exists_not_perp_spacelike_hypersurface
#print axioms C2EmbeddedCompactSpacelikeHypersurface.c2EFut_subset_carrier
#print axioms C2EmbeddedCompactSpacelikeHypersurface.c2EFut_eq_inner
#print axioms C2EmbeddedCompactSpacelikeHypersurface.isCompact_c2EFut
#print axioms C2EmbeddedCompactSpacelikeHypersurface.isFutureTrapped_inner
#print axioms C2EmbeddedCompactSpacelikeHypersurface.contradiction_of_HP
#print axioms C2EmbeddedCompactSpacelikeHypersurface.hp_not_causallyComplete
#print axioms C2EmbeddedCompactSpacelikeHypersurface.hp_finite_affine_endpoint
