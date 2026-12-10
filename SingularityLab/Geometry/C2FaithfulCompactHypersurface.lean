import SingularityLab.Geometry.C2SpacelikeHyperplaneAlgebra
import SingularityLab.Geometry.C2FiniteHorismosGenerator
import SingularityLab.Geometry.C2ClosedTrappedHP

/-!
Faithful actual compact embedded spacelike hypersurface
branch. Every local parameterization is on the SAME displayed carrier. Actual
finite EFut generation, actual initial normality and pure three-plane algebra
prove EFut⊆carrier. Compact EFut and actual SC give the original trapped inner;
the original proved HP core then gives the finite actual maximal-affine endpoint.
No weak Local-carrier substitution, null normal, GH, Cauchy, covering-space or
core provider is introduced. Frozen HP predicates and old wrappers are unchanged.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG32Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Every actual future-horismos point belongs to the SAME hypersurface carrier.
The proof uses neither strong causality, curvature nor affine completeness. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.c2EFut_subset_carrier
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4) :
    S.C2EFut D.carrier ⊆ D.carrier := by
  intro y hy
  by_contra hyD
  obtain ⟨p, hp, v, T, hvne, hvfuture, hvnull, hT, hTd, hygeo⟩ :=
    exists_c2_future_null_maxGeo_to_efut hy hyD
  obtain ⟨σ, u₀, hbase, hσ, ⟨C⟩⟩ := D.local_spacelike p hp
  have hnull : gBase S σ u₀ v v = 0 := by
    simpa only [gBase, hbase] using hvnull
  have hfuture : S.IsFutureVecC2 (σ u₀) v := by
    rw [hbase]
    exact hvfuture
  have hTd' : T ∈ S.maxDom (σ u₀) v 0 := by
    simpa only [hbase] using hTd
  have hE : S.maxGeo (σ u₀) v 0 T ∈ S.C2EFut D.carrier := by
    rw [hbase, ← hygeo]
    exact hy
  obtain ⟨h0, hG0, hGv, hG, _⟩ := S.maxGeo_spec (σ u₀) v 0
  have hseg : Icc (0 : ℝ) T ⊆ S.maxDom (σ u₀) v 0 :=
    hG.1.2.1.Icc_subset h0 hTd'
  have hnormal := c2_initial_normal_of_endpoint_mem_efut_spacelike C
    hσ.1 hσ.2.1 hσ.2.2 hnull hfuture hT hseg hE
  obtain ⟨w, hw⟩ := c2_exists_not_perp_spacelike_hypersurface hdim hσ hnull hvne
  exact hw (hnormal w)

/-- The actual horismos equals the actual carrier's chronological inner set;
the carrier itself has not been assumed globally achronal. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.c2EFut_eq_inner
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4) :
    S.C2EFut D.carrier = D.carrier \ S.C2IFut D.carrier := by
  apply Subset.antisymm
  · intro y hy
    exact ⟨D.c2EFut_subset_carrier hdim hy, hy.2⟩
  · rintro y ⟨hyD, hyI⟩
    exact ⟨S.subset_c2JFut D.carrier hyD, hyI⟩

/-- Actual compactness of the original carrier's EFut. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.isCompact_c2EFut
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4) :
    IsCompact (S.C2EFut D.carrier) := by
  rw [D.c2EFut_eq_inner hdim]
  exact D.compact.diff (S.isOpen_c2IFut D.carrier)

/-- The original future-trapped predicate is proved on the faithful inner
of the SAME carrier. Original carrier achronality is a conclusion neither assumed
nor needed; actual local achronality is derived from actual SC and actual patches. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.isFutureTrapped_inner
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4)
    (hsc : S.C2StronglyCausal) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  c2_isFutureTrapped_inner D.compact
    (D.isLocallyAchronal_of_stronglyCausal hsc) D.nonempty (D.isCompact_c2EFut hdim)

/-- Original chronology and all-maximal-causal conjugacy contradict the actual
faithful compact spacelike hypersurface. All global causal tools are proved. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.contradiction_of_HP
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) : False := by
  have hsc := c2_stronglyCausal_of_HP hchr hconj
  exact (D.isFutureTrapped_inner hdim hsc).contradiction_of_HP hchr hconj

/-- Faithful compact hypersurface branch of the original geometric HP assumptions.
Completeness is used only as the reductio assumption. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.hp_not_causallyComplete
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) : ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomplete hRic hgen
  exact D.contradiction_of_HP hdim hchr hconj

/-- A genuine actual maximal nonzero future-causal affine geodesic has an
unattained finite upper OR lower endpoint. No future-only conclusion is asserted. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.hp_finite_affine_endpoint
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end (D.hp_not_causallyComplete hdim hchr hRic hgen)

end LorentzSpacetimeC2
end SingularityLab.Geometry
