import SingularityLab.Geometry.C2HP1970CausalCoreProof

/-!
Actual closed-future-trapped-surface branch of the classical C² HP theorem.
The same embedded compact surface, actual fixed-scale normal development,
compact horismos and faithful achronal inner set are used inside the explicit
completeness reductio. The final endpoint lies on a genuine maximal nonzero
future causal affine geodesic; the finite end may be upper or lower.
The all-ray cone and compact spacelike hypersurface branches remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Original chronology, causal Ricci convergence and causal curvature genericity
plus the actual same embedded closed future trapped surface imply incompleteness.
Affine completeness is only the local reductio assumption, not an extra premise. -/
theorem C2EmbeddedFutureTrappedSurface.hp_not_causallyComplete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) : ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomplete hRic hgen
  have hZ := D.isFutureTrapped_inner_of_HP_complete hdim hchr hRic hgen hcomplete
  exact hZ.contradiction_of_HP hchr hconj

/-- An actual maximal-affine finite-end witness for the closed trapped-surface
branch. No Cauchy/noncompactness/global-hyperbolicity or unproved core hypothesis.
This is a finite upper OR lower end, not a future-only conclusion. -/
theorem C2EmbeddedFutureTrappedSurface.hp_finite_affine_endpoint
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end (D.hp_not_causallyComplete hdim hchr hRic hgen)

end LorentzSpacetimeC2
end SingularityLab.Geometry
