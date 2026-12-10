import SingularityLab.Geometry.C2PastCausalRay

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (v : ℕ → X) (hcaus : ∀ n, S.C2Caus (v (n + 1)) (v n))
    (hne : ∀ n, v n ≠ v (n + 1)) (hno : ¬ ∃ p, Tendsto v atTop (𝓝 p)) :
    ∃ β : ℝ → X, (∀ n : ℕ, β (-(n : ℝ)) = v n) ∧
      S.C2PastCausalRay β ∧ LorentzSpacetimeC2.C2NoPastEnd β :=
  LorentzSpacetimeC2.exists_c2PastCausalRay_of_vertices v hcaus hne hno

-- Consume the original curve family directly and check actual finite suffixes.
example {ι : Type*} (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i)) {z : X}
    (hz : Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z))
    (hnostart : ¬ ∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x)) :
    ∃ β : ℝ → X, β 0 = z ∧
      (∀ t < 0, ContinuousOn β (Icc t 0) ∧ S.IsPWFutureCausalC2 β t 0) ∧
      LorentzSpacetimeC2.C2NoPastEnd β ∧ ∀ t ≤ 0, S.C2Caus (β t) z := by
  obtain ⟨β, hβ0, hβray, hβend, hreach⟩ :=
    LorentzSpacetimeC2.exists_c2PastCausalRay_of_no_initial_limit 𝒰 c a b hc hz hnostart
  exact ⟨β, hβ0, fun t ht => ⟨(hβray t ht).continuousOn, hβray t ht⟩, hβend, hreach⟩

#print axioms LorentzSpacetimeC2.C2Caus.exists_curve_on_past_unit_interval
#print axioms LorentzSpacetimeC2.c2PastRay_of_pieces
#print axioms LorentzSpacetimeC2.exists_c2PastCausalRay_of_vertices
#print axioms LorentzSpacetimeC2.exists_c2PastCausalRay_of_no_initial_limit
end SingularityLab.Geometry
