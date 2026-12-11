import SingularityLab.Geometry.C2PastCausalRay

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (v : ℕ → X) (hcaus : ∀ n, S.C2Caus (v (n + 1)) (v n))
    (hne : ∀ n, v n ≠ v (n + 1)) :
    ∃ β : ℝ → X, (∀ n : ℕ, β (-(n : ℝ)) = v n) ∧
      S.C2PastCausalRay β ∧ LorentzSpacetimeC2.C2NoPastEnd β := by
  exact LorentzSpacetimeC2.exists_c2PastCausalRay_of_vertices v hcaus hne
end SingularityLab.Geometry
