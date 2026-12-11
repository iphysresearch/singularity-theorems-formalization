import SingularityLab.Geometry.C2PastGenerator

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit the non-reachability premise. The theorem must still require it.
example {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) :
    ∃ β : ℝ → X, β 0 = z ∧ S.C2PastCausalRay β ∧
      LorentzSpacetimeC2.C2NoPastEnd β ∧
      (∀ s ≤ 0, β s ∈ frontier (S.C2IFut A)) ∧
      (∀ s ≤ 0, S.C2Caus (β s) z) := by
  exact LorentzSpacetimeC2.exists_c2PastGenerator hA hz
end SingularityLab.Geometry
