import SingularityLab.Geometry.C2BoundaryLocalNull

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Omit precisely non-reachability. A reachable boundary point need not have
-- a past boundary ray with no topological past endpoint.
example {A : Set X} (hA : IsClosed A) {z : X} (hz : z ∈ closure (S.C2JFut A)) :
    ∃ c : ℝ → X, c 0 = z ∧ S.C2PastCausalRay c ∧ C2NoPastEnd c ∧
      (∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) ∧
      ∀ t ≤ 0, ∃ u v : ℝ, u < t ∧ t ≤ v ∧ v ≤ 0 ∧ (t < 0 → t < v) ∧
        S.C2BoundaryNullArc A c u v :=
  LorentzSpacetimeC2.exists_c2PastBoundaryNullArcs hA hz
end SingularityLab.Geometry
