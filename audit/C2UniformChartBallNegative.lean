import SingularityLab.Geometry.C2UniformChartBall

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Interface control: arbitrary pointwise neighbourhood choices cannot replace local uniformity.
example {q : X → X} {L : ∀ y, S.C2LocalChart (q y)} {r : X → ℝ}
    (hr : ∀ y, r y < (L y).ri) (hpointwise : ∀ y, y ∈ (L y).OB (r y))
    {v : ℕ → X} (hexit : ∀ n, v (n + 1) ∈ (L (v n)).SB (r (v n))) :
    ¬ ∃ p, Tendsto v atTop (𝓝 p) := by
  exact LorentzSpacetimeC2.sphere_vertices_not_tendsto hr hpointwise hexit
end SingularityLab.Geometry
