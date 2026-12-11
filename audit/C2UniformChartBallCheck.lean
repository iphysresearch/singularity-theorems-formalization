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

-- Construct the actual family, its compact balls and the infinite-exit obstruction without
-- a supplied local/global bridge, causality assumption, smooth metric or four-dimensional Fact.
example :
    ∃ (q : X → X) (L : ∀ y, S.C2LocalChart (q y)) (r : X → ℝ),
      (∀ y, 0 < r y ∧ r y < (L y).ri ∧ y ∈ (L y).OB (r y)) ∧
      (∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ (L y).OB (r y)) ∧
      (∀ y, IsCompact ((L y).CB (r y))) ∧
      ∀ v : ℕ → X, (∀ n, v (n + 1) ∈ (L (v n)).SB (r (v n))) →
        ¬ ∃ p, Tendsto v atTop (𝓝 p) := by
  obtain ⟨q, L, r, hr, huniform⟩ := S.exists_uniform_charts
  refine ⟨q, L, r, hr, huniform, ?_, ?_⟩
  · intro y
    exact C2ChartBall.isCompact_CB (L y).hcmp (hr y).2.1
  · intro v hexit
    exact LorentzSpacetimeC2.sphere_vertices_not_tendsto
      (fun y => (hr y).2.1) huniform hexit

#print axioms exists_locally_uniform_open_cover
#print axioms not_tendsto_of_locally_uniform_exits
#print axioms LorentzSpacetimeC2.exists_c2LocalChart
#print axioms LorentzSpacetimeC2.exists_uniform_charts
#print axioms LorentzSpacetimeC2.sphere_vertices_not_tendsto
end SingularityLab.Geometry
