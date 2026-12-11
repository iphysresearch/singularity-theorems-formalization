import SingularityLab.Geometry.C2PastMaximalCoverage

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit C2NoPastEnd, while retaining every actual scalar/trace premise.
example {c : ℝ → X} {p₀ : X} {v₀ : E} {Θ : ℝ → ℝ}
    (hcont : ContinuousOn Θ (Iic 0)) (hmono : MonotoneOn Θ (Iic 0)) (h0 : Θ 0 = 0)
    (htrace : ∀ s ≤ 0, Θ s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (Θ s)) :
    Θ '' Iic 0 = S.maxDom p₀ v₀ 0 ∩ Iic 0 := by
  exact c2_past_development_maximal_image (S := S) hcont hmono h0 htrace
end SingularityLab.Geometry
