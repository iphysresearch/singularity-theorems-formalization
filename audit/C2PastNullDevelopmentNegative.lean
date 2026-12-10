import SingularityLab.Geometry.C2PastNullDevelopment

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit the actual frontier premise, retaining the actual ray.
example {A : Set X} {c : ℝ → X} (hray : S.C2PastCausalRay c) :
    ∃ (q₀ : C2BoundaryArcChart S A c) (v₀ : E) (Θ : ℝ → ℝ),
      0 ∈ q₀.window ∧ v₀ = vel (E := E) q₀.γ (q₀.θ 0) ∧
      ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧ Θ 0 = 0 ∧
      ∀ s ≤ 0, Θ s ∈ S.maxDom (c 0) v₀ 0 ∧ c s = S.maxGeo (c 0) v₀ 0 (Θ s) := by
  exact exists_c2_past_boundary_development (S := S) hray
end SingularityLab.Geometry
