import SingularityLab.Geometry.C2CompactNullDevelopment

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit the actual local chart cover. Must fail at that premise.
example {A : Set X} {c : ℝ → X} {a b : ℝ} {p₀ : X} {v₀ : E}
    (hab : a ≤ b) (hb0 : b ≤ 0)
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (hbq : b ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧ f =ᶠ[𝓝[Iic (0 : ℝ)] b] R.scalar := by
  exact c2_boundary_compact_development (S := S) hab hb0 q R hbq
end SingularityLab.Geometry
