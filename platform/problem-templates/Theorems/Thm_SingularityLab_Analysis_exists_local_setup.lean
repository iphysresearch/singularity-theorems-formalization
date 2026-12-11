import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology Function intervalIntegral MeasureTheory
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem SingularityLab.Analysis.exists_local_setup {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      closedBall x₀ R ⊆ W ∧ r < R ∧ (∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C) ∧
      ∃ α : F → ℝ → F, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
        ∀ t ∈ Icc (t₀ - T) (t₀ + T),
          HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t ∧
            α x t ∈ closedBall x₀ R) ∧
        ∃ L' : ℝ≥0, ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r) := by sorry
