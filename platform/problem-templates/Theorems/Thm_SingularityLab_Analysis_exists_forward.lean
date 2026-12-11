import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

theorem SingularityLab.Analysis.exists_forward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ b, HasDerivWithinAt α (A t (α t)) (Icc t₀ b) t := by sorry
