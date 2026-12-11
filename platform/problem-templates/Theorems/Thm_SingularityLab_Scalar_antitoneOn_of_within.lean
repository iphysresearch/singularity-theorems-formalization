import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Scalar
end SingularityLab.Scalar
open SingularityLab
open SingularityLab.Scalar
open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ}

theorem SingularityLab.Scalar.antitoneOn_of_within {τ : ℝ} (hτ : τ ≤ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hneg : ∀ t ∈ Ioo t₀ τ, W' t ≤ 0) : AntitoneOn W (Icc t₀ τ) := by sorry
