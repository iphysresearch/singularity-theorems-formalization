import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Filter Topology MeasureTheory intervalIntegral

theorem SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv {f f₁ : ℝ × ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (-δ) δ ×ˢ Icc a b))
    (hcont₁ : ContinuousOn f₁ (Icc (-δ) δ ×ˢ Icc a b))
    (hderiv : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun σ => f (σ, t)) (f₁ (s, t)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => ∫ t in a..b, f (s, t)) (∫ t in a..b, f₁ (s₀, t)) s₀ := by sorry
