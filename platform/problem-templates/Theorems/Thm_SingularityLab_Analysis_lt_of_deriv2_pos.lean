import Mathlib

set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Filter Topology MeasureTheory intervalIntegral

theorem SingularityLab.Analysis.lt_of_deriv2_pos {L L₁ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt L (L₁ s) s) (h0 : L₁ 0 = 0) (hc : 0 < c)
    (hL₁ : HasDerivAt L₁ c 0) : ∃ ε > 0, ∀ s, s ≠ 0 → |s| < ε → L 0 < L s := by sorry
