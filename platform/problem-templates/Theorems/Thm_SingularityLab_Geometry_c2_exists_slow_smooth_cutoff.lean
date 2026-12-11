import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open Set Filter Topology

theorem SingularityLab.Geometry.c2_exists_slow_smooth_cutoff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ -δ → χ t = 0) ∧
      (∀ t : ℝ, δ ≤ t → χ t = 1) ∧
      ∀ t : ℝ, |t * deriv χ t| < ε := by sorry
