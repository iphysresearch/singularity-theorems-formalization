import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SingularityLab.Geometry.c2_exists_smooth_phase_corner {F₀ F₁ : ℝ → E}
    (hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀) (hF₁ : ContDiff ℝ (⊤ : ℕ∞) F₁)
    (hjoin : F₀ 0 = F₁ 0) {P : Set (E × E)} (hP : IsOpen P)
    (hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      (F₀ 0, (1-s) • deriv F₀ 0 + s • deriv F₁ 0) ∈ P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (ξ : ℝ → E), 0 < r ∧ r < ρ ∧ ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      EqOn ξ F₀ (Iic (-r/2)) ∧ EqOn ξ F₁ (Ici (r/2)) ∧
      ∀ t ∈ Icc (-r) r, (ξ t, deriv ξ t) ∈ P := by sorry
