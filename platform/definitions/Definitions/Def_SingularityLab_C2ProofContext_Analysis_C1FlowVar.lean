import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Internal hypothesis bundle: common local flow `α` and its linearization `Y` along `α`. -/
structure LocalFlowData (f : F → F) (W : Set F) (x₀ : F) (t₀ R r T C : ℝ) (α : F → ℝ → F)
    (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F) : Prop where
  isOpen : IsOpen W
  c1 : ContDiffOn ℝ 1 f W
  hR : 0 < R
  hr : 0 < r
  hT : 0 < T
  hC : 0 ≤ C
  hRW : closedBall x₀ R ⊆ W
  hrR : r < R
  hCb : ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C
  init : ∀ x ∈ closedBall x₀ r, α x t₀ = x
  deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t
  mem : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T), α x t ∈ closedBall x₀ R
  lip : ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r)
  Yinit : ∀ x ∈ closedBall x₀ r, Y x t₀ = ContinuousLinearMap.id ℝ F
  Yderiv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (Y x) ((fderiv ℝ f (α x t)).comp (Y x t)) (Icc (t₀ - T) (t₀ + T)) t



namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}















end LocalFlowData

end SingularityLab.Analysis
