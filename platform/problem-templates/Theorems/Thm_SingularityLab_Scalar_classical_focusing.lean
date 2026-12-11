import Mathlib


/-!
# SG-01 §2.1: classical limit `a = 0`

With `a = 0` the budget lemma reduces to the standard one-dimensional focusing statement:
initial contraction `W 0 = 1`, `W' 0 = -κ < 0` and pointwise concavity `W'' ≤ 0` (wherever
`W > 0`) force a zero of `W` in `(0, 1/κ]`.

Scope.  The budget criterion relaxes only the *pointwise concavity* hypothesis of this scalar
comparison problem: `W'' ≤ a W` with `a ≥ 0` replaces `W'' ≤ 0`, at the price of the finite-interval
budget `∫₀ᵀ a < κ`, `1 ≤ (κ - ∫₀ᵀ a) T`, which couples `a` to the prescribed initial contraction `κ`
and to the interval length `T`.  Nothing here weakens any other hypothesis of the
Hawking–Penrose theorem (chronology, generic condition, trapped set, global causal structure).
-/

namespace SingularityLab.Scalar

open Set intervalIntegral

variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}









end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}

theorem SingularityLab.Scalar.classical_focusing
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 κ⁻¹, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 κ⁻¹, W t = 0 := by sorry
