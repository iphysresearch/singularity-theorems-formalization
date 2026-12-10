import SingularityLab.Scalar.BudgetFocusing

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

/-- **Old ⇒ New (pointwise part).**  Pointwise concavity on the positive region implies the
budget comparison hypothesis `W'' ≤ a W` for every `a ≥ 0`. -/
theorem concave_implies_budget_comparison {a : ℝ → ℝ}
    (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hconc : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ 0) :
    ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t :=
  fun t ht hWt => (hconc t ht hWt).trans (mul_nonneg (ha_nonneg t ht) hWt.le)

/-- **Classical focusing on `[0,T]`** (instance `a = 0` of `budget_focusing`):
`W 0 = 1`, `W' 0 = -κ`, `W'' ≤ 0` where `W > 0` on `[0,T]`, and `1 ≤ κ T` give a zero in `(0,T]`. -/
theorem classical_focusing_of_le
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hlen : 1 ≤ κ * T)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 T, W t = 0 := by
  have hA : ∫ _ in (0)..T, (0 : ℝ) = 0 := intervalIntegral.integral_zero
  refine budget_focusing (a := fun _ => 0) hW hW' hW''c continuousOn_const
    (fun _ _ => le_rfl) hW0 hW'0 ?_ ?_ ?_
  · intro t ht hWt
    simpa using hconc t ht hWt
  · rw [hA]; exact hκ
  · rw [hA, sub_zero]; exact hlen

/-- **Classical focusing, standard form**: zero of `W` in `(0, 1/κ]`. -/
theorem classical_focusing
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 κ⁻¹, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 κ⁻¹, W t = 0 :=
  classical_focusing_of_le hW hW' hW''c hκ (by rw [mul_inv_cancel₀ hκ.ne']) hW0 hW'0 hconc

/-- Classical focusing in `ContDiff ℝ 2` / `deriv` form. -/
theorem classical_focusing_contDiff
    (hW : ContDiff ℝ 2 W) (hκ : 0 < κ) (hW0 : W 0 = 1) (hW'0 : deriv W 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 κ⁻¹, 0 < W t → deriv (deriv W) t ≤ 0) :
    ∃ t ∈ Ioc 0 κ⁻¹, W t = 0 := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_of_contDiff_two hW
  exact classical_focusing h1 h2 h3 hκ hW0 hW'0 hconc

end SingularityLab.Scalar
