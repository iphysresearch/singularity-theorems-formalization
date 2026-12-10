import SingularityLab.Scalar.ClassicalLimit

/-!
# SG-01 §2.2: explicit non-concave rational instance

`W t = ((1 - t)³ + 24 (1 - t)) / 25`, `a = 1/4`, `T = 2`, `κ = 27/25`.

* `W` is `C^n` for every `n` (in particular `C^∞`); `a` is continuous and nonnegative;
* `W 0 = 1`, `W' 0 = -27/25`;
* `A = ∫₀² 1/4 = 1/2 < κ` and `(κ - A) T = 29/25 ≥ 1`;
* `0 < W t ↔ t < 1`, and `a W - W'' = (1 - t)³ / 100 ≥ 0` there;
* `W'' 0 = 6/25 > 0`, so pointwise concavity fails (for every `T ≥ 0`);
* `W 1 = 0`; the zero in `(0,2]` is also obtained by *calling* `budget_focusing`.

This is an instance of the scalar comparison problem only; it is not realised here as an
Einstein–matter spacetime.
-/

namespace SingularityLab.Scalar.Example

open Set intervalIntegral

/-- The explicit profile `W`. -/
noncomputable def W (t : ℝ) : ℝ := ((1 - t) ^ 3 + 24 * (1 - t)) / 25

/-- Its first derivative. -/
noncomputable def W' (t : ℝ) : ℝ := (-3 * (1 - t) ^ 2 - 24) / 25

/-- Its second derivative. -/
noncomputable def W'' (t : ℝ) : ℝ := 6 * (1 - t) / 25

/-- The budget function `a = 1/4`. -/
noncomputable def a (_t : ℝ) : ℝ := 1 / 4

/-- Interval length `T = 2`. -/
noncomputable def T : ℝ := 2

/-- Initial contraction `κ = 27/25`. -/
noncomputable def κ : ℝ := 27 / 25

private theorem hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub 1

theorem hasDerivAt_W (t : ℝ) : HasDerivAt W (W' t) t := by
  have h1 := hasDerivAt_one_sub t
  refine (((h1.fun_pow 3).add (h1.const_mul 24)).div_const 25).congr_deriv ?_
  simp only [W']
  push_cast
  ring

theorem hasDerivAt_W' (t : ℝ) : HasDerivAt W' (W'' t) t := by
  have h1 := hasDerivAt_one_sub t
  refine ((((h1.fun_pow 2).const_mul (-3)).sub_const 24).div_const 25).congr_deriv ?_
  simp only [W'']
  push_cast
  ring

theorem continuous_W'' : Continuous W'' := by
  unfold W''
  fun_prop

/-- `W` is `C^n` for every `n : WithTop ℕ∞` (so `C^∞`, indeed analytic). -/
theorem contDiff_W (n : WithTop ℕ∞) : ContDiff ℝ n W := by
  unfold W
  fun_prop

theorem contDiff_W_infty : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_W _

theorem deriv_W : deriv W = W' := funext fun t => (hasDerivAt_W t).deriv

theorem deriv_deriv_W : deriv (deriv W) = W'' := by
  rw [deriv_W]
  exact funext fun t => (hasDerivAt_W' t).deriv

theorem continuousOn_a : ContinuousOn a (Icc 0 T) := continuousOn_const

theorem a_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t := fun _ _ => by norm_num [a]

theorem W_zero : W 0 = 1 := by norm_num [W]

theorem W'_zero : W' 0 = -κ := by norm_num [W', κ]

theorem deriv_W_zero : deriv W 0 = -(27 / 25) := by rw [deriv_W, W'_zero, κ]

/-- `A = ∫₀² a = 1/2`. -/
theorem budget_eq : ∫ t in (0)..T, a t = 1 / 2 := by
  simp only [a, T, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem budget_lt : ∫ t in (0)..T, a t < κ := by
  rw [budget_eq, κ]; norm_num

theorem budget_product : (κ - ∫ t in (0)..T, a t) * T = 29 / 25 := by
  rw [budget_eq, κ, T]; norm_num

theorem budget_len : 1 ≤ (κ - ∫ t in (0)..T, a t) * T := by
  rw [budget_product]; norm_num

/-- `W > 0` exactly for `t < 1`. -/
theorem W_pos_iff (t : ℝ) : 0 < W t ↔ t < 1 := by
  have hfac : W t = (1 - t) * ((1 - t) ^ 2 + 24) / 25 := by unfold W; ring
  have hq : 0 < (1 - t) ^ 2 + 24 := by positivity
  rw [hfac]
  constructor
  · intro h
    by_contra ht
    push Not at ht
    have : (1 - t) * ((1 - t) ^ 2 + 24) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
    linarith
  · intro ht
    have : 0 < (1 - t) * ((1 - t) ^ 2 + 24) := mul_pos (by linarith) hq
    positivity

/-- The comparison defect: `a W - W'' = (1 - t)³ / 100`. -/
theorem defect_eq (t : ℝ) : a t * W t - W'' t = (1 - t) ^ 3 / 100 := by
  simp only [a, W, W'']
  ring

/-- The budget comparison hypothesis holds: `W'' ≤ a W` wherever `W > 0`. -/
theorem comparison : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t := by
  intro t _ hWt
  have ht : t < 1 := (W_pos_iff t).1 hWt
  have h3 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
  have := defect_eq t
  have : 0 ≤ a t * W t - W'' t := by rw [this]; positivity
  linarith

theorem W''_zero : W'' 0 = 6 / 25 := by norm_num [W'']

theorem deriv_deriv_W_zero : deriv (deriv W) 0 = 6 / 25 := by rw [deriv_deriv_W, W''_zero]

/-- **Pointwise concavity fails** on every `[0,T₀]`, `T₀ ≥ 0`: at `t = 0`, `W 0 = 1 > 0` but
`W'' 0 = 6/25 > 0`. -/
theorem not_concave (T₀ : ℝ) (hT₀ : 0 ≤ T₀) :
    ¬ ∀ t ∈ Icc 0 T₀, 0 < W t → W'' t ≤ 0 := by
  intro h
  have := h 0 ⟨le_rfl, hT₀⟩ (by rw [W_zero]; norm_num)
  rw [W''_zero] at this
  norm_num at this

theorem W_one : W 1 = 0 := by norm_num [W]

/-- **The main theorem applied to the explicit instance** (zero obtained by calling
`budget_focusing`, not by exhibiting `t = 1`). -/
theorem focusing : ∃ t ∈ Ioc 0 T, W t = 0 :=
  budget_focusing hasDerivAt_W hasDerivAt_W' continuous_W'' continuousOn_a a_nonneg
    W_zero W'_zero comparison budget_lt budget_len

/-- **Strict enlargement at the scalar level (`New ∧ ¬Old`).**  The instance satisfies every
hypothesis of the budget criterion, while the classical pointwise-concavity hypothesis fails. -/
theorem new_and_not_old :
    (ContDiff ℝ (⊤ : ℕ∞) W ∧ ContinuousOn a (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ a t) ∧
      W 0 = 1 ∧ deriv W 0 = -κ ∧
      (∀ t ∈ Icc 0 T, 0 < W t → deriv (deriv W) t ≤ a t * W t) ∧
      ∫ t in (0)..T, a t < κ ∧ 1 ≤ (κ - ∫ t in (0)..T, a t) * T) ∧
    ¬ (∀ t ∈ Icc 0 T, 0 < W t → deriv (deriv W) t ≤ 0) := by
  refine ⟨⟨contDiff_W_infty, continuousOn_a, a_nonneg, W_zero, ?_, ?_, budget_lt, budget_len⟩, ?_⟩
  · rw [deriv_W]; exact W'_zero
  · rw [deriv_deriv_W]; exact comparison
  · rw [deriv_deriv_W]; exact not_concave T (by norm_num [T])

/-- The `ContDiff` form of the main theorem also applies to the instance. -/
theorem focusing_contDiff : ∃ t ∈ Ioc 0 T, W t = 0 := by
  obtain ⟨⟨-, ha, ha0, hW0, hW'0, hcmp, hb, hl⟩, -⟩ := new_and_not_old
  exact budget_focusing_contDiff (by norm_num [T]) (by norm_num [κ])
    (contDiff_W 2) ha ha0 hW0 hW'0 hcmp hb hl

end SingularityLab.Scalar.Example
