import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-05 D (scalar / matrix layer only): strictness controls for the plateau-average condition

These are **scalar and matrix** controls.  They are not space-time counterexamples and say nothing
about the strictness of the full space-time curvature package or of the full singularity
hypothesis package (those levels are recorded as open in the SG-05 review packet).

* `controlQ t = 2·plateau(t) − plateau(t − 5)`: `C^∞` (`contDiff_controlQ`), compactly supported
  (`controlQ_eq_zero`, `hasCompactSupport_controlQ`), `controlQ 5 = −1`, positive total integral
  (`integral_controlQ_pos`); the wide plateau is eventually `1` on the support
  (`bumpAt_eq_one_on_support`), so `Q_q(t₀,R) = ∫_{−2}^{2} plateau ≥ 2` (`plateauQ_controlQ`), hence
  `PlateauAverageNonneg controlQ` although `controlQ` is not pointwise non-negative
  (`scalar_strictness`).
* `controlK t = diag(q(t), 0, 0)` (`d = 3`): continuous, symmetric, `tr = q`, non-zero at `5`; it
  satisfies the averaged trace hypothesis of `tidal_eq_zero_of_index_avg` but not the pointwise
  trace hypothesis of `tidal_eq_zero_of_index_nonneg` (`matrix_strictness`).  Since
  `controlK 5 ≠ 0`, the averaged theorem forces a negative index form along it
  (`controlK_exists_neg_index`): the index-form hypothesis is not implied by the averaged trace
  condition.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Set MeasureTheory intervalIntegral

theorem contDiff_plateau_smooth : ContDiff ℝ (⊤ : ℕ∞) plateau := by
  unfold plateau
  have h := Real.smoothTransition.contDiff (n := ⊤)
  exact (h.comp (contDiff_id.add contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

/-- The scalar control profile `q(t) = 2·plateau(t) − plateau(t − 5)`. -/
noncomputable def controlQ (t : ℝ) : ℝ := 2 * plateau t - plateau (t - 5)

theorem contDiff_controlQ : ContDiff ℝ (⊤ : ℕ∞) controlQ := by
  unfold controlQ
  exact (contDiff_const.mul contDiff_plateau_smooth).sub
    (contDiff_plateau_smooth.comp (contDiff_id.sub contDiff_const))

theorem continuous_controlQ : Continuous controlQ :=
  contDiff_controlQ.continuous

theorem controlQ_eq_zero {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 7) : controlQ t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  unfold controlQ
  rcases ht with h | h
  · rw [plateau_eq_zero (u := t) (by rw [abs_of_neg (by linarith)]; linarith),
      plateau_eq_zero (u := t - 5) (by rw [abs_of_neg (by linarith)]; linarith)]
    ring
  · rw [plateau_eq_zero (u := t) (by rw [abs_of_pos (by linarith)]; linarith),
      plateau_eq_zero (u := t - 5) (by rw [abs_of_pos (by linarith)]; linarith)]
    ring

theorem hasCompactSupport_controlQ : HasCompactSupport controlQ :=
  HasCompactSupport.intro isCompact_Icc fun _ ht => controlQ_eq_zero ht

theorem controlQ_five : controlQ 5 = -1 := by
  unfold controlQ
  rw [plateau_eq_zero (u := 5) (by norm_num [abs_of_pos]),
    plateau_eq_one (u := 5 - 5) (by norm_num)]
  ring

theorem not_nonneg_controlQ : ¬ ∀ t, 0 ≤ controlQ t := fun h => by
  have := h 5; rw [controlQ_five] at this; norm_num at this

/-- A function vanishing on `(-∞, c] ∪ [e, ∞)` with `[c,e] ⊆ [A,B]` has the same integral over
both intervals. -/
theorem integral_eq_of_vanish {g : ℝ → ℝ} (hg : Continuous g) {c e A B : ℝ} (hAc : A ≤ c)
    (heB : e ≤ B) (hz : ∀ t, t ≤ c ∨ e ≤ t → g t = 0) :
    ∫ t in A..B, g t = ∫ t in c..e, g t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi A c) (hi c B),
    ← intervalIntegral.integral_add_adjacent_intervals (hi c e) (hi e B)]
  have h1 : ∫ t in A..c, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]; · simp
    rw [Set.uIcc_of_le hAc] at ht
    exact hz t (Or.inl ht.2)
  have h2 : ∫ t in e..B, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]; · simp
    rw [Set.uIcc_of_le heB] at ht
    exact hz t (Or.inr ht.1)
  rw [h1, h2, zero_add, add_zero]

theorem plateau_vanish {t : ℝ} (ht : t ≤ -2 ∨ 2 ≤ t) : plateau t = 0 := by
  rcases ht with h | h
  · exact plateau_eq_zero (by rw [abs_of_neg (by linarith)]; linarith)
  · exact plateau_eq_zero (by rw [abs_of_pos (by linarith)]; linarith)

theorem continuous_plateau : Continuous plateau := differentiable_plateau.continuous

/-- The full integral of the control profile equals `∫_{−2}^{2} plateau`. -/
theorem integral_controlQ {A B : ℝ} (hA : A ≤ -7) (hB : 7 ≤ B) :
    ∫ t in A..B, controlQ t = ∫ t in (-2 : ℝ)..2, plateau t := by
  have hp : ∀ a b : ℝ, IntervalIntegrable plateau volume a b := fun a b =>
    continuous_plateau.intervalIntegrable a b
  have hp5 : ∀ a b : ℝ, IntervalIntegrable (fun t => plateau (t - 5)) volume a b := fun a b =>
    (continuous_plateau.comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  unfold controlQ
  rw [intervalIntegral.integral_sub ((hp A B).const_mul 2) (hp5 A B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    integral_eq_of_vanish continuous_plateau (c := -2) (e := 2) (A := A) (B := B) (by linarith)
      (by linarith) fun t ht => plateau_vanish ht,
    integral_eq_of_vanish continuous_plateau (c := -2) (e := 2) (A := A - 5) (B := B - 5)
      (by linarith) (by linarith) fun t ht => plateau_vanish ht]
  ring

theorem two_le_integral_plateau : 2 ≤ ∫ t in (-2 : ℝ)..2, plateau t := by
  have hp : ∀ a b : ℝ, IntervalIntegrable plateau volume a b := fun a b =>
    continuous_plateau.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp (-2) (-1)) (hp (-1) 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hp (-1) 1) (hp 1 2)]
  have h1 : 0 ≤ ∫ t in (-2 : ℝ)..(-1), plateau t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => plateau_nonneg t
  have h3 : 0 ≤ ∫ t in (1 : ℝ)..2, plateau t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => plateau_nonneg t
  have h2 : ∫ t in (-1 : ℝ)..1, plateau t = 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
    · simp; norm_num
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact plateau_eq_one (abs_le.2 ⟨ht.1, ht.2⟩)
  linarith

/-- The wide plateau is eventually `1` on the support `[−2, 7]` of the control profile. -/
theorem bumpAt_eq_one_on_support {t₀ R : ℝ} (hR : |t₀| + 7 ≤ R) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) 7) : bumpAt t₀ R t = 1 := by
  have hR0 : 0 < R := by linarith [abs_nonneg t₀]
  have : |t| ≤ 7 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  exact bumpAt_eq_one hR0 (by linarith [abs_sub t t₀])

/-- The full integral of the control profile is positive (`∫ q = ∫_{−2}^{2} plateau ≥ 2`). -/
theorem integral_controlQ_pos : 0 < ∫ t in (-7 : ℝ)..7, controlQ t := by
  rw [integral_controlQ le_rfl le_rfl]; linarith [two_le_integral_plateau]

/-- Once the wide plateau covers `[−2, 7]`, the weighted integral is the positive constant
`∫_{−2}^{2} plateau`. -/
theorem plateauQ_controlQ {t₀ R : ℝ} (hR : |t₀| + 7 ≤ R) :
    plateauQ controlQ t₀ R = ∫ t in (-2 : ℝ)..2, plateau t := by
  have hpt : ∀ t, bumpAt t₀ R t ^ 2 * controlQ t = controlQ t := by
    intro t
    by_cases ht : t ∈ Icc (-2 : ℝ) 7
    · rw [bumpAt_eq_one_on_support hR ht]; ring
    · rw [controlQ_eq_zero ht, mul_zero]
  rw [plateauQ]
  simp_rw [hpt]
  exact integral_controlQ (by linarith [neg_abs_le t₀, le_abs_self t₀, abs_nonneg t₀])
    (by linarith [neg_abs_le t₀, le_abs_self t₀, abs_nonneg t₀])

theorem plateauAverageNonneg_controlQ : PlateauAverageNonneg controlQ := fun t₀ ε hε =>
  ⟨|t₀| + 7, by linarith [abs_nonneg t₀], fun R hR => by
    rw [plateauQ_controlQ hR]; linarith [two_le_integral_plateau]⟩

/-- **Scalar-level strictness**: a smooth, compactly supported function, negative at `t = 5`,
satisfies the plateau-average condition but is not pointwise non-negative. -/
theorem scalar_strictness :
    ContDiff ℝ (⊤ : ℕ∞) controlQ ∧ HasCompactSupport controlQ ∧ controlQ 5 = -1 ∧
      PlateauAverageNonneg controlQ ∧ ¬ ∀ t, 0 ≤ controlQ t :=
  ⟨contDiff_controlQ, hasCompactSupport_controlQ, controlQ_five, plateauAverageNonneg_controlQ,
    not_nonneg_controlQ⟩

/-- The matrix control `K(t) = diag(q(t), 0, 0)` (transverse dimension `3`). -/
noncomputable def controlK (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (Pi.single 0 (controlQ t))

theorem controlK_trace (t : ℝ) : (controlK t).trace = controlQ t := by
  simp [controlK, Matrix.trace_diagonal]

theorem continuous_controlK : Continuous controlK := by
  unfold controlK
  refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simpa using continuous_controlQ
  · simpa [Pi.single_apply, hk] using continuous_const

theorem controlK_symm (t : ℝ) : (controlK t)ᵀ = controlK t := Matrix.diagonal_transpose _

theorem controlK_five_ne_zero : controlK 5 ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 0
  simp [controlK, controlQ_five] at this

/-- **Matrix-level strictness**: `controlK` is continuous, symmetric, non-zero at `5`, its trace
satisfies the plateau-average condition, and its trace is not pointwise non-negative. -/
theorem matrix_strictness :
    Continuous controlK ∧ (∀ t, (controlK t)ᵀ = controlK t) ∧ controlK 5 ≠ 0 ∧
      PlateauAverageNonneg (fun t => (controlK t).trace) ∧
      ¬ ∀ t, 0 ≤ (controlK t).trace := by
  refine ⟨continuous_controlK, controlK_symm, controlK_five_ne_zero, ?_, ?_⟩
  · simpa only [controlK_trace] using plateauAverageNonneg_controlQ
  · simpa only [controlK_trace] using not_nonneg_controlQ

/-- Along `controlK` some index form on a finite interval is negative (by
`tidal_eq_zero_of_index_avg`, since `controlK 5 ≠ 0`). -/
theorem controlK_exists_neg_index : ∃ a b : ℝ, a ≤ b ∧ ∃ V V' : ℝ → Fin 3 → ℝ,
    (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) ∧ (∀ t ∈ Icc a b, ContinuousAt V' t) ∧
      V a = 0 ∧ V b = 0 ∧ indexForm controlK V V' a b < 0 := by
  by_contra h
  push Not at h
  obtain ⟨-, -, -, hav, -⟩ := matrix_strictness
  exact controlK_five_ne_zero (tidal_eq_zero_of_index_avg continuous_controlK controlK_symm hav
    (fun a b hab V V' hV hV' ha hb => h a b hab V V' hV hV' ha hb) 5)

end SingularityLab.MatrixODE
