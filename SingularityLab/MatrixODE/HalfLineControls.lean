import SingularityLab.MatrixODE.HalfLineAverage
import SingularityLab.MatrixODE.AverageControls

/-!
# SG-06 A/D (scalar / matrix layer only): controls for the half-line plateau conditions

**Scalar and matrix layer only**; no space-time is constructed here.

* **Full line does not imply half line** (`not_forwardHalf_controlQ`, `fullLine_not_forwardHalf`):
  the SG-05 control `controlQ = 2·plateau − plateau(· − 5)` satisfies the full-line condition
  `PlateauAverageNonneg`, but from the start `a = 3` a wide half-plateau (`R ≥ 4`) only sees the
  negative pulse: `Q⁺_{controlQ}(3,R) = −∫_{−2}^{2} plateau ≤ −2` (`halfQ_controlQ_three`), so
  the forward half-line condition fails.  A proved non-implication, not a space-time
  counterexample.
* **Half line is strictly weaker than pointwise** (`halfline_scalar_strictness`): the smooth even
  profile `controlP(t) = 1 − 2·plateau(t)` has `controlP(0) = −1` but `Q⁺_{controlP}(a,R) ≥ R − 8`
  for every start `a` (`halfQ_controlP_ge`: the half-plateau is `1` on `[a, a+R]`, the negative
  perturbation has support length `≤ 4` and size `≤ 2`), hence satisfies the two-sided half-line
  condition.  `controlP = 1` for `|t| ≥ 2`: it is **not** compactly supported
  (`not_hasCompactSupport_controlP`) and not integrable on `ℝ`.
* **Matrix level** (`halfline_matrix_strictness`): `controlKP = diag(controlP, 0)` (`d = 2`) is
  continuous, symmetric, non-zero at `0`, its trace satisfies the two-sided half-line condition
  and is not pointwise non-negative; by the full-line theorem (via
  `tidal_eq_zero_of_index_twoSided`) some index form of `controlKP` on a finite interval is
  negative (`controlKP_exists_neg_index`).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Set MeasureTheory intervalIntegral

/-! ### The full-line condition does not imply the half-line condition -/

/-- From the start `3`, a wide half-plateau sees only the negative pulse of `controlQ`. -/
theorem halfQ_controlQ_three {R : ℝ} (hR : 4 ≤ R) :
    halfQ controlQ 3 R = -∫ t in (-2 : ℝ)..2, plateau t := by
  have hR0 : 0 < R := by linarith
  rw [halfQ, intervalIntegral.integral_congr (g := fun t => -plateau (t - 5)) fun t ht => ?_]
  · rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_right (fun t => plateau t) 5,
      integral_eq_of_vanish continuous_plateau (c := -2) (e := 2) (A := 3 - 5)
        (B := 3 + 2 * R - 5) (by norm_num) (by linarith) fun t ht => plateau_vanish ht]
  · rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [controlQ]
    rw [plateau_vanish (Or.inr (by linarith [ht.1] : (2 : ℝ) ≤ t))]
    by_cases h7 : t ≤ 7
    · rw [bumpAt_eq_one hR0 (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith)]; ring
    · push Not at h7
      rw [plateau_vanish (Or.inr (by linarith : (2 : ℝ) ≤ t - 5))]; ring

/-- **`controlQ` fails the forward half-line condition** (at the start `3`, `ε = 1`). -/
theorem not_forwardHalf_controlQ : ¬ ForwardHalfPlateauAverage controlQ := fun h => by
  obtain ⟨R₀, -, hR₀⟩ := h 3 1 one_pos
  have := hR₀ (max R₀ 4) (le_max_left _ _)
  rw [halfQ_controlQ_three (le_max_right _ _)] at this
  linarith [two_le_integral_plateau]

/-- **Full line ⇏ half line** (scalar level): `controlQ` satisfies `PlateauAverageNonneg` but not
the forward half-line condition. -/
theorem fullLine_not_forwardHalf :
    PlateauAverageNonneg controlQ ∧ ¬ ForwardHalfPlateauAverage controlQ :=
  ⟨plateauAverageNonneg_controlQ, not_forwardHalf_controlQ⟩

/-- The full-line condition does not imply the forward half-line condition, even for smooth
compactly supported functions. -/
theorem not_forall_fullLine_imp_forwardHalf :
    ¬ ∀ r : ℝ → ℝ, Continuous r → PlateauAverageNonneg r → ForwardHalfPlateauAverage r :=
  fun h => not_forwardHalf_controlQ (h _ continuous_controlQ plateauAverageNonneg_controlQ)

/-! ### A half-line control that is not pointwise non-negative -/

theorem hasCompactSupport_plateau : HasCompactSupport plateau :=
  HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht => plateau_vanish (by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · left; linarith
    · right; linarith)

/-- `∫_a^b plateau ≤ 4` for every `a ≤ b` (`0 ≤ plateau ≤ 1`, support in `[−2, 2]`). -/
theorem integral_plateau_le_four {a b : ℝ} (hab : a ≤ b) : ∫ t in a..b, plateau t ≤ 4 := by
  have hint : Integrable plateau :=
    continuous_plateau.integrable_of_hasCompactSupport hasCompactSupport_plateau
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Ioc a b, plateau t ≤ ∫ t, plateau t :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => plateau_nonneg t)
    _ = ∫ t in Ioc (-2 : ℝ) 2, plateau t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => plateau_vanish (by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h
          · left; exact h
          · right; linarith)).symm
    _ = ∫ t in (-2 : ℝ)..2, plateau t := (intervalIntegral.integral_of_le (by norm_num)).symm
    _ ≤ ∫ t in (-2 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (continuous_plateau.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ => plateau_le_one t
    _ = 4 := by simp; norm_num

/-- The scalar half-line control profile `controlP(t) = 1 − 2·plateau(t)`. -/
noncomputable def controlP (t : ℝ) : ℝ := 1 - 2 * plateau t

theorem contDiff_controlP : ContDiff ℝ (⊤ : ℕ∞) controlP :=
  contDiff_const.sub (contDiff_const.mul contDiff_plateau_smooth)

theorem continuous_controlP : Continuous controlP :=
  contDiff_controlP.continuous

theorem controlP_zero : controlP 0 = -1 := by
  rw [controlP, plateau_eq_one (by norm_num)]; norm_num

theorem controlP_eq_one {t : ℝ} (ht : 2 ≤ |t|) : controlP t = 1 := by
  rw [controlP, plateau_eq_zero ht]; ring

theorem controlP_neg (t : ℝ) : controlP (-t) = controlP t := by
  rw [controlP, controlP, plateau_neg]

theorem not_nonneg_controlP : ¬ ∀ t, 0 ≤ controlP t := fun h => by
  have := h 0; rw [controlP_zero] at this; norm_num at this

/-- `controlP` is not compactly supported (it equals `1` for `|t| ≥ 2`). -/
theorem not_hasCompactSupport_controlP : ¬ HasCompactSupport controlP := fun h => by
  obtain ⟨M, hM⟩ := h.isCompact.bddAbove
  set t : ℝ := |M| + 3
  have ht : 2 ≤ |t| := by
    rw [abs_of_pos (by positivity)]; linarith [abs_nonneg M]
  have hmem : t ∈ tsupport controlP :=
    subset_tsupport _ (by rw [Function.mem_support, controlP_eq_one ht]; norm_num)
  have := hM hmem
  linarith [le_abs_self M]

/-- **The half-line estimate** `Q⁺_{controlP}(a,R) ≥ R − 8` for every start `a` and `R > 0`. -/
theorem halfQ_controlP_ge {a R : ℝ} (hR : 0 < R) : R - 8 ≤ halfQ controlP a R := by
  have hab : a ≤ a + 2 * R := by linarith
  have hf : Continuous fun t => bumpAt a R t ^ 2 := (continuous_bumpAt a R).pow 2
  have hfp : Continuous fun t => bumpAt a R t ^ 2 * plateau t := hf.mul continuous_plateau
  have e : halfQ controlP a R = (∫ t in a..(a + 2 * R), bumpAt a R t ^ 2) -
      2 * ∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 * plateau t := by
    rw [halfQ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) ((hfp.intervalIntegrable _ _).const_mul 2)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [controlP]; ring
  -- `∫ f² ≥ R`: the half-plateau is `1` on `[a, a+R]`
  have h1 : R ≤ ∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a (a + R))
      (hf.intervalIntegrable (a + R) _)]
    have hA : ∫ t in a..(a + R), bumpAt a R t ^ 2 = R := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
      · simp
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only
      rw [bumpAt_eq_one hR (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]),
        one_pow]
    have hB : 0 ≤ ∫ t in (a + R)..(a + 2 * R), bumpAt a R t ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
    linarith
  -- `∫ f² plateau ≤ ∫ plateau ≤ 4`
  have h2 : ∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 * plateau t ≤ 4 := by
    refine le_trans (intervalIntegral.integral_mono_on hab (hfp.intervalIntegrable _ _)
      (continuous_plateau.intervalIntegrable _ _) fun t _ => ?_) (integral_plateau_le_four hab)
    have h0 := plateau_nonneg t
    have hb1 : bumpAt a R t ^ 2 ≤ 1 := by
      have := plateau_le_one ((t - a) / R)
      have := plateau_nonneg ((t - a) / R)
      simp only [bumpAt]; nlinarith
    nlinarith
  rw [e]; linarith

theorem forwardHalf_controlP : ForwardHalfPlateauAverage controlP := fun a ε hε =>
  ⟨8, by norm_num, fun R hR => by
    have := halfQ_controlP_ge (a := a) (show (0 : ℝ) < R by linarith); linarith⟩

theorem twoSidedHalf_controlP : TwoSidedHalfPlateauAverage controlP := by
  refine ⟨forwardHalf_controlP, ?_⟩
  have e : (fun t => controlP (-t)) = controlP := funext controlP_neg
  rw [e]; exact forwardHalf_controlP

/-- **Scalar-level strictness of the two-sided half-line condition**: a smooth function, negative
at `0`, satisfies the two-sided half-line condition but is not pointwise non-negative.  It is not
compactly supported. -/
theorem halfline_scalar_strictness :
    ContDiff ℝ (⊤ : ℕ∞) controlP ∧ ¬ HasCompactSupport controlP ∧ controlP 0 = -1 ∧
      TwoSidedHalfPlateauAverage controlP ∧ ¬ ∀ t, 0 ≤ controlP t :=
  ⟨contDiff_controlP, not_hasCompactSupport_controlP, controlP_zero, twoSidedHalf_controlP,
    not_nonneg_controlP⟩

/-! ### Matrix level -/

/-- The matrix control `K(t) = diag(controlP(t), 0)` (screen dimension `2`). -/
noncomputable def controlKP (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (Pi.single 0 (controlP t))

theorem controlKP_trace (t : ℝ) : (controlKP t).trace = controlP t := by
  simp [controlKP, Matrix.trace_diagonal]

theorem continuous_controlKP : Continuous controlKP := by
  unfold controlKP
  refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simpa using continuous_controlP
  · simpa [Pi.single_apply, hk] using continuous_const

theorem controlKP_symm (t : ℝ) : (controlKP t)ᵀ = controlKP t := Matrix.diagonal_transpose _

theorem controlKP_zero_ne_zero : controlKP 0 ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 0
  simp [controlKP, controlP_zero] at this

/-- **Matrix-level strictness of the two-sided half-line condition**: `controlKP` is continuous,
symmetric, non-zero at `0`, its trace satisfies the two-sided half-line condition, and its trace
is not pointwise non-negative. -/
theorem halfline_matrix_strictness :
    Continuous controlKP ∧ (∀ t, (controlKP t)ᵀ = controlKP t) ∧ controlKP 0 ≠ 0 ∧
      TwoSidedHalfPlateauAverage (fun t => (controlKP t).trace) ∧
      ¬ ∀ t, 0 ≤ (controlKP t).trace := by
  refine ⟨continuous_controlKP, controlKP_symm, controlKP_zero_ne_zero, ?_, ?_⟩
  · simpa only [controlKP_trace] using twoSidedHalf_controlP
  · simpa only [controlKP_trace] using not_nonneg_controlP

/-- Along `controlKP` some index form on a finite interval is negative (by
`tidal_eq_zero_of_index_twoSided`, since `controlKP 0 ≠ 0`). -/
theorem controlKP_exists_neg_index : ∃ a b : ℝ, a ≤ b ∧ ∃ V V' : ℝ → Fin 2 → ℝ,
    (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) ∧ (∀ t ∈ Icc a b, ContinuousAt V' t) ∧
      V a = 0 ∧ V b = 0 ∧ indexForm controlKP V V' a b < 0 := by
  by_contra h
  push Not at h
  obtain ⟨-, -, -, hav, -⟩ := halfline_matrix_strictness
  exact controlKP_zero_ne_zero (tidal_eq_zero_of_index_twoSided continuous_controlKP
    controlKP_symm hav (fun a b hab V V' hV hV' ha hb => h a b hab V V' hV hV' ha hb) 0)

end SingularityLab.MatrixODE
