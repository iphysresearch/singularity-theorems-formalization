import SingularityLab.MatrixODE.AverageIntegralLimit
import SingularityLab.MatrixODE.AverageIntegralControls
import SingularityLab.MatrixODE.HalfLineControls

/-!
# SG-16 D (scalar layer): the three-pulse profile `q₃` and the old `controlQ` on the L¹ domain

* `q₃ = plateau3` (`plateau(t+5) − plateau(t) + plateau(t−5)`): compact support in `[-7,7]`,
  integrable, `total q₃ = J = total plateau > 0` (`J ≥ 2` from the old `two_le_integral_plateau`),
  `pastPart q₃ a = B(a+5) − B(a) + B(a−5)` with `B = pastPart plateau` monotone in `[0,J]`, hence
  `0 ≤ pastPart q₃ a ≤ J` for every `a` and **`TwoSidedHalfPlateauAverage q₃` through the general
  classification** `twoSidedHalfPlateauAverage_iff_past_le_total` (not by testing chosen starts).
* old `controlQ` (unchanged): integrable, `total controlQ = J`, and the honest tail
  `futurePart controlQ 3 = −J < 0`, obtained as the limit of the old `halfQ_controlQ_three`.
-/

namespace SingularityLab.MatrixODE

open MeasureTheory Set Filter Topology

/-! ### Generic helpers -/

/-- A continuous function vanishing off `Ioc A B` has `total = ∫_A^B`. -/
theorem total_eq_intervalIntegral {g : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hz : ∀ t, t ∉ Ioc A B → g t = 0) : total g = ∫ t in A..B, g t := by
  rw [total, intervalIntegral.integral_of_le hAB,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

/-- Translation of a past half-line integral: `pastPart (f(· + c)) a = pastPart f (a + c)`. -/
theorem pastPart_comp_add_right (f : ℝ → ℝ) (c a : ℝ) :
    pastPart (fun t => f (t + c)) a = pastPart f (a + c) := by
  rw [pastPart, pastPart, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic, ← integral_add_right_eq_self (μ := volume)
      (fun t => (Iic (a + c)).indicator f t) c]
  congr 1; funext t
  by_cases ht : t ≤ a
  · rw [indicator_of_mem (by exact ht), indicator_of_mem (by simp only [mem_Iic]; linarith)]
  · rw [indicator_of_notMem (by exact ht), indicator_of_notMem (by simp only [mem_Iic]; linarith)]

theorem integrable_plateau : Integrable plateau volume :=
  continuous_plateau.integrable_of_hasCompactSupport hasCompactSupport_plateau

theorem total_plateau_eq : total plateau = ∫ t in (-2 : ℝ)..2, plateau t :=
  total_eq_intervalIntegral (by norm_num) fun t ht => plateau_eq_zero (by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)

theorem total_plateau_pos : 0 < total plateau := by
  rw [total_plateau_eq]; linarith [two_le_integral_plateau]

theorem pastPart_plateau_nonneg (a : ℝ) : 0 ≤ pastPart plateau a :=
  setIntegral_nonneg measurableSet_Iic fun t _ => plateau_nonneg t

theorem pastPart_plateau_mono {a b : ℝ} (hab : a ≤ b) : pastPart plateau a ≤ pastPart plateau b :=
  setIntegral_mono_set integrable_plateau.integrableOn
    (Eventually.of_forall fun t => plateau_nonneg t) (Eventually.of_forall (Iic_subset_Iic.2 hab))

theorem pastPart_plateau_le_total (a : ℝ) : pastPart plateau a ≤ total plateau := by
  rw [total_eq_pastPart_add_futurePart integrable_plateau a]
  have : 0 ≤ futurePart plateau a := setIntegral_nonneg measurableSet_Ioi fun t _ => plateau_nonneg t
  linarith

/-! ### The three-pulse profile `q₃` -/

theorem plateau3_eq_zero {t : ℝ} (ht : t ∉ Ioc (-7 : ℝ) 7) : plateau3 t = 0 := by
  rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
  unfold plateau3
  rcases ht with h | h
  · rw [plateau_eq_zero (u := t + 5) (by rw [abs_of_neg (by linarith)]; linarith),
      plateau_eq_zero (u := t) (by rw [abs_of_neg (by linarith)]; linarith),
      plateau_eq_zero (u := t - 5) (by rw [abs_of_neg (by linarith)]; linarith)]
    ring
  · rw [plateau_eq_zero (u := t + 5) (by rw [abs_of_pos (by linarith)]; linarith),
      plateau_eq_zero (u := t) (by rw [abs_of_pos (by linarith)]; linarith),
      plateau_eq_zero (u := t - 5) (by rw [abs_of_pos (by linarith)]; linarith)]
    ring

theorem hasCompactSupport_plateau3 : HasCompactSupport plateau3 :=
  HasCompactSupport.intro (isCompact_Icc (a := (-7 : ℝ)) (b := 7)) fun _ ht =>
    plateau3_eq_zero fun h => ht (Ioc_subset_Icc_self h)

theorem integrable_plateau3 : Integrable plateau3 volume :=
  contDiff_plateau3.continuous.integrable_of_hasCompactSupport hasCompactSupport_plateau3

theorem plateau3_eq (t : ℝ) :
    plateau3 t = plateau (t + 5) - plateau t + plateau (t + -5) := by
  unfold plateau3; rw [← sub_eq_add_neg]

theorem total_plateau3 : total plateau3 = total plateau ∧ 0 < total plateau := by
  refine ⟨?_, total_plateau_pos⟩
  have h5 := integrable_plateau.comp_add_right (5 : ℝ)
  have hm5 := integrable_plateau.comp_add_right (-5 : ℝ)
  have h1 : Integrable (fun t => plateau (t + 5) - plateau t) volume := h5.sub integrable_plateau
  rw [total, funext plateau3_eq, integral_add h1 hm5, integral_sub h5 integrable_plateau,
    integral_add_right_eq_self (μ := volume) plateau 5,
    integral_add_right_eq_self (μ := volume) plateau (-5), total]
  ring

/-- `pastPart q₃ a = B(a+5) − B(a) + B(a−5)` with `B = pastPart plateau`. -/
theorem pastPart_plateau3 (a : ℝ) :
    pastPart plateau3 a = pastPart plateau (a + 5) - pastPart plateau a + pastPart plateau (a - 5) := by
  have h5 := (integrable_plateau.comp_add_right (5 : ℝ)).integrableOn (s := Iic a)
  have hm5 := (integrable_plateau.comp_add_right (-5 : ℝ)).integrableOn (s := Iic a)
  have h0 := integrable_plateau.integrableOn (s := Iic a)
  have e1 := pastPart_comp_add_right plateau 5 a
  have e2 := pastPart_comp_add_right plateau (-5) a
  rw [← sub_eq_add_neg] at e2
  rw [← e1, ← e2]
  have h1 : IntegrableOn (fun t => plateau (t + 5) - plateau t) (Iic a) volume := h5.sub h0
  simp only [pastPart]
  rw [← integral_sub h5 h0, ← integral_add h1 hm5]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  simp only [plateau3, sub_eq_add_neg]

/-- **`q₃` satisfies the two-sided half-line plateau condition**, through the general L¹
classification: `0 ≤ pastPart q₃ a ≤ total q₃` for every `a`. -/
theorem twoSidedHalf_plateau3 : TwoSidedHalfPlateauAverage plateau3 := by
  refine (twoSidedHalfPlateauAverage_iff_past_le_total integrable_plateau3).2 fun a => ?_
  rw [pastPart_plateau3, total_plateau3.1]
  have m1 := pastPart_plateau_mono (show a ≤ a + 5 by linarith)
  have m2 := pastPart_plateau_mono (show a - 5 ≤ a by linarith)
  have n1 := pastPart_plateau_nonneg (a - 5)
  have u1 := pastPart_plateau_le_total (a + 5)
  constructor <;> linarith

/-! ### The old `controlQ` on the L¹ domain -/

theorem integrable_controlQ : Integrable controlQ volume :=
  continuous_controlQ.integrable_of_hasCompactSupport hasCompactSupport_controlQ

theorem total_controlQ : total controlQ = total plateau := by
  rw [total_eq_intervalIntegral (A := -7) (B := 7) (by norm_num) fun t ht => controlQ_eq_zero
    fun h => ht ⟨by linarith [h.1], h.2⟩, integral_controlQ le_rfl le_rfl, total_plateau_eq]

/-- The honest tail of `controlQ` from the start `3` is `−J`: the limit of the old
`halfQ_controlQ_three`. -/
theorem futurePart_controlQ_three : futurePart controlQ 3 = -total plateau := by
  have hlim := tendsto_halfQ integrable_controlQ 3
  have hc : Tendsto (fun R : ℝ => halfQ controlQ 3 R) atTop
      (𝓝 (-∫ t in (-2 : ℝ)..2, plateau t)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
      exact (halfQ_controlQ_three hR).symm)
  rw [tendsto_nhds_unique hlim hc, total_plateau_eq]

theorem futurePart_controlQ_three_neg : futurePart controlQ 3 < 0 := by
  rw [futurePart_controlQ_three]; linarith [total_plateau_pos]

/-! ### C (optional). The zero-total boundary control `q₀ = plateau − plateau(· − 5)` -/

theorem integrable_plateauDiff : Integrable plateauDiff volume :=
  integrable_plateau.sub (integrable_plateau.comp_sub_right 5)

theorem total_plateauDiff : total plateauDiff = 0 := by
  rw [total, show plateauDiff = fun t => plateau t - plateau (t - 5) from rfl,
    integral_sub integrable_plateau (integrable_plateau.comp_sub_right 5),
    integral_sub_right_eq_self (μ := volume) plateau 5, sub_self]

theorem plateauDiff_zero : plateauDiff 0 = 1 := by
  unfold plateauDiff
  rw [plateau_eq_one (u := 0) (by norm_num), plateau_eq_zero (u := 0 - 5) (by norm_num)]
  norm_num

/-- `q₀`: full-line condition holds (total `0 ≥ 0`), two-sided half-line fails (zero-total
rigidity, `q₀(0) = 1 ≠ 0`). -/
theorem plateauDiff_control : PlateauAverageNonneg plateauDiff ∧
    ¬ TwoSidedHalfPlateauAverage plateauDiff := by
  refine ⟨(plateauAverageNonneg_iff integrable_plateauDiff).2 total_plateauDiff.ge, fun h => ?_⟩
  have hc : Continuous plateauDiff :=
    continuous_plateau.sub (continuous_plateau.comp (continuous_id.sub continuous_const))
  have := (twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero hc integrable_plateauDiff
    total_plateauDiff).1 h 0
  rw [plateauDiff_zero] at this
  norm_num at this

end SingularityLab.MatrixODE
