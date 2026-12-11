import SingularityLab.Geometry.BounceWindowAverageBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability and positive total of the explicit unit affine Ricci density

All integrals below are justified by actual L1 proofs. The comparison uses a rational
compensator with integrable derivative, so no exact improper-integral evaluation is required.
The application to actual geodesics and the frozen plateau average is separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology MeasureTheory

noncomputable def inverseSquareWeight (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹ ^ 2
noncomputable def spatialRicciWeight (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2) ^ 3
noncomputable def rationalCompensator (t : ℝ) : ℝ := t / (1 + t ^ 2) ^ 2
noncomputable def unitRicciDensity (p t : ℝ) : ℝ := rTL p t * timelikeAffineDensity p t

theorem inverseSquareWeight_nonneg (t : ℝ) : 0 ≤ inverseSquareWeight t := sq_nonneg _

theorem inverseSquareWeight_pos (t : ℝ) : 0 < inverseSquareWeight t := by
  unfold inverseSquareWeight
  positivity

theorem inverseSquareWeight_le_cauchy (t : ℝ) :
    inverseSquareWeight t ≤ (1 + t ^ 2)⁻¹ := by
  have hA : 0 < 1 + t ^ 2 := by positivity
  have hi : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.mpr hA.le
  have hi1 : (1 + t ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ hA).2 (by nlinarith [sq_nonneg t])
  unfold inverseSquareWeight
  nlinarith

theorem continuous_inverseSquareWeight : Continuous inverseSquareWeight := by
  unfold inverseSquareWeight
  have hA : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  exact (hA.inv₀
    (fun t => ne_of_gt (by positivity : 0 < 1 + t ^ 2))).pow 2

theorem integrable_inverseSquareWeight : Integrable inverseSquareWeight := by
  refine integrable_inv_one_add_sq.mono' continuous_inverseSquareWeight.aestronglyMeasurable ?_
  filter_upwards [] with t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (inverseSquareWeight_nonneg t)] using
    inverseSquareWeight_le_cauchy t

theorem spatialRicciWeight_nonneg (t : ℝ) : 0 ≤ spatialRicciWeight t := by
  unfold spatialRicciWeight
  positivity

theorem spatialRicciWeight_le_inverseSquare (t : ℝ) :
    spatialRicciWeight t ≤ inverseSquareWeight t := by
  have hA : 0 < 1 + t ^ 2 := by positivity
  have hquot : t ^ 2 / (1 + t ^ 2) ≤ 1 :=
    (div_le_iff₀ hA).2 (by nlinarith)
  calc
    _ = (t ^ 2 / (1 + t ^ 2)) * inverseSquareWeight t := by
      unfold spatialRicciWeight inverseSquareWeight
      field_simp [hA.ne']
    _ ≤ 1 * inverseSquareWeight t :=
      mul_le_mul_of_nonneg_right hquot (inverseSquareWeight_nonneg t)
    _ = _ := one_mul _

theorem continuous_spatialRicciWeight : Continuous spatialRicciWeight := by
  unfold spatialRicciWeight
  exact (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 3)
    (fun t => pow_ne_zero 3 (ne_of_gt (by positivity : 0 < 1 + t ^ 2)))

theorem integrable_spatialRicciWeight : Integrable spatialRicciWeight := by
  refine integrable_inverseSquareWeight.mono' continuous_spatialRicciWeight.aestronglyMeasurable ?_
  filter_upwards [] with t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (spatialRicciWeight_nonneg t)] using
    spatialRicciWeight_le_inverseSquare t

theorem rationalCompensator_norm_le_cauchy (t : ℝ) :
    ‖rationalCompensator t‖ ≤ (1 + t ^ 2)⁻¹ := by
  have hA : 0 < 1 + t ^ 2 := by positivity
  have ht : |t| ≤ 1 + t ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  calc
    _ = |t| / (1 + t ^ 2) ^ 2 := by
      simp only [rationalCompensator, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg (1 + t ^ 2))]
    _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right ht (sq_nonneg _)
    _ = _ := by field_simp [hA.ne']

theorem integrable_rationalCompensator : Integrable rationalCompensator := by
  have hc : Continuous rationalCompensator := continuous_id.div
    ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun t => pow_ne_zero 2 (ne_of_gt (by positivity : 0 < 1 + t ^ 2)))
  exact integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
    (Eventually.of_forall rationalCompensator_norm_le_cauchy)

theorem inverseSquare_integral_eq_four_spatial :
    (∫ t, inverseSquareWeight t) = 4 * ∫ t, spatialRicciWeight t := by
  have hd : ∀ t, HasDerivAt rationalCompensator
      (inverseSquareWeight t - 4 * spatialRicciWeight t) t := by
    intro t
    convert hasDerivAt_rational_compensator t using 1 <;>
      first | rfl | (dsimp [inverseSquareWeight, spatialRicciWeight]; ring)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (integrable_inverseSquareWeight.sub (integrable_spatialRicciWeight.const_mul 4))
    integrable_rationalCompensator
  rw [integral_sub integrable_inverseSquareWeight
    (integrable_spatialRicciWeight.const_mul 4), integral_const_mul] at hz
  linarith

theorem inverseSquare_integral_pos : 0 < ∫ t, inverseSquareWeight t := by
  rw [integral_pos_iff_support_of_nonneg inverseSquareWeight_nonneg integrable_inverseSquareWeight]
  have hsup : Function.support inverseSquareWeight = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (inverseSquareWeight_pos t).ne'
  rw [hsup]
  simp

theorem rTL_eq_weights (p t : ℝ) :
    rTL p t = -3 * inverseSquareWeight t + (4 * p ^ 2) * spatialRicciWeight t := by
  unfold rTL inverseSquareWeight spatialRicciWeight
  field_simp [ne_of_gt (by positivity : 0 < 1 + t ^ 2)]

theorem continuous_rTL (p : ℝ) : Continuous (rTL p) := by
  have heq : rTL p = fun t => -3 * inverseSquareWeight t +
      (4 * p ^ 2) * spatialRicciWeight t := funext (rTL_eq_weights p)
  rw [heq]
  exact (continuous_inverseSquareWeight.const_mul (-3)).add
    (continuous_spatialRicciWeight.const_mul (4 * p ^ 2))

theorem integrable_rTL (p : ℝ) : Integrable (rTL p) := by
  have heq : rTL p = fun t => -3 * inverseSquareWeight t +
      (4 * p ^ 2) * spatialRicciWeight t := funext (rTL_eq_weights p)
  rw [heq]
  exact (integrable_inverseSquareWeight.const_mul (-3)).add
    (integrable_spatialRicciWeight.const_mul (4 * p ^ 2))

theorem continuous_timelikeDensity (p : ℝ) : Continuous (timelikeAffineDensity p) := by
  unfold timelikeAffineDensity
  have hA : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  exact hA.sqrt.div (hA.add continuous_const).sqrt
    (fun t => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2 + p ^ 2)).ne')

theorem integrable_unitRicciDensity (p : ℝ) : Integrable (unitRicciDensity p) := by
  refine (integrable_rTL p).norm.mono'
    ((continuous_rTL p).mul (continuous_timelikeDensity p)).aestronglyMeasurable ?_
  filter_upwards [] with t
  change ‖rTL p t * timelikeAffineDensity p t‖ ≤ ‖rTL p t‖
  rw [norm_mul, Real.norm_of_nonneg (timelikeDensity_pos p t).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (timelikeDensity_le_one p t)

theorem unitRicciDensity_integral_lower (p : ℝ) :
    (p ^ 2 / Real.sqrt (1 + p ^ 2) - 3) * (∫ t, inverseSquareWeight t) ≤
      ∫ t, unitRicciDensity p t := by
  have hbound : ∀ t,
      -3 * inverseSquareWeight t +
        (4 * p ^ 2 / Real.sqrt (1 + p ^ 2)) * spatialRicciWeight t ≤
          unitRicciDensity p t := by
    intro t
    convert rTL_density_lower p t using 1 <;>
      first | rfl | (dsimp [inverseSquareWeight, spatialRicciWeight]
                     simp only [div_eq_mul_inv, inv_pow]
                     ring)
  have hmono := integral_mono
    ((integrable_inverseSquareWeight.const_mul (-3)).add
      (integrable_spatialRicciWeight.const_mul (4 * p ^ 2 / Real.sqrt (1 + p ^ 2))))
    (integrable_unitRicciDensity p) hbound
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_inverseSquareWeight.const_mul (-3))
    (integrable_spatialRicciWeight.const_mul (4 * p ^ 2 / Real.sqrt (1 + p ^ 2))),
    integral_const_mul, integral_const_mul] at hmono
  calc
    _ = -3 * (∫ t, inverseSquareWeight t) +
        (4 * p ^ 2 / Real.sqrt (1 + p ^ 2)) * (∫ t, spatialRicciWeight t) := by
      rw [inverseSquare_integral_eq_four_spatial]
      ring
    _ ≤ _ := hmono

theorem unitRicciDensity_integral_pos {p : ℝ} (hp : 16 < p ^ 2) :
    0 < ∫ t, unitRicciDensity p t :=
  lt_of_lt_of_le (mul_pos (momentum_coefficient_pos hp) inverseSquare_integral_pos)
    (unitRicciDensity_integral_lower p)

end SingularityLab.Geometry.BounceWindow
