import SingularityLab.Geometry.BounceWindowCircleClocks

/-!
# Pointwise bounds for the actual unit affine Ricci density

These are scalar consequences of explicit formulas, not a provider for actual curvature.
The actual Ricci identification and actual geodesic momentum are already proved separately.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology MeasureTheory

theorem timelikeDensity_pos (p t : ℝ) : 0 < timelikeAffineDensity p t := by
  unfold timelikeAffineDensity
  positivity

theorem timelikeDensity_le_one (p t : ℝ) : timelikeAffineDensity p t ≤ 1 := by
  have hD : 0 < Real.sqrt (1 + t ^ 2 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold timelikeAffineDensity
  apply (div_le_iff₀ hD).mpr
  simpa only [one_mul] using
    Real.sqrt_le_sqrt (show 1 + t ^ 2 ≤ 1 + t ^ 2 + p ^ 2 by nlinarith [sq_nonneg p])

/-- Uniform in all real p and all cosmic times, with no positivity hypothesis on p. -/
theorem timelikeDensity_scaled_lower (p t : ℝ) :
    1 ≤ Real.sqrt (1 + p ^ 2) * timelikeAffineDensity p t := by
  have hD : 0 < Real.sqrt (1 + t ^ 2 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcomp : Real.sqrt (1 + t ^ 2 + p ^ 2) ≤
      Real.sqrt (1 + p ^ 2) * Real.sqrt (1 + t ^ 2) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg t)]
  unfold timelikeAffineDensity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hD).mpr
  simpa only [one_mul] using hcomp

theorem timelikeDensity_lower (p t : ℝ) :
    1 / Real.sqrt (1 + p ^ 2) ≤ timelikeAffineDensity p t := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + p ^ 2))).mpr
  simpa only [mul_comm] using timelikeDensity_scaled_lower p t

/-- The genuine comparison needed before integrating the actual unit-geodesic profile. -/
theorem rTL_density_lower (p t : ℝ) :
    -3 / (1 + t ^ 2) ^ 2 +
        (4 * p ^ 2 / Real.sqrt (1 + p ^ 2)) * t ^ 2 / (1 + t ^ 2) ^ 3 ≤
      rTL p t * timelikeAffineDensity p t := by
  have hneg : -3 / (1 + t ^ 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hpos : 0 ≤ 4 * p ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3 := by positivity
  have hn := mul_le_mul_of_nonpos_left (timelikeDensity_le_one p t) hneg
  have hp := mul_le_mul_of_nonneg_left (timelikeDensity_lower p t) hpos
  calc
    _ = (-3 / (1 + t ^ 2) ^ 2) * 1 +
        (4 * p ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3) *
          (1 / Real.sqrt (1 + p ^ 2)) := by ring
    _ ≤ (-3 / (1 + t ^ 2) ^ 2) * timelikeAffineDensity p t +
        (4 * p ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3) * timelikeAffineDensity p t :=
      add_le_add hn hp
    _ = rTL p t * timelikeAffineDensity p t := by unfold rTL; ring

theorem momentum_coefficient_pos {p : ℝ} (hp : 16 < p ^ 2) :
    0 < p ^ 2 / Real.sqrt (1 + p ^ 2) - 3 := by
  have hC : 0 < Real.sqrt (1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : (Real.sqrt (1 + p ^ 2)) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hp0 : 0 < p ^ 2 := by linarith
  have hpoly : 9 * (1 + p ^ 2) < (p ^ 2) ^ 2 := by nlinarith
  have hcomp : 3 * Real.sqrt (1 + p ^ 2) < p ^ 2 := by nlinarith
  have hdiv : 3 < p ^ 2 / Real.sqrt (1 + p ^ 2) := (lt_div_iff₀ hC).mpr hcomp
  linarith

/-- A derivative relation sufficient to compare the two rational full-line integrals.
If its function and derivative are shown integrable, no exact π integral is needed. -/
theorem hasDerivAt_rational_compensator (t : ℝ) :
    HasDerivAt (fun u : ℝ => u / (1 + u ^ 2) ^ 2)
      ((1 + t ^ 2)⁻¹ ^ 2 - 4 * t ^ 2 / (1 + t ^ 2) ^ 3) t := by
  have hA : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hd := (hasDerivAt_id t).div
    ((((hasDerivAt_id t).pow 2).const_add 1).pow 2) (pow_ne_zero 2 hA)
  refine hd.congr_deriv ?_
  dsimp only [Pi.pow_apply, id_eq]
  field_simp [hA]
  ring

end SingularityLab.Geometry.BounceWindow
