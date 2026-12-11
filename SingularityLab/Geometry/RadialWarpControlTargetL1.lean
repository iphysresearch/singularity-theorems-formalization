import SingularityLab.Geometry.RadialWarpControlProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open MeasureTheory MatrixODE Set

theorem r0_le_cauchy (s : ℝ) : r0 s ≤ (1 / 100 : ℝ) * (1 + s ^ 2)⁻¹ := by
  have hd : 0 < 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hle : 100 * (1 + s ^ 2) ≤ (100 : ℝ) * (1 + s ^ 2) ^ 2 := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  have h := one_div_le_one_div_of_le (show (0 : ℝ) < 100 * (1 + s ^ 2) by positivity) hle
  change 1 / (100 * (1 + s ^ 2) ^ 2) ≤ _
  calc
    _ ≤ 1 / (100 * (1 + s ^ 2)) := h
    _ = _ := by field_simp [hd.ne']

theorem r0_integrable : Integrable r0 := by
  have hdom := integrable_inv_one_add_sq.const_mul (1 / 100 : ℝ)
  apply hdom.mono' r0_contDiff.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_pos (r0_pos s)]
    exact r0_le_cauchy s

theorem targetK_trace_continuous : Continuous (fun s => (targetK s).trace) := by
  convert (targetK_contDiff 0 0).continuous.add (targetK_contDiff 1 1).continuous using 1
  funext s
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem shiftedPulse_trace_hasCompactSupport :
    HasCompactSupport (fun s => (rotatingPulseK pulseLength (s - 10)).trace) := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (rotatingPulse_trace_hasCompactSupport pulseLength).comp_homeomorph (Homeomorph.addRight (-10 : ℝ))

theorem shiftedPulse_trace_continuous :
    Continuous (fun s => (rotatingPulseK pulseLength (s - 10)).trace) := by
  convert targetK_trace_continuous.add (r0_contDiff.continuous.const_mul 2) using 1
  funext s
  change (rotatingPulseK pulseLength (s - 10)).trace = (targetK s).trace + 2 * r0 s
  rw [targetK_trace]
  ring

theorem targetK_trace_integrable : Integrable (fun s => (targetK s).trace) := by
  have hp : Integrable (fun s => (rotatingPulseK pulseLength (s - 10)).trace) :=
    shiftedPulse_trace_continuous.integrable_of_hasCompactSupport
    shiftedPulse_trace_hasCompactSupport
  have hr := r0_integrable.const_mul 2
  convert hp.sub hr using 1
  funext s
  exact targetK_trace s

theorem targetK_trace_total_neg : (∫ s : ℝ, (targetK s).trace) < 0 := by
  have hi : Integrable (fun s => -(targetK s).trace) := targetK_trace_integrable.neg
  have hc : Continuous (fun s => -(targetK s).trace) := targetK_trace_continuous.neg
  have hp : 0 < ∫ s : ℝ, -(targetK s).trace :=
    integral_pos_of_integrable_nonneg_nonzero hc hi
      (fun s => (neg_pos.mpr (targetK_trace_neg s)).le)
      (ne_of_gt (neg_pos.mpr (targetK_trace_neg 0)))
  rw [integral_neg] at hp
  linarith

end SingularityLab.Geometry.RadialWarp.ControlProfile
