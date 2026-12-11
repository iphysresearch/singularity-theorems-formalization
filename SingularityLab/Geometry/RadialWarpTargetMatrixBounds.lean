import SingularityLab.Geometry.RadialWarpControlProfile
import SingularityLab.MatrixODE.RotatingSixCertificate
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open MatrixODE Matrix Set MeasureTheory intervalIntegral

noncomputable def targetTrial (s : ℝ) : Fin 2 → ℝ := rotatingCutoffTrial pulseLength (s - 10)
noncomputable def targetTrialPrime (s : ℝ) : Fin 2 → ℝ := rotatingCutoffTrialPrime pulseLength (s - 10)

theorem rotatingTrial_dotSelf (t : ℝ) :
    rotatingTrial t ⬝ᵥ rotatingTrial t = 17/16 + Real.cos (2*t)/2 := by
  simp [rotatingTrial, dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq (2*t)]

theorem rotatingCutoffTrial_dotSelf_le (L t : ℝ) :
    rotatingCutoffTrial L t ⬝ᵥ rotatingCutoffTrial L t ≤ 2 := by
  have hx := tidalRampCutoff_bounds L t
  have hxs : tidalRampCutoff L t ^ 2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have hv0 : 0 ≤ 17/16 + Real.cos (2*t)/2 := by linarith [Real.neg_one_le_cos (2*t)]
  have hv1 : 17/16 + Real.cos (2*t)/2 ≤ 2 := by linarith [Real.cos_le_one (2*t)]
  have hm := mul_le_mul_of_nonneg_right hxs hv0
  simp only [rotatingCutoffTrial, smul_dotProduct, dotProduct_smul, smul_eq_mul, rotatingTrial_dotSelf]
  nlinarith [hm,hv1]

theorem r0_le_on_shifted_window {s : ℝ} (hs : 9 ≤ s) : r0 s ≤ 1/672400 := by
  have hsq : (81:ℝ) ≤ s^2 := by nlinarith [sq_nonneg (s - 9)]
  have hd : (672400:ℝ) ≤ 100*(1+s^2)^2 := by
    nlinarith [sq_nonneg (s^2-81)]
  unfold r0
  apply (div_le_div_iff₀ (r0_denominator_pos s) (by norm_num : (0:ℝ)<672400)).2
  simpa only [one_mul] using hd

theorem targetTrial_cost_le {s : ℝ} (hs : 9 ≤ s) :
    r0 s * (targetTrial s ⬝ᵥ targetTrial s) ≤ 2/672400 := by
  have hn := rotatingCutoffTrial_dotSelf_le pulseLength (s-10)
  have hr := r0_le_on_shifted_window hs
  have h1 := mul_le_mul_of_nonneg_left hn (r0_pos s).le
  have h2 := mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ)≤2)
  change r0 s * (rotatingCutoffTrial pulseLength (s-10) ⬝ᵥ
    rotatingCutoffTrial pulseLength (s-10)) ≤ _
  nlinarith [h1,h2]

theorem indexIntegrand_sub_smul_one {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (W P : Fin d → ℝ) (r : ℝ) :
    indexIntegrand (K-r•1) W P = indexIntegrand K W P + r*(W ⬝ᵥ W) := by
  simp only [indexIntegrand, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

theorem indexForm_shift {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (W P : ℝ → Fin d → ℝ) (a b shift : ℝ) :
    indexForm (fun s => K (s - shift)) (fun s => W (s - shift)) (fun s => P (s - shift)) a b =
      indexForm K W P (a - shift) (b - shift) := by
  unfold indexForm
  exact integral_comp_sub_right (f := fun s => indexIntegrand (K s) (W s) (P s)) shift

theorem shifted_window_length_lt : pulseLength+11-9 < 802 := by
  unfold pulseLength
  nlinarith [Real.pi_lt_four]

/-- This explicit perturbation budget is strictly below a quarter. -/
theorem perturbation_budget_lt : (1604:ℝ)/672400 < 1/4 := by norm_num

end SingularityLab.Geometry.RadialWarp.ControlProfile
