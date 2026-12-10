import SingularityLab.Geometry.RadialWarpTargetMatrixBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open MatrixODE Matrix Set MeasureTheory intervalIntegral

noncomputable def targetTrialCost (s : ℝ) : ℝ := r0 s * (targetTrial s ⬝ᵥ targetTrial s)

theorem targetTrial_continuous : Continuous targetTrial :=
  (rotatingCutoffTrial_contDiff pulseLength).continuous.comp (continuous_id.sub continuous_const)
theorem targetTrialPrime_continuous : Continuous targetTrialPrime :=
  (rotatingCutoffTrialPrime_continuous pulseLength).comp (continuous_id.sub continuous_const)
theorem targetTrialCost_continuous : Continuous targetTrialCost :=
  r0_contDiff.continuous.mul (targetTrial_continuous.dotProduct targetTrial_continuous)

theorem targetTrial_density_on_window {s : ℝ} (hs : s ∈ Icc 9 (pulseLength+11)) :
    indexIntegrand (targetK s) (targetTrial s) (targetTrialPrime s) =
      indexIntegrand (rotatingK (s-10)) (targetTrial s) (targetTrialPrime s) + targetTrialCost s := by
  have hp : rotatingPulseK pulseLength (s-10) = rotatingK (s-10) :=
    rotatingPulseK_plateau ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold targetK
  rw [indexIntegrand_sub_smul_one, hp]
  rfl

theorem targetTrial_index_decompose :
    indexForm targetK targetTrial targetTrialPrime 9 (pulseLength+11) =
      indexForm rotatingK (rotatingCutoffTrial pulseLength) (rotatingCutoffTrialPrime pulseLength)
        (-1) (pulseLength+1) + ∫ s in (9:ℝ)..(pulseLength+11), targetTrialCost s := by
  let q : ℝ → ℝ := fun u => indexIntegrand (rotatingK u)
    (rotatingCutoffTrial pulseLength u) (rotatingCutoffTrialPrime pulseLength u)
  have hk : Continuous rotatingK := by unfold rotatingK rotatingD; fun_prop
  have hw := (rotatingCutoffTrial_contDiff pulseLength).continuous
  have hp := rotatingCutoffTrialPrime_continuous pulseLength
  have hq : Continuous q := (hp.dotProduct hp).sub ((hk.matrix_mulVec hw).dotProduct hw)
  have hshift := hq.comp (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => (10:ℝ))))
  have hab : (9:ℝ) ≤ pulseLength+11 := by unfold pulseLength; nlinarith [Real.pi_pos]
  have hqshift : (∫ s in (9:ℝ)..(pulseLength+11), q (s-10)) =
      indexForm rotatingK (rotatingCutoffTrial pulseLength) (rotatingCutoffTrialPrime pulseLength)
        (-1) (pulseLength+1) := by
    simpa only [q, indexForm, show (9:ℝ)-10 = -1 by norm_num,
      show pulseLength+11-10 = pulseLength+1 by ring] using
      (integral_comp_sub_right (f := q) (a := (9:ℝ)) (b := pulseLength+11) (10:ℝ))
  calc
    _ = ∫ s in (9:ℝ)..(pulseLength+11), q (s-10)+targetTrialCost s := by
      apply integral_congr
      intro s hs
      have hm : s ∈ Icc 9 (pulseLength+11) := by rwa [uIcc_of_le hab] at hs
      exact targetTrial_density_on_window hm
    _ = (∫ s in (9:ℝ)..(pulseLength+11), q (s-10)) +
        ∫ s in (9:ℝ)..(pulseLength+11), targetTrialCost s :=
      integral_add (hshift.intervalIntegrable (μ := volume) _ _)
        (targetTrialCost_continuous.intervalIntegrable (μ := volume) _ _)
    _ = _ := by rw [hqshift]

theorem targetTrial_cost_integral_le :
    (∫ s in (9:ℝ)..(pulseLength+11), targetTrialCost s) ≤ 1604/672400 := by
  have hab : (9:ℝ) ≤ pulseLength+11 := by unfold pulseLength; nlinarith [Real.pi_pos]
  have hm := integral_mono_on hab
    (targetTrialCost_continuous.intervalIntegrable (μ := volume) (9:ℝ) (pulseLength+11))
    intervalIntegrable_const (fun s hs => targetTrial_cost_le hs.1)
  have hb : (∫ s in (9:ℝ)..(pulseLength+11), (2/672400:ℝ)) ≤ 1604/672400 := by
    rw [intervalIntegral.integral_const]
    change (pulseLength+11-9)*(2/672400) ≤ 1604/672400
    nlinarith [shifted_window_length_lt]
  exact hm.trans hb

/-- The same prescribed shifted field retains a strict negative half-unit margin. -/
theorem targetTrial_index_margin :
    indexForm targetK targetTrial targetTrialPrime 9 (pulseLength+11) < -1/2 := by
  have hold : indexForm rotatingK (rotatingCutoffTrial pulseLength)
      (rotatingCutoffTrialPrime pulseLength) (-1) (pulseLength+1) < -3/4 := by
    simpa only [pulseLength] using rotatingCutoffTrial_index_margin
  rw [targetTrial_index_decompose]
  have hc := targetTrial_cost_integral_le
  have hb := perturbation_budget_lt
  linarith

theorem shiftedUnitParameter (s : ℝ) :
    tidalUnitParameter 9 (pulseLength+11) s =
      tidalUnitParameter (-1) (pulseLength+1) (s-10) := by
  unfold tidalUnitParameter
  congr 1 <;> ring

theorem targetSixTrial_eq (s : ℝ) :
    finiteTestField (tidalSixBasis (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11)
      (2*(pulseLength+2))) rotatingSixCoefficients s = targetTrial s := by
  have hL : 0 ≤ pulseLength := by unfold pulseLength; positivity
  change _ = rotatingCutoffTrial pulseLength (s-10)
  rw [← rotatingSixTrial_eq hL (s-10)]
  simp only [finiteTestField, tidalSixBasis, shiftedUnitParameter]

theorem targetSixTrialPrime_eq (s : ℝ) :
    finiteTestField (tidalSixBasisPrime (tidalUnitRampCutoff pulseLength)
      (deriv (tidalUnitRampCutoff pulseLength)) 9 (pulseLength+11) (2*(pulseLength+2)))
        rotatingSixCoefficients s = targetTrialPrime s := by
  have hL : 0 ≤ pulseLength := by unfold pulseLength; positivity
  have hd : pulseLength+11-9 = pulseLength+1-(-1) := by ring
  change _ = rotatingCutoffTrialPrime pulseLength (s-10)
  rw [← rotatingSixTrialPrime_eq hL (s-10)]
  simp only [finiteTestField, tidalSixBasisPrime, shiftedUnitParameter, hd]

/-- Actual finite integral matrix, with exactly the old six coefficients. -/
theorem targetSixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix targetK (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ rotatingSixCoefficients) < 0 := by
  have hk : Continuous targetK := continuous_pi fun i => continuous_pi fun j =>
    (targetK_contDiff i j).continuous
  rw [tidalSixMatrix_quadratic (tidalUnitRampCutoff_contDiff pulseLength)
    hk.continuousOn (2*(pulseLength+2)) rotatingSixCoefficients]
  have hw : finiteTestField (tidalSixBasis (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2))) rotatingSixCoefficients = targetTrial :=
    funext targetSixTrial_eq
  have hp : finiteTestField (tidalSixBasisPrime (tidalUnitRampCutoff pulseLength)
      (deriv (tidalUnitRampCutoff pulseLength)) 9 (pulseLength+11) (2*(pulseLength+2)))
        rotatingSixCoefficients = targetTrialPrime := funext targetSixTrialPrime_eq
  rw [hw,hp]
  exact lt_trans targetTrial_index_margin (by norm_num)

theorem targetSixMatrix_certificate : rotatingSixCoefficients ≠ 0 ∧
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix targetK (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ rotatingSixCoefficients) < 0 :=
  ⟨rotatingSixCoefficients_ne_zero, targetSixMatrix_negative⟩

end SingularityLab.Geometry.RadialWarp.ControlProfile
