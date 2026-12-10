import SingularityLab.Geometry.BrinkmannWaveParallelIndex
import SingularityLab.Geometry.BrinkmannWaveNonGeneric

/-!
Closed public consumers for the actual rotating and finite-pulse metrics.
All pulse properties use the same spacetime, the same complete central
null curve and the same physical parallel screen. This is a control example,
proved nongeneric; it is not the global H-and-N witness requested in G2.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open Set Matrix MatrixODE MeasureTheory
open Minkowski (E4 ev)

theorem rotatingProfile_components_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => rotatingK t i j) := by
  fin_cases i <;> fin_cases j <;> simp [rotatingK, rotatingD] <;> fun_prop
noncomputable def rotatingProfileSpacetime : LorentzSpacetime E4 E4 :=
  anisotropicSpacetime rotatingK rotatingProfile_components_contDiff

theorem rotatingProfile_axis_tidalA (t : ℝ) :
    rotatingProfileSpacetime.toC2.tidalA axisCurve axisScreen t = rotatingK t :=
  c2_axis_tidalA rotatingProfile_components_contDiff rotatingK_symm t
theorem rotatingProfile_axis_ricA (t : ℝ) :
    rotatingProfileSpacetime.toC2.ricA axisCurve t = -(2 / 5 : ℝ) := by
  change (anisotropicSpacetime rotatingK rotatingProfile_components_contDiff).ricA axisCurve t = _
  rw [axis_ricA rotatingProfile_components_contDiff, rotatingK_trace]
  norm_num

theorem rotatingProfile_axis_conjugate :
    ∃ t ∈ Ioc (-1 : ℝ) (200 * Real.pi + 1),
      rotatingProfileSpacetime.toC2.IsConjugateAlong axisCurve univ (-1) t := by
  apply LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg Minkowski.finrank_E4
    (c2_axis_nullFrame rotatingProfile_components_contDiff)
    (by linarith [Real.pi_gt_three]) (subset_univ _)
    (tidalUnitRampCutoff_contDiff (200 * Real.pi))
    (tidalUnitRampCutoff_zero (200 * Real.pi)) (tidalUnitRampCutoff_one (200 * Real.pi))
    (2 * (200 * Real.pi + 2))
  have he : (anisotropicSpacetime rotatingK rotatingProfile_components_contDiff).toC2.tidalA
      axisCurve axisScreen = rotatingK := funext rotatingProfile_axis_tidalA
  refine ⟨rotatingSixCoefficients, ?_⟩
  rw [he]
  exact rotatingSixMatrix_negative

/-- The periodic mean is the actual PHYSICAL index of the prescribed
untruncated vector field. Its endpoints are not asserted to vanish. -/
theorem rotatingProfile_physical_whole_periods (n : ℕ) :
    rotatingProfileSpacetime.toC2.indexForm axisCurve
      (c2ScreenLift axisScreen rotatingTrial) 0 ((n : ℝ) * Real.pi) =
        -(3 / 80 : ℝ) * ((n : ℝ) * Real.pi) := by
  have he := LorentzSpacetimeC2.c2ScreenLift_indexForm
    (S := rotatingProfileSpacetime.toC2) (w := rotatingTrial) (w' := rotatingTrialPrime)
    (c2_axis_nullFrame rotatingProfile_components_contDiff) (by positivity : 0 ≤ (n : ℝ) * Real.pi)
    (subset_univ _) (fun t _ => rotatingTrial_hasDerivAt t)
  have hK : rotatingProfileSpacetime.toC2.tidalA axisCurve axisScreen = rotatingK :=
    funext rotatingProfile_axis_tidalA
  rw [hK] at he
  rw [he]
  exact rotatingTrial_whole_periods n

theorem rotatingProfile_physical_period_average {n : ℕ} (hn : 0 < n) :
    rotatingProfileSpacetime.toC2.indexForm axisCurve
      (c2ScreenLift axisScreen rotatingTrial) 0 ((n : ℝ) * Real.pi) /
        ((n : ℝ) * Real.pi) = -(3 / 80 : ℝ) := by
  rw [rotatingProfile_physical_whole_periods]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero)

/-- The universal normal-field test family is actually nonempty. -/
theorem rotatingPulse_parallel_unit_normal_nonempty :
    ∃ V : ℝ → E4, rotatingPulseSpacetime.toC2.IsParallelAlong axisCurve V univ ∧
      (∀ t, rotatingPulseSpacetime.toC2.gA axisCurve (vel axisCurve) V t = 0) ∧
      ∀ t, rotatingPulseSpacetime.toC2.gA axisCurve V V t = 1 := by
  have hF := c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi))
  refine ⟨axisScreen 0, hF.parallel 0, fun t => hF.perp_k t (mem_univ t) 0, ?_⟩
  intro t
  convert hF.orthonormal t (mem_univ t) 0 0 using 1 <;> first | rfl | simp

theorem rotatingPulse_actual_negative_index :
    rotatingPulseSpacetime.toC2.indexForm axisCurve
      (c2ScreenLift axisScreen (finiteTestField
        (tidalSixBasis (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
          (2 * (200 * Real.pi + 2))) rotatingSixCoefficients))
      (-1) (200 * Real.pi + 1) < 0 := by
  have he := LorentzSpacetimeC2.c2_tidalSixMatrix_physical_index
    (S := rotatingPulseSpacetime.toC2)
    (c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi)))
    (by linarith [Real.pi_gt_three] : (-1 : ℝ) < 200 * Real.pi + 1) (subset_univ _)
    (tidalUnitRampCutoff_contDiff (200 * Real.pi)) (2 * (200 * Real.pi + 2)) rotatingSixCoefficients
  rw [← he]
  exact rotatingPulse_axis_negativeMatrix

/-- A complete actual null line, negative L¹ Ricci, all parallel unit
fixed-direction tests nonnegative, explicit negative SIX matrix, actual
conjugate points, and the precise global-genericity failure, on this SAME S.
There are no external witness or conclusion-provider arguments. -/
theorem rotatingPulse_actual_null_control :
    rotatingPulseSpacetime.IsMaximalSpacetimeGeodesic axisCurve univ ∧
    (∀ t, rotatingPulseSpacetime.CCone (axisCurve t) (vel axisCurve t) ∧
      rotatingPulseSpacetime.gA axisCurve (vel axisCurve) (vel axisCurve) t = 0) ∧
    Integrable (rotatingPulseSpacetime.toC2.ricA axisCurve) ∧
    (∫ t : ℝ, rotatingPulseSpacetime.toC2.ricA axisCurve t) < 0 ∧
    (∀ (V : ℝ → E4), rotatingPulseSpacetime.toC2.IsParallelAlong axisCurve V univ →
      (∀ t, rotatingPulseSpacetime.toC2.gA axisCurve (vel axisCurve) V t = 0) →
      (∀ t, rotatingPulseSpacetime.toC2.gA axisCurve V V t = 1) →
      ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      Integrable (rotatingPulseSpacetime.toC2.indexDensity axisCurve (fun s => f s • V s)) ∧
      0 ≤ ∫ t : ℝ, rotatingPulseSpacetime.toC2.indexDensity axisCurve (fun s => f s • V s) t) ∧
    (rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix
      (rotatingPulseSpacetime.toC2.tidalA axisCurve axisScreen)
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) *ᵥ rotatingSixCoefficients) < 0) ∧
    (∃ t ∈ Ioc (-1 : ℝ) (200 * Real.pi + 1),
      rotatingPulseSpacetime.toC2.IsConjugateAlong axisCurve univ (-1) t) ∧
    ¬ rotatingPulseSpacetime.CausalGeneric := by
  refine ⟨isMaximal_axisCurve (rotatingPulseK_contDiff (200 * Real.pi)),
    axis_future_null (rotatingPulseK_contDiff (200 * Real.pi)),
    rotatingPulse_axis_ricci_integrable, rotatingPulse_axis_ricci_total_neg,
    ?_, rotatingPulse_axis_negativeMatrix, rotatingPulse_axis_conjugate, rotatingPulse_not_causalGeneric⟩
  intro V hV hp hu f hf hcf
  exact rotatingPulse_axis_all_parallel_fixed_nonneg hV hp hu hf hcf

end SingularityLab.Geometry.BrinkmannWave
