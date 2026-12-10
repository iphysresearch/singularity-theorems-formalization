import SingularityLab.Geometry.C2ScreenLiftLinear
import SingularityLab.Geometry.C2ScreenRepresentative
import SingularityLab.Geometry.BrinkmannWavePulseConjugate
import SingularityLab.MatrixODE.TidalSixIndependence

/-! Actual six-dimensional physical trial spaces on the proved pulse line,
including arbitrary varying tangent representatives. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Matrix MatrixODE
namespace BrinkmannWave
open Minkowski (E4)

noncomputable def rotatingPulse_physicalSixTests (i : TidalSix) : ℝ → E4 :=
  c2ScreenLift axisScreen (rotatingSixTests i)

theorem rotatingPulse_physicalSixTests_linearIndependent :
    LinearIndependent ℝ rotatingPulse_physicalSixTests := by
  have hF := c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi))
  exact LorentzSpacetimeC2.c2ScreenLift_linearIndependent
    (S := rotatingPulseSpacetime.toC2) (γ := axisCurve)
    (fun t i j => hF.orthonormal t (mem_univ t) i j) rotatingSixTests_linearIndependent

theorem rotatingPulse_physicalSixTests_finrank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range rotatingPulse_physicalSixTests)) = 6 := by
  simpa only [tidalSix_card] using finrank_span_eq_card rotatingPulse_physicalSixTests_linearIndependent

noncomputable def rotatingPulse_representativeSixTests (η : Fin 2 → ℝ → ℝ)
    (i : TidalSix) : ℝ → E4 :=
  c2ScreenLift (fun j s => axisScreen j s + η j s • vel axisCurve s) (rotatingSixTests i)

theorem rotatingPulse_representativeSixTests_linearIndependent (η : Fin 2 → ℝ → ℝ) :
    LinearIndependent ℝ (rotatingPulse_representativeSixTests η) := by
  have hF := c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi))
  exact LorentzSpacetimeC2.c2ScreenLift_linearIndependent
    (S := rotatingPulseSpacetime.toC2) (γ := axisCurve)
    (fun t i j => LorentzSpacetimeC2.c2ScreenRepresentative_orthonormal hF η (mem_univ t) i j)
    rotatingSixTests_linearIndependent

theorem rotatingPulse_representativeSixTests_finrank (η : Fin 2 → ℝ → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (rotatingPulse_representativeSixTests η))) = 6 := by
  simpa only [tidalSix_card] using
    finrank_span_eq_card (rotatingPulse_representativeSixTests_linearIndependent η)

theorem rotatingPulse_representative_negative_index (η : Fin 2 → ℝ → ℝ)
    (hη : ∀ i t, DifferentiableAt ℝ (η i) t) :
    rotatingPulseSpacetime.toC2.indexForm axisCurve
      (c2ScreenLift (fun i s => axisScreen i s + η i s • vel axisCurve s)
        (finiteTestField rotatingSixTests rotatingSixCoefficients))
      (-1) (200 * Real.pi + 1) < 0 := by
  have he := LorentzSpacetimeC2.c2_tidalSixMatrix_physical_representative_index
    (S := rotatingPulseSpacetime.toC2)
    (c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi))) η
    (by linarith [Real.pi_gt_three] : (-1 : ℝ) < 200 * Real.pi + 1) (subset_univ _)
    (fun i t _ => hη i t) (tidalUnitRampCutoff_contDiff (200 * Real.pi))
    (2 * (200 * Real.pi + 2)) rotatingSixCoefficients
  change rotatingPulseSpacetime.toC2.indexForm axisCurve
    (c2ScreenLift (fun i s => axisScreen i s + η i s • vel axisCurve s)
      (finiteTestField (tidalSixBasis (tidalUnitRampCutoff (200 * Real.pi))
        (-1) (200 * Real.pi + 1) (2 * (200 * Real.pi + 2))) rotatingSixCoefficients))
    (-1) (200 * Real.pi + 1) < 0
  rw [← he]
  exact rotatingPulse_axis_negativeMatrix

theorem rotatingPulse_representative_trial_endpoints (η : Fin 2 → ℝ → ℝ) :
    c2ScreenLift (fun i s => axisScreen i s + η i s • vel axisCurve s)
        (finiteTestField rotatingSixTests rotatingSixCoefficients) (-1) = 0 ∧
      c2ScreenLift (fun i s => axisScreen i s + η i s • vel axisCurve s)
        (finiteTestField rotatingSixTests rotatingSixCoefficients) (200 * Real.pi + 1) = 0 := by
  have ha : finiteTestField rotatingSixTests rotatingSixCoefficients (-1) = 0 :=
    finiteTestField_zero (fun i => tidalSixBasis_left
      (tidalUnitRampCutoff_zero (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) i) _
  have hb : finiteTestField rotatingSixTests rotatingSixCoefficients (200 * Real.pi + 1) = 0 :=
    finiteTestField_zero (fun i => tidalSixBasis_right
      (tidalUnitRampCutoff_one (200 * Real.pi))
      (by linarith [Real.pi_gt_three] : (-1 : ℝ) < 200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) i) _
  exact ⟨LorentzSpacetimeC2.c2ScreenLift_representative_zero η ha,
    LorentzSpacetimeC2.c2ScreenLift_representative_zero η hb⟩

end BrinkmannWave
end SingularityLab.Geometry
