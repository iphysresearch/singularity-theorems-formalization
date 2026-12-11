import SingularityLab.Geometry.BrinkmannWaveAxis
import SingularityLab.Geometry.C2TidalScreenLift
import SingularityLab.MatrixODE.RotatingPulseIndex

/-!
The finite pulse is realized on its actual complete central null geodesic.
Its actual Ricci integral, actual six-matrix and actual Jacobi conjugate
points are identified in the same smooth spacetime and its C² lowering.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open Set Matrix MatrixODE MeasureTheory
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

theorem c2_axis_nullFrame
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    (anisotropicSpacetime K hK).toC2.IsNullFrameAlong axisCurve
      (fun _ => ev 1) axisScreen univ :=
  ((anisotropicSpacetime K hK).toC2_nullFrame_iff axisCurve (fun _ => ev 1) axisScreen univ).2
    (axis_nullFrame hK)
theorem c2_axis_tidalA
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (hS : ∀ t, (K t).transpose = K t) (t : ℝ) :
    (anisotropicSpacetime K hK).toC2.tidalA axisCurve axisScreen t = K t :=
  axis_tidalA hK hS t

theorem rotatingPulse_axis_ricA (t : ℝ) :
    rotatingPulseSpacetime.toC2.ricA axisCurve t = (rotatingPulseK (200 * Real.pi) t).trace :=
  axis_ricA (rotatingPulseK_contDiff (200 * Real.pi)) t

theorem rotatingPulse_axis_ricci_integrable :
    Integrable (rotatingPulseSpacetime.toC2.ricA axisCurve) := by
  have he : rotatingPulseSpacetime.toC2.ricA axisCurve =
      fun t => (rotatingPulseK (200 * Real.pi) t).trace := funext rotatingPulse_axis_ricA
  rw [he]
  exact rotatingPulse_trace_integrable _
theorem rotatingPulse_axis_ricci_total_neg :
    (∫ t : ℝ, rotatingPulseSpacetime.toC2.ricA axisCurve t) < 0 := by
  simp_rw [rotatingPulse_axis_ricA]
  exact rotatingPulse_trace_total_neg (by positivity)

theorem rotatingPulse_axis_tidalA (t : ℝ) :
    rotatingPulseSpacetime.toC2.tidalA axisCurve axisScreen t = rotatingPulseK (200 * Real.pi) t :=
  c2_axis_tidalA (rotatingPulseK_contDiff (200 * Real.pi)) (rotatingPulseK_symm (200 * Real.pi)) t

theorem rotatingPulse_axis_negativeMatrix :
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix
      (rotatingPulseSpacetime.toC2.tidalA axisCurve axisScreen)
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) *ᵥ rotatingSixCoefficients) < 0 := by
  have he : rotatingPulseSpacetime.toC2.tidalA axisCurve axisScreen =
      rotatingPulseK (200 * Real.pi) := funext rotatingPulse_axis_tidalA
  rw [he]
  exact rotatingPulseSixMatrix_negative

/-- The actual Jacobi conjugate pair is constructed by the GENERAL matrix
criterion, not by solving this example's Jacobi equation in advance. -/
theorem rotatingPulse_axis_conjugate :
    ∃ t ∈ Ioc (-1 : ℝ) (200 * Real.pi + 1),
      rotatingPulseSpacetime.toC2.IsConjugateAlong axisCurve univ (-1) t := by
  apply LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg Minkowski.finrank_E4
    (c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi)))
    (by linarith [Real.pi_gt_three]) (subset_univ _)
    (tidalUnitRampCutoff_contDiff (200 * Real.pi))
    (tidalUnitRampCutoff_zero (200 * Real.pi)) (tidalUnitRampCutoff_one (200 * Real.pi))
    (2 * (200 * Real.pi + 2))
  exact ⟨rotatingSixCoefficients, rotatingPulse_axis_negativeMatrix⟩

/-- Pointwise equality with the ACTUAL physical index density of a scalar
fixed screen direction. Integrability and the whole-line sign follow below. -/
theorem rotatingPulse_axis_fixed_density (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    rotatingPulseSpacetime.toC2.indexDensity axisCurve
      (c2ScreenLift axisScreen (fun s => f s • e)) t =
      indexIntegrand (rotatingPulseK (200 * Real.pi) t) (f t • e) (deriv f t • e) := by
  have hd : HasVDerivAt (fun s => f s • e) (deriv f t • e) t := fun i => by
    simpa using ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const (e i)
  have h := LorentzSpacetimeC2.c2ScreenLift_indexDensity
    (S := rotatingPulseSpacetime.toC2) (w := fun s => f s • e)
    (w' := fun s => deriv f s • e)
    (c2_axis_nullFrame (rotatingPulseK_contDiff (200 * Real.pi))) (mem_univ t) hd
  rw [rotatingPulse_axis_tidalA] at h
  exact h

theorem rotatingPulse_axis_fixed_fullLine {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (rotatingPulseSpacetime.toC2.indexDensity axisCurve
      (c2ScreenLift axisScreen (fun s => f s • e))) ∧
    0 ≤ ∫ t : ℝ, rotatingPulseSpacetime.toC2.indexDensity axisCurve
      (c2ScreenLift axisScreen (fun s => f s • e)) t := by
  have heq : rotatingPulseSpacetime.toC2.indexDensity axisCurve
      (c2ScreenLift axisScreen (fun s => f s • e)) =
      fun t => indexIntegrand (rotatingPulseK (200 * Real.pi) t) (f t • e) (deriv f t • e) :=
    funext (rotatingPulse_axis_fixed_density e hf)
  rw [heq]
  exact ⟨rotatingPulse_fixed_integrable _ e hf hcf, rotatingPulse_fixed_fullLine_nonneg _ he hf hcf⟩

end SingularityLab.Geometry.BrinkmannWave
