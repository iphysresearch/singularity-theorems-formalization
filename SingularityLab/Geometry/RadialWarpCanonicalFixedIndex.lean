import SingularityLab.Geometry.RadialWarpCanonicalGlobalTidal
import SingularityLab.Geometry.C2TidalScreenLift
import SingularityLab.MatrixODE.ShiftedPulseFixedIndex

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix
variable {d : ℕ}
theorem indexIntegrand_sub_scalarId (K : Matrix (Fin d) (Fin d) ℝ)
    (r : ℝ) (v p : Fin d → ℝ) :
    indexIntegrand (K-r • (1 : Matrix (Fin d) (Fin d) ℝ)) v p =
      indexIntegrand K v p + r * (v ⬝ᵥ v) := by
  simp only [indexIntegrand, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring
end SingularityLab.MatrixODE

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Matrix MatrixODE MeasureTheory Filter Topology ControlProfile

private theorem parentCarrierNonempty : Nonempty (OpenMetric.Carrier metric) := ⟨nullLine 0⟩
attribute [local instance] parentCarrierNonempty

/-- Whole-line actual K is continuous from C² geometry and the actual parallel frame. -/
theorem nullLine_tidalA_continuous :
    Continuous (spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower)) := by
  apply continuousOn_univ.mp
  exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    spacetime.toC2.continuousOn_tidalA nullLine_nullFrame.geod
      (fun k t ht => (nullLine_nullFrame.parallel k t ht).1) i j

theorem nullLine_fixed_matrix_fullLine {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (fun s => indexIntegrand (spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) s)
      (f s • e) (deriv f s • e)) ∧
    0 ≤ ∫ s : ℝ, indexIntegrand (spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) s)
      (f s • e) (deriv f s • e) := by
  have hI := tidalFixedIndex_integrable nullLine_tidalA_continuous e hf hcf
  have hP := rotatingPulse_shift_fixed_fullLine pulseLength (10:ℝ) he hf hcf
  refine ⟨hI, hP.2.trans ?_⟩
  apply MeasureTheory.integral_mono hP.1 hI
  intro s
  change indexIntegrand (rotatingPulseK pulseLength (s-10)) (f s • e) (deriv f s • e) ≤
    indexIntegrand (spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) s) (f s • e) (deriv f s • e)
  rw [nullLine_tidalA_global, indexIntegrand_sub_scalarId]
  exact le_add_of_nonneg_right
    (mul_nonneg (canonicalEffectiveR_pos s).le (MatrixODE.dot_self_nonneg _))

/-- Actual covDA/Riemann density, not a declared physical-index field. -/
theorem nullLine_fixed_density (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℝ) :
    spacetime.toC2.indexDensity nullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e)) s =
      indexIntegrand (spacetime.toC2.tidalA nullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower) s)
        (f s • e) (deriv f s • e) := by
  have hd : HasVDerivAt (fun t => f t • e) (deriv f s • e) s := fun i => by
    simpa using ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const (e i)
  exact LorentzSpacetimeC2.c2ScreenLift_indexDensity nullLine_nullFrame
    (w := fun t => f t • e) (w' := fun t => deriv f t • e) (mem_univ s) hd

theorem nullLine_fixed_fullLine {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (spacetime.toC2.indexDensity nullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e))) ∧
    0 ≤ ∫ s : ℝ, spacetime.toC2.indexDensity nullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e)) s := by
  have hEq : spacetime.toC2.indexDensity nullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e)) =
      fun s => indexIntegrand (spacetime.toC2.tidalA nullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower) s)
        (f s • e) (deriv f s • e) := funext (nullLine_fixed_density e hf)
  rw [hEq]
  exact nullLine_fixed_matrix_fullLine he hf hcf

/-- New Good carrier: use its ACTUAL frame and tidal dictionary in this same curve. -/
theorem negativeRegionNullLine_fixed_fullLine {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (negativeRegionSpacetime.toC2.indexDensity negativeRegionNullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e))) ∧
    0 ≤ ∫ s : ℝ, negativeRegionSpacetime.toC2.indexDensity negativeRegionNullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e)) s := by
  have hEq : negativeRegionSpacetime.toC2.indexDensity negativeRegionNullLine
      (c2ScreenLift (nullScreenField collarWarp collarWarp_contDiff warpLower)
        (fun t => f t • e)) =
      fun s => indexIntegrand (spacetime.toC2.tidalA nullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower) s)
        (f s • e) (deriv f s • e) := by
    funext s
    have hd : HasVDerivAt (fun t => f t • e) (deriv f s • e) s := fun i => by
      simpa using ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const (e i)
    have h := LorentzSpacetimeC2.c2ScreenLift_indexDensity
      negativeRegionNullLine_c2_nullFrame (w := fun t => f t • e)
      (w' := fun t => deriv f t • e) (mem_univ s) hd
    have hK := (negativeRegionNullLine_tidalA_global s).trans (nullLine_tidalA_global s).symm
    exact h.trans (congrArg (fun K : Matrix (Fin 2) (Fin 2) ℝ =>
      indexIntegrand K (f s • e) (deriv f s • e)) hK)
  rw [hEq]
  exact nullLine_fixed_matrix_fullLine he hf hcf

end SingularityLab.Geometry.RadialWarp.ControlledTube
