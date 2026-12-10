import SingularityLab.Geometry.BrinkmannWavePulseConjugate
import SingularityLab.Geometry.ClassicalFocusing

/-!
The fixed-direction inequality covers EVERY actual parallel unit normal
field, including lifts with a nonzero component along the null tangent.
It is not restricted to the coordinate screen axes.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open Set Matrix MatrixODE MeasureTheory
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

theorem axis_parallel_eq_const
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) {V : ℝ → E4}
    (hV : (anisotropicSpacetime K hK).IsParallelAlong axisCurve V univ) :
    V = fun _ => V 0 := by
  have he := LorentzSpacetime.IsParallelAlong.eqOn (anisotropicSpacetime K hK)
    (isMaximal_axisCurve hK).1 isOpen_univ isPreconnected_univ (subset_refl univ)
    hV (axis_parallel_const hK (V 0)) (mem_univ (0 : ℝ)) rfl
  exact funext fun t => he (mem_univ t)

/-- Static null-normal representatives may have ANY tangent component V^u.
Only V^v=0 is needed to identify the physical density with its screen form. -/
theorem axis_indexDensity_const
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (V : E4) (hV1 : V 1 = 0) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    (anisotropicSpacetime K hK).toC2.indexDensity axisCurve (fun s => f s • V) t =
      indexIntegrand (K t) (f t • transverse V) (deriv f t • transverse V) := by
  let M := anisotropicMetric K hK
  let z := axisCurve t
  let R := M.riem z V (ev 0) (ev 0)
  have hR1 : R 1 = 0 := by
    have h := M.g_riem_tangent (mem_univ z) V (ev 0)
    change g (height K) z (ev 0) R = 0 at h
    simpa [g_apply, z, height_axis, ev] using h
  have hc : (anisotropicSpacetime K hK).toC2.covDA axisCurve (fun s => f s • V) t =
      deriv f t • V := by
    change (anisotropicSpacetime K hK).covDA axisCurve (fun s => f s • V) t = _
    rw [covDA_eq hK]
    have hd : HasDerivAt (fun s => f s • V) (deriv f t • V) t := by
      convert ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).smul_const V using 1
    have hz := Γ_axis hK (z := axisCurve t) (by simp [axisCurve, ev]) (by simp [axisCurve, ev])
    simp [LorentzMetric.covD, hd.deriv, hz]
  unfold LorentzSpacetimeC2.indexDensity
  simp only [LorentzSpacetimeC2.gA, LorentzSpacetimeC2.riemA, PlaneWave.chartAt_apply,
    axisCurve_vel]
  rw [hc]
  change g (height K) z (deriv f t • V) (deriv f t • V) -
    g (height K) z (M.riem z (f t • V) (ev 0) (ev 0)) (f t • V) = _
  have hr : M.riem z (f t • V) (ev 0) (ev 0) = f t • R :=
    M.riem_smul_left _ _ _ _
  rw [hr]
  have hR0 : R 0 = 0 := riem_zero_coord hK z V _ _
  have hR2 : R 2 = (dHx K z V * (ev 0 : E4) 0 * (ev 0 : E4) 0 -
      dHx K z (ev 0) * V 0 * (ev 0 : E4) 0) / 2 := riem_two_coord hK z V _ _
  have hR3 : R 3 = (dHy K z V * (ev 0 : E4) 0 * (ev 0 : E4) 0 -
      dHy K z (ev 0) * V 0 * (ev 0 : E4) 0) / 2 := riem_three_coord hK z V _ _
  simp [g_apply, hR0, hR1, hR2, hR3, hV1, z, height, dHx, dHy,
    axisCurve, ev, indexIntegrand, transverse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- ALL actual parallel unit fields in k-perp, not just a chosen two axes. -/
theorem rotatingPulse_axis_all_parallel_fixed_nonneg {V : ℝ → E4}
    (hV : rotatingPulseSpacetime.toC2.IsParallelAlong axisCurve V univ)
    (hperp : ∀ t, rotatingPulseSpacetime.toC2.gA axisCurve (vel axisCurve) V t = 0)
    (hunit : ∀ t, rotatingPulseSpacetime.toC2.gA axisCurve V V t = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (rotatingPulseSpacetime.toC2.indexDensity axisCurve (fun s => f s • V s)) ∧
    0 ≤ ∫ t : ℝ, rotatingPulseSpacetime.toC2.indexDensity axisCurve (fun s => f s • V s) t := by
  let hK := rotatingPulseK_contDiff (200 * Real.pi)
  have hVs : rotatingPulseSpacetime.IsParallelAlong axisCurve V univ := hV
  have he := axis_parallel_eq_const hK hVs
  have hp : (anisotropicSpacetime (rotatingPulseK (200 * Real.pi)) hK).gA
      axisCurve (vel axisCurve) V 0 = 0 := hperp 0
  rw [gA_eq hK, axisCurve_vel] at hp
  have hV1 : V 0 1 = 0 := by simpa [g_apply, height_axis, ev] using hp
  have hu : (anisotropicSpacetime (rotatingPulseK (200 * Real.pi)) hK).gA
      axisCurve V V 0 = 1 := hunit 0
  rw [gA_eq hK] at hu
  have heunit : transverse (V 0) ⬝ᵥ transverse (V 0) = 1 := by
    simpa [g_apply, height_axis, hV1, transverse, dotProduct, Fin.sum_univ_two] using hu
  have hd : rotatingPulseSpacetime.toC2.indexDensity axisCurve (fun s => f s • V s) =
      fun t => indexIntegrand (rotatingPulseK (200 * Real.pi) t)
        (f t • transverse (V 0)) (deriv f t • transverse (V 0)) := by
    rw [he]
    exact funext (axis_indexDensity_const hK (V 0) hV1 hf)
  rw [hd]
  exact ⟨rotatingPulse_fixed_integrable _ _ hf hcf,
    rotatingPulse_fixed_fullLine_nonneg _ heunit hf hcf⟩

end SingularityLab.Geometry.BrinkmannWave
