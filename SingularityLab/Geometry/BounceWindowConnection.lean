import SingularityLab.Geometry.BounceWindowAnalytic

/-!
# Connection of the concrete round-bounce window metric

Only points in the actual open metric domain are used by the Koszul identity.
No curvature or geodesic formula is a field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot sp sp_apply)
open PlaneWave (cf cf_apply line_apply fderiv_eq_of_line hasDerivAt_affine)

theorem spatialDenominator_pos (z : E4) : 0 < 1 + spatialSquare z := by
  linarith [spatialSquare_nonneg z]

theorem timeDenominator_pos (z : E4) : 0 < 1 + z 0 ^ 2 := by positivity

/-- Proposed metric coefficient derivative; proved below by differentiating its formula. -/
noncomputable def coefficientDerivative (z w : E4) : ℝ :=
  8 * z 0 * w 0 / (1 + spatialSquare z) ^ 2 -
    16 * (1 + z 0 ^ 2) * sdot z w / (1 + spatialSquare z) ^ 3

theorem hasDerivAt_spatialSquare_line (z w : E4) :
    HasDerivAt (fun s : ℝ => spatialSquare (z + s • w)) (2 * sdot z w) 0 := by
  have hc (i : Fin 4) : HasDerivAt (fun s : ℝ => (z + s • w) i) (w i) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z i) (w i)
  have h := (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hf : (fun s : ℝ => spatialSquare (z + s • w)) =
      (fun s : ℝ => (z + s • w) 1) ^ 2 +
        (fun s : ℝ => (z + s • w) 2) ^ 2 +
        (fun s : ℝ => (z + s • w) 3) ^ 2 := by
    funext s
    simp only [spatialSquare, sdot, Pi.add_apply, pow_two, Pi.mul_apply]
  rw [hf]
  refine h.congr_deriv ?_
  norm_num [sdot]
  ring

theorem hasDerivAt_spatialCoefficient_line (z w : E4) :
    HasDerivAt (fun s : ℝ => spatialCoefficient (z + s • w))
      (coefficientDerivative z w) 0 := by
  have ht : HasDerivAt (fun s : ℝ => (z + s • w) 0) (w 0) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z 0) (w 0)
  have hA := (ht.pow 2).const_add 1
  have hB := (hasDerivAt_spatialSquare_line z w).const_add 1
  have hnum := hA.const_mul 4
  have hden := hB.pow 2
  have hB0 : 1 + spatialSquare z ≠ 0 := (spatialDenominator_pos z).ne'
  have h := hnum.div hden (by simpa only [Pi.pow_apply, zero_smul, add_zero] using pow_ne_zero 2 hB0)
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  dsimp [coefficientDerivative]
  field_simp [hB0]
  ring

/-- Actual derivative of the displayed bilinear metric field. -/
theorem fderiv_g (z w : E4) :
    fderiv ℝ g z w = coefficientDerivative z w • sp := by
  refine fderiv_eq_of_line (contDiff_g.differentiable (by simp) z) ?_
  exact ((hasDerivAt_spatialCoefficient_line z w).smul_const sp).const_add (-cf 0 0)

theorem fderiv_g_apply (z w V W : E4) :
    fderiv ℝ g z w V W = coefficientDerivative z w * sdot V W := by
  rw [fderiv_g]
  simp only [smul_apply, sp_apply, smul_eq_mul]

/-- The Koszul identity for the actual library-constructed connection. -/
theorem g_Γ_eq {z : E4} (hz : z ∈ windowDomain) (u v w : E4) :
    g z (metric.Γ z u v) w = (1 / 2 : ℝ) *
      (fderiv ℝ g z u v w + fderiv ℝ g z v u w - fderiv ℝ g z w u v) :=
  metric.g_Γ hz u v w

theorem sdot_ev_zero (V : E4) : sdot V (ev 0) = 0 := by simp [sdot, ev]

theorem sdot_ev_succ (V : E4) (i : Fin 3) : sdot V (ev i.succ) = V i.succ := by
  fin_cases i <;> simp [sdot, ev]

/-- The time component is derived from the actual connection, not stipulated. -/
theorem Γ_apply_zero {z : E4} (hz : z ∈ windowDomain) (u v : E4) :
    metric.Γ z u v 0 = 4 * z 0 / (1 + spatialSquare z) ^ 2 * sdot u v := by
  have h := g_Γ_eq hz u v (ev 0)
  rw [g_apply, fderiv_g_apply, fderiv_g_apply, fderiv_g_apply] at h
  have he0 : (ev 0 : E4) 0 = 1 := by simp [ev]
  simp only [sdot_ev_zero, coefficientDerivative, he0, mul_zero, sub_zero,
    zero_div, add_zero, mul_one] at h
  linear_combination (-1 : ℝ) * h

/-- Each spatial component follows from the same Koszul identity and the nonzero coefficient. -/
theorem Γ_apply_succ {z : E4} (hz : z ∈ windowDomain) (u v : E4) (i : Fin 3) :
    metric.Γ z u v i.succ =
      z 0 / (1 + z 0 ^ 2) * (u 0 * v i.succ + v 0 * u i.succ) -
        2 / (1 + spatialSquare z) *
          (sdot z u * v i.succ + sdot z v * u i.succ - sdot u v * z i.succ) := by
  have h := g_Γ_eq hz u v (ev i.succ)
  rw [g_apply, fderiv_g_apply, fderiv_g_apply, fderiv_g_apply] at h
  have he0 : (ev i.succ : E4) 0 = 0 := by simp [ev]
  rw [he0, sdot_ev_succ, sdot_ev_succ, sdot_ev_succ] at h
  have hB0 : 1 + spatialSquare z ≠ 0 := (spatialDenominator_pos z).ne'
  have hA0 : 1 + z 0 ^ 2 ≠ 0 := (timeDenominator_pos z).ne'
  apply mul_left_cancel₀ (spatialCoefficient_pos z).ne'
  calc
    spatialCoefficient z * metric.Γ z u v i.succ = (1 / 2 : ℝ) *
        (coefficientDerivative z u * v i.succ + coefficientDerivative z v * u i.succ -
          coefficientDerivative z (ev i.succ) * sdot u v) := by linarith
    _ = spatialCoefficient z *
        (z 0 / (1 + z 0 ^ 2) * (u 0 * v i.succ + v 0 * u i.succ) -
          2 / (1 + spatialSquare z) *
            (sdot z u * v i.succ + sdot z v * u i.succ - sdot u v * z i.succ)) := by
      simp only [coefficientDerivative, he0, sdot_ev_succ, mul_zero, zero_div]
      dsimp [spatialCoefficient]
      field_simp
      ring

end SingularityLab.Geometry.BounceWindow
