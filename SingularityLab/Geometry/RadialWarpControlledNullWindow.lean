import SingularityLab.Geometry.RadialWarpControlledNullL1
import SingularityLab.Geometry.RadialWarpTubeFrame

/-! Actual affine-clock control and actual tidal evaluation on the prescribed
future window. No Jacobi solution is used to choose this window or its tests. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set MeasureTheory MatrixODE ControlProfile
open Minkowski (E4)

theorem nullClockDensity_le_two (t : ℝ) : nullClockDensity collarWarp t ≤ 2 := by
  unfold nullClockDensity
  calc
    _ ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left (collarWarp_bounds t).2 (Real.sqrt_nonneg 2)
    _ = 2 := by rw [← pow_two, Real.sq_sqrt (by norm_num)]

theorem affineClock_le_twice {t : ℝ} (ht : 0 ≤ t) : affineClock t ≤ 2 * t := by
  calc
    affineClock t = ∫ u in (0 : ℝ)..t, nullClockDensity collarWarp u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (2 : ℝ) :=
      intervalIntegral.integral_mono_on ht
        ((nullClockDensity_continuous collarWarp_contDiff).intervalIntegrable (μ := volume) 0 t)
        intervalIntegrable_const (fun u _ => nullClockDensity_le_two u)
    _ = 2 * t := by simp [smul_eq_mul, mul_comm]

theorem affineClock_strictMono : StrictMono affineClock :=
  strictMono_of_hasDerivAt_pos (nullAffineClock_hasDerivAt collarWarp_contDiff warpLower)
    (nullClockDensity_pos warpLower)

theorem nullTime_ge_one_of_nine_le {s : ℝ} (hs : 9 ≤ s) :
    1 ≤ nullTime collarWarp collarWarp_contDiff warpLower s := by
  change 1 ≤ affineClock.symm s
  have h1 : affineClock 1 ≤ 2 := by simpa using affineClock_le_twice (t := 1) (by norm_num)
  by_contra hn
  have hlt := affineClock_strictMono (lt_of_not_ge hn)
  rw [affineClock.apply_symm_apply] at hlt
  linarith

theorem canonical_blend_one {s : ℝ} (hs : 9 ≤ s) :
    blend (nullTime collarWarp collarWarp_contDiff warpLower s) = 1 := by
  apply blend_one
  have ht := nullTime_ge_one_of_nine_le hs
  nlinarith [sq_nonneg (nullTime collarWarp collarWarp_contDiff warpLower s - 1)]

theorem nullLine_nullFrame :
    spacetime.toC2.IsNullFrameAlong nullLine
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ :=
  Tube.c2_completeNull_nullFrame collarWarp_contDiff warpLower Q_contDiff L_contDiff

theorem nullLine_tidalA_eq_target {s : ℝ} (hs : 9 ≤ s) :
    spacetime.toC2.tidalA nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
      targetK s := by
  have ht := nullTime_ge_one_of_nine_le hs
  have hsq : 9 / 256 ≤ (nullTime collarWarp collarWarp_contDiff warpLower s) ^ 2 := by
    nlinarith [sq_nonneg (nullTime collarWarp collarWarp_contDiff warpLower s - 1)]
  have hp := controlledMetric_tidal_outer collarWarp_contDiff warpLower hsq
    (nullAngle collarWarp collarWarp_contDiff warpLower s)
  rw [Tube.metric_tidal] at hp
  change _ = targetK (affineClock (affineClock.symm s)) at hp
  rw [affineClock.apply_symm_apply] at hp
  calc
    spacetime.toC2.tidalA nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
        nullPointTidalScalar collarWarp (nullTime collarWarp collarWarp_contDiff warpLower s) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * collarWarp (nullTime collarWarp collarWarp_contDiff warpLower s) ^ 2)⁻¹ •
            (Q (nullTime collarWarp collarWarp_contDiff warpLower s) +
              (Q (nullTime collarWarp collarWarp_contDiff warpLower s)).transpose) :=
      Tube.c2_completeNull_tidalA collarWarp_contDiff warpLower Q_contDiff L_contDiff s
    _ = targetK s := hp

end SingularityLab.Geometry.RadialWarp.ControlledTube
