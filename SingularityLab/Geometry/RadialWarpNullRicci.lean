import SingularityLab.Geometry.RadialWarpNullGeodesic
import SingularityLab.Geometry.RadialWarpCurvatureAt

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem completeNullCircle_ricA (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).ricA (completeNullCircle a ha hlower) s =
      (a (nullTime a ha hlower s) * deriv (deriv a) (nullTime a ha hlower s) +
        2 * (1 + deriv a (nullTime a ha hlower s) ^ 2)) *
        nullAngleSpeed a ha hlower s ^ 2 -
      3 * (deriv (deriv a) (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
        nullTimeSpeed a ha hlower s ^ 2 := by
  change (metric a ha (nullWarpPositive hlower)).ricci (nullCircleCoords a ha hlower s)
    (vel (E := E4) (completeNullCircle a ha hlower) s)
    (vel (E := E4) (completeNullCircle a ha hlower) s) = _
  rw [completeNullCircle_vel, ricci_eq ha (nullWarpPositive hlower)
    (nullCircleCoords_mem_domain ha hlower s)]
  simp only [acceleration, warpValue, warpPrime, warpSecond,
    nullCircleCoords_cosmicTime, nullCircleVelocity_eq_vector,
    nullCircleCoords, nullCirclePoint_cosmicTime, nullCircleVector_angularQ, nullCircleVector_radialU] <;> ring

/-- The actual affine normalization, including the factor sqrt 2. -/
theorem nullTimeSpeed_sq (s : ℝ) :
    nullTimeSpeed a ha hlower s ^ 2 = (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ := by
  simp only [nullTimeSpeed, nullClockDensity, inv_pow, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem completeNullCircle_ricA_scalar (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).ricA (completeNullCircle a ha hlower) s =
      (1 + deriv a (nullTime a ha hlower s) ^ 2 -
        a (nullTime a ha hlower s) * deriv (deriv a) (nullTime a ha hlower s)) /
        a (nullTime a ha hlower s) ^ 4 := by
  have hA : a (nullTime a ha hlower s) ≠ 0 := (nullWarpPositive hlower _).ne'
  rw [completeNullCircle_ricA]
  simp only [nullAngleSpeed, div_pow, nullTimeSpeed_sq ha hlower]
  field_simp [hA] <;> ring

theorem nullTime_strictMono : StrictMono (nullTime a ha hlower) :=
  strictMono_of_hasDerivAt_pos (nullTime_hasDerivAt ha hlower) (nullTimeSpeed_pos ha hlower)

/-- An actual real threshold, not an assumed asymptotic inverse. -/
theorem nullTime_ge_one_on_tail {s : ℝ} (hs : nullAffineClock a ha hlower 1 ≤ s) :
    1 ≤ nullTime a ha hlower s := by
  have h := (nullTime_strictMono ha hlower).monotone hs
  have he : nullTime a ha hlower (nullAffineClock a ha hlower 1) = 1 :=
    (nullAffineClock a ha hlower).symm_apply_apply 1
  rwa [he] at h

end SingularityLab.Geometry.RadialWarp
