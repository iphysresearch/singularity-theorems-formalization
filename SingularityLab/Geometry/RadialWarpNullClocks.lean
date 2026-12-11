import SingularityLab.Geometry.RadialWarpCollar
import SingularityLab.Geometry.BounceWindowCircleClocks

/-! Actual real-line affine and angle clocks for a positive radial warp.
Only the generic integral-clock theorems are reused: no BounceWindow metric,
curvature, causal or complete-curve hypothesis enters these constructions. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology

noncomputable def nullClockDensity (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt 2 * a t

theorem nullClockDensity_continuous {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    Continuous (nullClockDensity a) := continuous_const.mul ha.continuous

theorem nullClockDensity_lower {a : ℝ → ℝ} (hlower : ∀ t, 1 ≤ a t) (t : ℝ) :
    1 ≤ nullClockDensity a t := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    have hp := Real.sqrt_nonneg (2 : ℝ)
    have he := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  exact one_le_mul_of_one_le_of_one_le hs (hlower t)

theorem nullClockDensity_pos {a : ℝ → ℝ} (hlower : ∀ t, 1 ≤ a t) (t : ℝ) :
    0 < nullClockDensity a t := lt_of_lt_of_le zero_lt_one (nullClockDensity_lower hlower t)

noncomputable def nullAffineClock (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) : ℝ ≃ₜ ℝ :=
  BounceWindow.integralClockHomeo (nullClockDensity a) (nullClockDensity_continuous ha)
    (nullClockDensity_pos hlower) 1 one_pos (by simpa using nullClockDensity_lower hlower)

noncomputable def nullTime (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) : ℝ → ℝ := (nullAffineClock a ha hlower).symm
noncomputable def nullTimeSpeed (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : ℝ :=
  (nullClockDensity a (nullTime a ha hlower s))⁻¹
noncomputable def angularClock (a : ℝ → ℝ) : ℝ → ℝ :=
  BounceWindow.integralClock (fun t => (a t)⁻¹)
noncomputable def nullAngle (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : ℝ := angularClock a (nullTime a ha hlower s)
noncomputable def nullAngleSpeed (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : ℝ :=
  nullTimeSpeed a ha hlower s / a (nullTime a ha hlower s)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem nullAffineClock_apply (t : ℝ) :
    nullAffineClock a ha hlower t = BounceWindow.integralClock (nullClockDensity a) t := rfl

theorem nullTime_hasDerivAt (s : ℝ) :
    HasDerivAt (nullTime a ha hlower) (nullTimeSpeed a ha hlower s) s :=
  BounceWindow.integralClockHomeo_symm_hasDerivAt (nullClockDensity a)
    (nullClockDensity_continuous ha) (nullClockDensity_pos hlower) 1 one_pos
    (by simpa using nullClockDensity_lower hlower) s

theorem nullTimeSpeed_pos (s : ℝ) : 0 < nullTimeSpeed a ha hlower s :=
  inv_pos.mpr (nullClockDensity_pos hlower _)

include ha hlower in
theorem angularClock_hasDerivAt (t : ℝ) : HasDerivAt (angularClock a) ((a t)⁻¹) t := by
  have hc : Continuous (fun t => (a t)⁻¹) :=
    (ha.continuous).inv₀ (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower t)))
  exact BounceWindow.integralClock_hasDerivAt hc t

theorem nullAngle_hasDerivAt (s : ℝ) :
    HasDerivAt (nullAngle a ha hlower) (nullAngleSpeed a ha hlower s) s := by
  have h := (angularClock_hasDerivAt ha hlower (nullTime a ha hlower s)).comp s
    (nullTime_hasDerivAt ha hlower s)
  unfold nullAngle nullAngleSpeed
  convert h using 1 <;> first | rfl | (simp [div_eq_mul_inv, mul_comm])

theorem nullTime_warp_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u => a (nullTime a ha hlower u))
      (deriv a (nullTime a ha hlower s) * nullTimeSpeed a ha hlower s) s := by
  have hd := (ha.differentiable (by simp) (nullTime a ha hlower s)).hasDerivAt
  convert hd.comp s (nullTime_hasDerivAt ha hlower s) using 1 <;> first | rfl | simp

theorem nullTimeSpeed_hasDerivAt (s : ℝ) :
    HasDerivAt (nullTimeSpeed a ha hlower)
      (-(deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
        nullTimeSpeed a ha hlower s ^ 2) s := by
  have hA : a (nullTime a ha hlower s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hd := ((nullTime_warp_hasDerivAt ha hlower s).const_mul (Real.sqrt 2)).inv
    (mul_ne_zero hs hA)
  unfold nullTimeSpeed nullClockDensity
  convert hd using 1 <;> first | rfl | (simp only [nullTimeSpeed, nullClockDensity]; field_simp [hA, hs] <;> ring)

theorem nullAngleSpeed_hasDerivAt (s : ℝ) :
    HasDerivAt (nullAngleSpeed a ha hlower)
      (-2 * (deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
        nullTimeSpeed a ha hlower s * nullAngleSpeed a ha hlower s) s := by
  have hA : a (nullTime a ha hlower s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  have hd := (nullTimeSpeed_hasDerivAt ha hlower s).div (nullTime_warp_hasDerivAt ha hlower s) hA
  unfold nullAngleSpeed
  convert hd using 1 <;> first | rfl | (field_simp [hA]; ring)

end SingularityLab.Geometry.RadialWarp
