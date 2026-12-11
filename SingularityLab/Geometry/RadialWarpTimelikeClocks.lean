import SingularityLab.Geometry.RadialWarpNullClocks

/-!
Actual real-line time and angle clocks for the unit timelike circle family.

Only the generic BounceWindow integral-clock API is consumed. The warp,
its smoothness and both elementary bounds are explicit; no metric,
geodesic, Good, gate, completeness, Jacobi or old-witness fact is assumed.
The clock identities hold for every real p. Positive angular speed is
stated separately with the actual family condition hp0 : 0 < p.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology

noncomputable def timelikeClockDensity (a : ℝ → ℝ) (p t : ℝ) : ℝ :=
  a t / Real.sqrt (a t ^ 2 + p ^ 2)

theorem timelikeClockRadicand_pos {a : ℝ → ℝ}
    (hlower : ∀ t, 1 ≤ a t) (p t : ℝ) : 0 < a t ^ 2 + p ^ 2 := by
  have hA : 0 < a t := lt_of_lt_of_le zero_lt_one (hlower t)
  nlinarith [sq_pos_of_pos hA, sq_nonneg p]

theorem timelikeClockRoot_contDiff {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.sqrt (a t ^ 2 + p ^ 2)) :=
  ((ha.pow 2).add contDiff_const).sqrt
    (fun t => (timelikeClockRadicand_pos hlower p t).ne')

theorem timelikeClockDensity_contDiff {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeClockDensity a p) := by
  unfold timelikeClockDensity
  exact ha.div (timelikeClockRoot_contDiff ha hlower p)
    (fun t => (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p t)).ne')

theorem timelikeClockDensity_pos {a : ℝ → ℝ}
    (hlower : ∀ t, 1 ≤ a t) (p t : ℝ) : 0 < timelikeClockDensity a p t :=
  div_pos (lt_of_lt_of_le zero_lt_one (hlower t))
    (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p t))

theorem timelikeClockScale_pos (p : ℝ) : 0 < Real.sqrt (p ^ 2 + 2) :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p])

theorem timelikeClockDensity_scaled_lower {a : ℝ → ℝ}
    (hlower : ∀ t, 1 ≤ a t) (hupper : ∀ t, a t ≤ Real.sqrt 2) (p t : ℝ) :
    1 ≤ Real.sqrt (p ^ 2 + 2) * timelikeClockDensity a p t := by
  have hA : 0 ≤ a t := le_trans zero_le_one (hlower t)
  have hsq : a t ^ 2 ≤ 2 := by
    calc
      a t ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
        (sq_le_sq₀ hA (Real.sqrt_nonneg 2)).mpr (hupper t)
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hroot : Real.sqrt (a t ^ 2 + p ^ 2) ≤ Real.sqrt (p ^ 2 + 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcomp : Real.sqrt (a t ^ 2 + p ^ 2) ≤ Real.sqrt (p ^ 2 + 2) * a t :=
    hroot.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hlower t) (Real.sqrt_nonneg (p ^ 2 + 2)))
  unfold timelikeClockDensity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p t))).mpr
  simpa only [one_mul] using hcomp

theorem timelikeClockDensity_uniform_lower {a : ℝ → ℝ}
    (hlower : ∀ t, 1 ≤ a t) (hupper : ∀ t, a t ≤ Real.sqrt 2) (p t : ℝ) :
    1 / Real.sqrt (p ^ 2 + 2) ≤ timelikeClockDensity a p t := by
  apply (div_le_iff₀ (timelikeClockScale_pos p)).mpr
  simpa only [mul_comm] using timelikeClockDensity_scaled_lower hlower hupper p t

noncomputable def timelikeAffineClock (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) : ℝ ≃ₜ ℝ :=
  BounceWindow.integralClockHomeo (timelikeClockDensity a p)
    (timelikeClockDensity_contDiff ha hlower p).continuous
    (timelikeClockDensity_pos hlower p) (Real.sqrt (p ^ 2 + 2))
    (timelikeClockScale_pos p) (timelikeClockDensity_scaled_lower hlower hupper p)

noncomputable def timelikeTime (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) : ℝ → ℝ :=
  (timelikeAffineClock a p ha hlower hupper).symm

noncomputable def timelikeTimeSpeed (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : ℝ :=
  Real.sqrt (a (timelikeTime a p ha hlower hupper s) ^ 2 + p ^ 2) /
    a (timelikeTime a p ha hlower hupper s)

noncomputable def timelikeAngularDensity (a : ℝ → ℝ) (p t : ℝ) : ℝ :=
  p / (a t * Real.sqrt (a t ^ 2 + p ^ 2))

noncomputable def timelikeAngularClock (a : ℝ → ℝ) (p : ℝ) : ℝ → ℝ :=
  BounceWindow.integralClock (timelikeAngularDensity a p)

theorem timelikeAngularClock_zero (a : ℝ → ℝ) (p : ℝ) :
    timelikeAngularClock a p 0 = 0 := by
  simp [timelikeAngularClock, BounceWindow.integralClock]

noncomputable def timelikeAngle (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : ℝ :=
  timelikeAngularClock a p (timelikeTime a p ha hlower hupper s)

noncomputable def timelikeAngleSpeed (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : ℝ :=
  p / a (timelikeTime a p ha hlower hupper s) ^ 2

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
  (hlower : ∀ t, 1 ≤ a t) (hupper : ∀ t, a t ≤ Real.sqrt 2) (p : ℝ)

theorem timelikeAffineClock_apply (t : ℝ) :
    timelikeAffineClock a p ha hlower hupper t =
      BounceWindow.integralClock (timelikeClockDensity a p) t := rfl

theorem timelikeAffineClock_hasDerivAt (t : ℝ) :
    HasDerivAt (timelikeAffineClock a p ha hlower hupper : ℝ → ℝ)
      (timelikeClockDensity a p t) t :=
  BounceWindow.integralClock_hasDerivAt
    (timelikeClockDensity_contDiff ha hlower p).continuous t

theorem timelikeAffineClock_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeAffineClock a p ha hlower hupper : ℝ → ℝ) := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv (timelikeAffineClock a p ha hlower hupper : ℝ → ℝ) =
      timelikeClockDensity a p :=
    funext fun t => (timelikeAffineClock_hasDerivAt ha hlower hupper p t).deriv
  exact ⟨fun t => (timelikeAffineClock_hasDerivAt ha hlower hupper p t).differentiableAt,
    by rw [hd]; exact timelikeClockDensity_contDiff ha hlower p⟩

theorem timelikeTime_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeTime a p ha hlower hupper)
      (timelikeTimeSpeed a p ha hlower hupper s) s := by
  have hd := BounceWindow.integralClockHomeo_symm_hasDerivAt
    (timelikeClockDensity a p) (timelikeClockDensity_contDiff ha hlower p).continuous
    (timelikeClockDensity_pos hlower p) (Real.sqrt (p ^ 2 + 2))
    (timelikeClockScale_pos p) (timelikeClockDensity_scaled_lower hlower hupper p) s
  simpa only [timelikeTime, timelikeAffineClock, timelikeTimeSpeed,
    timelikeClockDensity, inv_div] using hd

theorem timelikeTime_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeTime a p ha hlower hupper) :=
  (timelikeAffineClock a p ha hlower hupper).contDiff_symm_deriv
    (fun t => (timelikeClockDensity_pos hlower p t).ne')
    (timelikeAffineClock_hasDerivAt ha hlower hupper p)
    (timelikeAffineClock_contDiff ha hlower hupper p)

theorem timelikeTimeSpeed_pos (s : ℝ) : 0 < timelikeTimeSpeed a p ha hlower hupper s :=
  div_pos (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p _))
    (lt_of_lt_of_le zero_lt_one (hlower _))

theorem timelikeTime_surjective : Function.Surjective (timelikeTime a p ha hlower hupper) :=
  (timelikeAffineClock a p ha hlower hupper).symm.surjective

include ha hlower in
theorem timelikeAngularDensity_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeAngularDensity a p) := by
  unfold timelikeAngularDensity
  exact contDiff_const.div (ha.mul (timelikeClockRoot_contDiff ha hlower p))
    (fun t => mul_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower t)))
      (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p t)).ne')

include ha hlower in
theorem timelikeAngularClock_hasDerivAt (t : ℝ) :
    HasDerivAt (timelikeAngularClock a p) (timelikeAngularDensity a p t) t :=
  BounceWindow.integralClock_hasDerivAt
    (timelikeAngularDensity_contDiff ha hlower p).continuous t

include ha hlower in
theorem timelikeAngularClock_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeAngularClock a p) := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv (timelikeAngularClock a p) = timelikeAngularDensity a p :=
    funext fun t => (timelikeAngularClock_hasDerivAt ha hlower p t).deriv
  exact ⟨fun t => (timelikeAngularClock_hasDerivAt ha hlower p t).differentiableAt,
    by rw [hd]; exact timelikeAngularDensity_contDiff ha hlower p⟩

theorem timelikeAngle_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeAngle a p ha hlower hupper)
      (timelikeAngleSpeed a p ha hlower hupper s) s := by
  have hA : a (timelikeTime a p ha hlower hupper s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  have hD : Real.sqrt (a (timelikeTime a p ha hlower hupper s) ^ 2 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (timelikeClockRadicand_pos hlower p _)).ne'
  have hd := (timelikeAngularClock_hasDerivAt ha hlower p
    (timelikeTime a p ha hlower hupper s)).comp s
    (timelikeTime_hasDerivAt ha hlower hupper p s)
  unfold timelikeAngle timelikeAngleSpeed
  convert hd using 1 <;> first | rfl |
    (simp only [timelikeAngularDensity, timelikeTimeSpeed]; field_simp [hA, hD] <;> ring)

theorem timelikeAngle_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (timelikeAngle a p ha hlower hupper) :=
  (timelikeAngularClock_contDiff ha hlower p).comp
    (timelikeTime_contDiff ha hlower hupper p)

theorem timelikeAngleSpeed_pos (hp0 : 0 < p) (s : ℝ) :
    0 < timelikeAngleSpeed a p ha hlower hupper s :=
  div_pos hp0 (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hlower _)))

theorem timelikeAffineClock_zero : timelikeAffineClock a p ha hlower hupper 0 = 0 := by
  change BounceWindow.integralClock (timelikeClockDensity a p) 0 = 0
  simp [BounceWindow.integralClock]

theorem timelikeTime_zero : timelikeTime a p ha hlower hupper 0 = 0 := by
  have h := (timelikeAffineClock a p ha hlower hupper).symm_apply_apply (0 : ℝ)
  rw [timelikeAffineClock_zero ha hlower hupper p] at h
  exact h

theorem timelikeAngle_zero : timelikeAngle a p ha hlower hupper 0 = 0 := by
  unfold timelikeAngle
  rw [timelikeTime_zero ha hlower hupper p]
  exact timelikeAngularClock_zero a p

-- The preceding block is the proposed first compiler target.
-- The extension below provides actual derivatives of both actual speeds.

theorem timelikeTime_warp_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u => a (timelikeTime a p ha hlower hupper u))
      (deriv a (timelikeTime a p ha hlower hupper s) *
        timelikeTimeSpeed a p ha hlower hupper s) s := by
  have hd := (ha.differentiable (by simp) (timelikeTime a p ha hlower hupper s)).hasDerivAt
  convert hd.comp s (timelikeTime_hasDerivAt ha hlower hupper p s) using 1 <;>
    first | rfl | simp

private theorem timelikeSpeedSecond_algebra (A D d q : ℝ) (hA : A ≠ 0) (hD : D ≠ 0)
    (hDs : D ^ 2 = A ^ 2 + q ^ 2) :
    ((2 * A * (d * (D / A)) / (2 * D)) * A - D * (d * (D / A))) / A ^ 2 =
      -q ^ 2 * d / A ^ 3 := by
  calc
    _ = d * (A ^ 2 - D ^ 2) / A ^ 3 := by field_simp [hA, hD] <;> ring
    _ = _ := by rw [hDs]; ring

theorem timelikeTimeSpeed_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeTimeSpeed a p ha hlower hupper)
      (-p ^ 2 * deriv a (timelikeTime a p ha hlower hupper s) /
        a (timelikeTime a p ha hlower hupper s) ^ 3) s := by
  have hA : a (timelikeTime a p ha hlower hupper s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  have hrad := timelikeClockRadicand_pos hlower p (timelikeTime a p ha hlower hupper s)
  have hD : Real.sqrt (a (timelikeTime a p ha hlower hupper s) ^ 2 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  have hd := (((timelikeTime_warp_hasDerivAt ha hlower hupper p s).pow 2).add_const
    (p ^ 2)).sqrt hrad.ne'
  have hquot := hd.div (timelikeTime_warp_hasDerivAt ha hlower hupper p s) hA
  apply hquot.congr_deriv
  simpa only [Pi.pow_apply, Nat.reduceSub, pow_one, timelikeTimeSpeed, Nat.cast_ofNat] using
    timelikeSpeedSecond_algebra (a (timelikeTime a p ha hlower hupper s))
      (Real.sqrt (a (timelikeTime a p ha hlower hupper s) ^ 2 + p ^ 2))
      (deriv a (timelikeTime a p ha hlower hupper s)) p hA hD (Real.sq_sqrt hrad.le)

theorem timelikeAngleSpeed_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeAngleSpeed a p ha hlower hupper)
      (-2 * (deriv a (timelikeTime a p ha hlower hupper s) /
        a (timelikeTime a p ha hlower hupper s)) *
        timelikeTimeSpeed a p ha hlower hupper s *
        timelikeAngleSpeed a p ha hlower hupper s) s := by
  have hA : a (timelikeTime a p ha hlower hupper s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  have hd := (hasDerivAt_const s p).div
    ((timelikeTime_warp_hasDerivAt ha hlower hupper p s).pow 2) (pow_ne_zero 2 hA)
  unfold timelikeAngleSpeed
  convert hd using 1 <;> first | rfl |
    (simp only [Pi.pow_apply, Nat.reduceSub, pow_one]; field_simp [hA] <;> ring)

theorem timelikeTime_second_hasDerivAt (s : ℝ) :
    HasDerivAt (deriv (timelikeTime a p ha hlower hupper))
      (-p ^ 2 * deriv a (timelikeTime a p ha hlower hupper s) /
        a (timelikeTime a p ha hlower hupper s) ^ 3) s := by
  have hd : deriv (timelikeTime a p ha hlower hupper) =
      timelikeTimeSpeed a p ha hlower hupper :=
    funext fun u => (timelikeTime_hasDerivAt ha hlower hupper p u).deriv
  rw [hd]
  exact timelikeTimeSpeed_hasDerivAt ha hlower hupper p s

theorem timelikeAngle_second_hasDerivAt (s : ℝ) :
    HasDerivAt (deriv (timelikeAngle a p ha hlower hupper))
      (-2 * (deriv a (timelikeTime a p ha hlower hupper s) /
        a (timelikeTime a p ha hlower hupper s)) *
        timelikeTimeSpeed a p ha hlower hupper s *
        timelikeAngleSpeed a p ha hlower hupper s) s := by
  have hd : deriv (timelikeAngle a p ha hlower hupper) =
      timelikeAngleSpeed a p ha hlower hupper :=
    funext fun u => (timelikeAngle_hasDerivAt ha hlower hupper p u).deriv
  rw [hd]
  exact timelikeAngleSpeed_hasDerivAt ha hlower hupper p s

end SingularityLab.Geometry.RadialWarp
