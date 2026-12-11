import SingularityLab.Geometry.RadialWarpNullCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

/-- Elementary actual Pi derivatives; useful before composing the real clocks. -/
theorem nullUnitPoint_hasDerivAt (θ : ℝ) :
    HasDerivAt nullUnitPoint (nullUnitTangent θ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [nullUnitPoint, nullUnitTangent] using (hasDerivAt_id θ).cos
  · simpa [nullUnitPoint, nullUnitTangent] using (hasDerivAt_id θ).sin
  · exact hasDerivAt_const θ 0
  · exact hasDerivAt_const θ 0

theorem nullUnitTangent_hasDerivAt (θ : ℝ) :
    HasDerivAt nullUnitTangent (-nullUnitPoint θ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert (hasDerivAt_id θ).sin.neg using 1 <;> first | rfl | simp [nullUnitPoint, nullUnitTangent]
  · simpa [nullUnitPoint, nullUnitTangent] using (hasDerivAt_id θ).cos
  · convert hasDerivAt_const θ (0 : ℝ) using 1 <;> first | rfl | simp [nullUnitPoint, nullUnitTangent]
  · convert hasDerivAt_const θ (0 : ℝ) using 1 <;> first | rfl | simp [nullUnitPoint, nullUnitTangent]

noncomputable def nullCircleCoords (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  nullCirclePoint (nullTime a ha hlower s) (nullAngle a ha hlower s)
noncomputable def nullCircleMovingTangent (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  nullCircleTangent (nullTime a ha hlower s) (nullAngle a ha hlower s)
noncomputable def nullCircleVelocity (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  nullTimeSpeed a ha hlower s • nullCircleCoords a ha hlower s +
    nullAngleSpeed a ha hlower s • nullCircleMovingTangent a ha hlower s
noncomputable def nullCircleTangentVelocity (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  nullTimeSpeed a ha hlower s • nullCircleMovingTangent a ha hlower s -
    nullAngleSpeed a ha hlower s • nullCircleCoords a ha hlower s
noncomputable def nullCircleAcceleration (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  ((1 - deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
      nullTimeSpeed a ha hlower s ^ 2 - nullAngleSpeed a ha hlower s ^ 2) •
    nullCircleCoords a ha hlower s +
  (2 * (1 - deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
      nullTimeSpeed a ha hlower s * nullAngleSpeed a ha hlower s) •
    nullCircleMovingTangent a ha hlower s

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem nullCircleCoords_mem_domain (s : ℝ) : nullCircleCoords a ha hlower s ∈ domain :=
  nullCirclePoint_mem_domain _ _
theorem nullCircleCoords_cosmicTime (s : ℝ) :
    cosmicTime (nullCircleCoords a ha hlower s) = nullTime a ha hlower s :=
  nullCirclePoint_cosmicTime _ _
theorem nullCircleVelocity_eq_vector (s : ℝ) :
    nullCircleVelocity a ha hlower s =
      nullCircleVector (nullTime a ha hlower s) (nullAngle a ha hlower s)
        (nullTimeSpeed a ha hlower s) (nullAngleSpeed a ha hlower s) := rfl

theorem nullCircleCoords_hasDerivAt (s : ℝ) :
    HasDerivAt (nullCircleCoords a ha hlower) (nullCircleVelocity a ha hlower s) s := by
  have ht := nullTime_hasDerivAt ha hlower s
  have hφ := nullAngle_hasDerivAt ha hlower s
  have hn := (nullUnitPoint_hasDerivAt (nullAngle a ha hlower s)).scomp s hφ
  have h := ht.exp.smul hn
  convert h using 1 <;> first | rfl | (ext i; simp [nullCircleCoords,
    nullCircleVelocity, nullCircleMovingTangent, nullCirclePoint, nullCircleTangent]; ring)

theorem nullCircleMovingTangent_hasDerivAt (s : ℝ) :
    HasDerivAt (nullCircleMovingTangent a ha hlower)
      (nullCircleTangentVelocity a ha hlower s) s := by
  have ht := nullTime_hasDerivAt ha hlower s
  have hφ := nullAngle_hasDerivAt ha hlower s
  have hm := (nullUnitTangent_hasDerivAt (nullAngle a ha hlower s)).scomp s hφ
  have h := ht.exp.smul hm
  convert h using 1 <;> first | rfl | (ext i; simp [nullCircleCoords,
    nullCircleTangentVelocity, nullCircleMovingTangent, nullCirclePoint, nullCircleTangent]; ring)

theorem nullCircleVelocity_hasDerivAt (s : ℝ) :
    HasDerivAt (nullCircleVelocity a ha hlower) (nullCircleAcceleration a ha hlower s) s := by
  have h1 := (nullTimeSpeed_hasDerivAt ha hlower s).smul
    (nullCircleCoords_hasDerivAt ha hlower s)
  have h2 := (nullAngleSpeed_hasDerivAt ha hlower s).smul
    (nullCircleMovingTangent_hasDerivAt ha hlower s)
  convert h1.add h2 using 1 <;> first | rfl | (ext i; simp [nullCircleVelocity,
    nullCircleAcceleration, nullCircleTangentVelocity]; ring)

theorem nullCircleCoords_deriv (s : ℝ) :
    deriv (nullCircleCoords a ha hlower) s = nullCircleVelocity a ha hlower s :=
  (nullCircleCoords_hasDerivAt ha hlower s).deriv

theorem nullClock_null_relation (s : ℝ) :
    a (nullTime a ha hlower s) ^ 2 * nullAngleSpeed a ha hlower s ^ 2 =
      nullTimeSpeed a ha hlower s ^ 2 := by
  have hA : a (nullTime a ha hlower s) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower _))
  unfold nullAngleSpeed
  field_simp [hA] <;> ring

theorem nullCircleCoords_norm (s : ℝ) :
    g a (nullCircleCoords a ha hlower s) (nullCircleVelocity a ha hlower s)
      (nullCircleVelocity a ha hlower s) = 0 := by
  rw [nullCircleVelocity_eq_vector]
  change g a (nullCirclePoint _ _) (nullCircleVector _ _ _ _) (nullCircleVector _ _ _ _) = 0
  rw [nullCircleVector_g, nullClock_null_relation ha hlower]
  ring

end SingularityLab.Geometry.RadialWarp
