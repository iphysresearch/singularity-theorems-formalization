import SingularityLab.Geometry.RadialWarpTimelikeClocks
import SingularityLab.Geometry.RadialWarpNullGeodesic

/-!
Actual timelike circle curve from the smooth real-line clocks.
The actual raw circle curve is built from the actual integral clocks.
No geodesic, connection identity or completeness certificate is an input.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

noncomputable def timelikeCircleCoords (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : E4 :=
  nullCirclePoint (timelikeTime a p ha hlower hupper s)
    (timelikeAngle a p ha hlower hupper s)
noncomputable def timelikeCircleMovingTangent (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : E4 :=
  nullCircleTangent (timelikeTime a p ha hlower hupper s)
    (timelikeAngle a p ha hlower hupper s)
noncomputable def timelikeCircleVelocity (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : E4 :=
  timelikeTimeSpeed a p ha hlower hupper s • timelikeCircleCoords a p ha hlower hupper s +
    timelikeAngleSpeed a p ha hlower hupper s • timelikeCircleMovingTangent a p ha hlower hupper s
noncomputable def timelikeCircleTangentVelocity (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : E4 :=
  timelikeTimeSpeed a p ha hlower hupper s • timelikeCircleMovingTangent a p ha hlower hupper s -
    timelikeAngleSpeed a p ha hlower hupper s • timelikeCircleCoords a p ha hlower hupper s
noncomputable def timelikeCircleAcceleration (a : ℝ → ℝ) (p : ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (hupper : ∀ t, a t ≤ Real.sqrt 2) (s : ℝ) : E4 :=
  (timelikeTimeSpeed a p ha hlower hupper s ^ 2 -
    (1 + a (timelikeTime a p ha hlower hupper s) *
      deriv a (timelikeTime a p ha hlower hupper s)) *
        timelikeAngleSpeed a p ha hlower hupper s ^ 2) •
      timelikeCircleCoords a p ha hlower hupper s +
  (2 * (1 - deriv a (timelikeTime a p ha hlower hupper s) /
      a (timelikeTime a p ha hlower hupper s)) *
    timelikeTimeSpeed a p ha hlower hupper s * timelikeAngleSpeed a p ha hlower hupper s) •
      timelikeCircleMovingTangent a p ha hlower hupper s

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
  (hlower : ∀ t, 1 ≤ a t) (hupper : ∀ t, a t ≤ Real.sqrt 2) (p : ℝ)

theorem timelikeCircleCoords_mem_domain (s : ℝ) :
    timelikeCircleCoords a p ha hlower hupper s ∈ domain := nullCirclePoint_mem_domain _ _

theorem timelikeCircleCoords_cosmicTime (s : ℝ) :
    cosmicTime (timelikeCircleCoords a p ha hlower hupper s) =
      timelikeTime a p ha hlower hupper s := nullCirclePoint_cosmicTime _ _

theorem timelikeCircleVelocity_eq_vector (s : ℝ) :
    timelikeCircleVelocity a p ha hlower hupper s =
      nullCircleVector (timelikeTime a p ha hlower hupper s)
        (timelikeAngle a p ha hlower hupper s)
        (timelikeTimeSpeed a p ha hlower hupper s)
        (timelikeAngleSpeed a p ha hlower hupper s) := rfl

theorem timelikeCircleCoords_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeCircleCoords a p ha hlower hupper)
      (timelikeCircleVelocity a p ha hlower hupper s) s := by
  have ht := timelikeTime_hasDerivAt ha hlower hupper p s
  have hφ := timelikeAngle_hasDerivAt ha hlower hupper p s
  have hn := (nullUnitPoint_hasDerivAt (timelikeAngle a p ha hlower hupper s)).scomp s hφ
  have h := ht.exp.smul hn
  convert h using 1 <;> first | rfl | (ext i; simp [timelikeCircleCoords,
    timelikeCircleVelocity, timelikeCircleMovingTangent, nullCirclePoint, nullCircleTangent]; ring)

theorem timelikeCircleMovingTangent_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeCircleMovingTangent a p ha hlower hupper)
      (timelikeCircleTangentVelocity a p ha hlower hupper s) s := by
  have ht := timelikeTime_hasDerivAt ha hlower hupper p s
  have hφ := timelikeAngle_hasDerivAt ha hlower hupper p s
  have hm := (nullUnitTangent_hasDerivAt (timelikeAngle a p ha hlower hupper s)).scomp s hφ
  have h := ht.exp.smul hm
  convert h using 1 <;> first | rfl | (ext i; simp [timelikeCircleCoords,
    timelikeCircleTangentVelocity, timelikeCircleMovingTangent, nullCirclePoint, nullCircleTangent]; ring)

theorem timelikeCircleVelocity_hasDerivAt (s : ℝ) :
    HasDerivAt (timelikeCircleVelocity a p ha hlower hupper)
      (timelikeCircleAcceleration a p ha hlower hupper s) s := by
  have hA : a (timelikeTime a p ha hlower hupper s) ≠ 0 := (nullWarpPositive hlower _).ne'
  have h1 := (timelikeTimeSpeed_hasDerivAt ha hlower hupper p s).smul
    (timelikeCircleCoords_hasDerivAt ha hlower hupper p s)
  have h2 := (timelikeAngleSpeed_hasDerivAt ha hlower hupper p s).smul
    (timelikeCircleMovingTangent_hasDerivAt ha hlower hupper p s)
  apply (h1.add h2).congr_deriv
  ext i
  simp [timelikeCircleVelocity, timelikeCircleAcceleration,
    timelikeCircleTangentVelocity, timelikeAngleSpeed]
  field_simp [hA]
  ring

theorem timelikeCircleCoords_deriv (s : ℝ) :
    deriv (timelikeCircleCoords a p ha hlower hupper) s =
      timelikeCircleVelocity a p ha hlower hupper s :=
  (timelikeCircleCoords_hasDerivAt ha hlower hupper p s).deriv

theorem timelikeCircleCoords_continuous : Continuous (timelikeCircleCoords a p ha hlower hupper) :=
  continuous_iff_continuousAt.mpr fun s =>
    (timelikeCircleCoords_hasDerivAt ha hlower hupper p s).continuousAt

theorem timelikeCircleCoords_zero :
    timelikeCircleCoords a p ha hlower hupper 0 = nullCirclePoint 0 0 := by
  simp only [timelikeCircleCoords, timelikeTime_zero, timelikeAngle_zero]

theorem timelikeClock_unit_relation (s : ℝ) :
    a (timelikeTime a p ha hlower hupper s) ^ 2 *
        timelikeAngleSpeed a p ha hlower hupper s ^ 2 -
      timelikeTimeSpeed a p ha hlower hupper s ^ 2 = -1 := by
  have hA : a (timelikeTime a p ha hlower hupper s) ≠ 0 := (nullWarpPositive hlower _).ne'
  have hrad := timelikeClockRadicand_pos hlower p (timelikeTime a p ha hlower hupper s)
  unfold timelikeTimeSpeed timelikeAngleSpeed
  rw [div_pow, div_pow, Real.sq_sqrt hrad.le]
  field_simp [hA] <;> ring

theorem timelikeCircleCoords_norm (s : ℝ) :
    g a (timelikeCircleCoords a p ha hlower hupper s)
      (timelikeCircleVelocity a p ha hlower hupper s)
      (timelikeCircleVelocity a p ha hlower hupper s) = -1 := by
  rw [timelikeCircleVelocity_eq_vector]
  change g a (nullCirclePoint _ _) (nullCircleVector _ _ _ _) (nullCircleVector _ _ _ _) = -1
  rw [nullCircleVector_g]
  exact timelikeClock_unit_relation ha hlower hupper p s

theorem timelikeCircleCoords_future (s : ℝ) :
    g a (timelikeCircleCoords a p ha hlower hupper s)
      (timeVector (timelikeCircleCoords a p ha hlower hupper s))
      (timelikeCircleVelocity a p ha hlower hupper s) < 0 := by
  rw [g_radial_left a _ (timelikeCircleCoords_mem_domain ha hlower hupper p s)]
  change -radialU (nullCirclePoint _ _) (nullCircleVector _ _ _ _) < 0
  rw [nullCircleVector_radialU]
  linarith [timelikeTimeSpeed_pos ha hlower hupper p s]

theorem timelikeCircleAcceleration_eq_neg_Γ (s : ℝ) :
    timelikeCircleAcceleration a p ha hlower hupper s =
      -(metric a ha (nullWarpPositive hlower)).Γ (timelikeCircleCoords a p ha hlower hupper s)
        (timelikeCircleVelocity a p ha hlower hupper s)
        (timelikeCircleVelocity a p ha hlower hupper s) := by
  change _ = -(metric a ha (nullWarpPositive hlower)).Γ
    (nullCirclePoint (timelikeTime a p ha hlower hupper s) (timelikeAngle a p ha hlower hupper s))
    (nullCircleVector (timelikeTime a p ha hlower hupper s) (timelikeAngle a p ha hlower hupper s)
      (timelikeTimeSpeed a p ha hlower hupper s) (timelikeAngleSpeed a p ha hlower hupper s))
    (nullCircleVector (timelikeTime a p ha hlower hupper s) (timelikeAngle a p ha hlower hupper s)
      (timelikeTimeSpeed a p ha hlower hupper s) (timelikeAngleSpeed a p ha hlower hupper s))
  rw [Γ_nullCircleVector]
  ext i
  simp only [timelikeCircleAcceleration, timelikeCircleCoords, timelikeCircleMovingTangent,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem isGeodesic_timelikeCircleCoords :
    (metric a ha (nullWarpPositive hlower)).IsGeodesic
      (timelikeCircleCoords a p ha hlower hupper) univ := by
  have hd : deriv (timelikeCircleCoords a p ha hlower hupper) =
      timelikeCircleVelocity a p ha hlower hupper :=
    funext (timelikeCircleCoords_deriv ha hlower hupper p)
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty,
    fun s _ => timelikeCircleCoords_mem_domain ha hlower hupper p s,
    fun s _ => ?_, fun s _ => ?_⟩
  · rw [hd]
    exact timelikeCircleCoords_hasDerivAt ha hlower hupper p s
  · rw [hd, ← timelikeCircleAcceleration_eq_neg_Γ ha hlower hupper p]
    exact timelikeCircleVelocity_hasDerivAt ha hlower hupper p s

end SingularityLab.Geometry.RadialWarp
