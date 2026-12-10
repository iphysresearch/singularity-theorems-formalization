import SingularityLab.Geometry.RadialWarpNullKinematics
import SingularityLab.Geometry.RadialWarpChronology

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

/-- General α/β, before using the null relation. -/
theorem Γ_nullCircleVector (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (t θ α β : ℝ) :
    (metric a ha hpos).Γ (nullCirclePoint t θ) (nullCircleVector t θ α β)
      (nullCircleVector t θ α β) =
    ((1 + a t * deriv a t) * β ^ 2 - α ^ 2) • nullCirclePoint t θ +
      (2 * (deriv a t / a t - 1) * α * β) • nullCircleTangent t θ := by
  rw [Γ_eq ha hpos (nullCirclePoint_mem_domain t θ)]
  simp only [Gam, nullCircleVector_radialU, nullCircleVector_angularQ,
    hubble, warpPrime, warpValue, nullCirclePoint_cosmicTime]
  ext i
  simp only [nullCircleVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Positivity is proved from the clock's existing lower bound. -/
theorem nullWarpPositive {a : ℝ → ℝ} (hlower : ∀ t, 1 ≤ a t) : ∀ t, 0 < a t :=
  fun t => lt_of_lt_of_le zero_lt_one (hlower t)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem nullCircleAcceleration_eq_neg_Γ (s : ℝ) :
    nullCircleAcceleration a ha hlower s =
      -(metric a ha (nullWarpPositive hlower)).Γ (nullCircleCoords a ha hlower s)
        (nullCircleVelocity a ha hlower s) (nullCircleVelocity a ha hlower s) := by
  have hA : a (nullTime a ha hlower s) ≠ 0 := (nullWarpPositive hlower _).ne'
  change _ = -(metric a ha (nullWarpPositive hlower)).Γ
    (nullCirclePoint (nullTime a ha hlower s) (nullAngle a ha hlower s))
    (nullCircleVector (nullTime a ha hlower s) (nullAngle a ha hlower s)
      (nullTimeSpeed a ha hlower s) (nullAngleSpeed a ha hlower s))
    (nullCircleVector (nullTime a ha hlower s) (nullAngle a ha hlower s)
      (nullTimeSpeed a ha hlower s) (nullAngleSpeed a ha hlower s))
  rw [Γ_nullCircleVector]
  ext i
  simp only [nullCircleAcceleration, nullCircleCoords, nullCircleMovingTangent,
    nullAngleSpeed, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hA] <;> ring

theorem isGeodesic_nullCircleCoords :
    (metric a ha (nullWarpPositive hlower)).IsGeodesic (nullCircleCoords a ha hlower) univ := by
  have hd : deriv (nullCircleCoords a ha hlower) = nullCircleVelocity a ha hlower :=
    funext (nullCircleCoords_deriv ha hlower)
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty,
    fun s _ => nullCircleCoords_mem_domain ha hlower s, fun s _ => ?_, fun s _ => ?_⟩
  · rw [hd]
    exact nullCircleCoords_hasDerivAt ha hlower s
  · rw [hd, ← nullCircleAcceleration_eq_neg_Γ ha hlower]
    exact nullCircleVelocity_hasDerivAt ha hlower s

noncomputable def completeNullCircle (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : Carrier :=
  ⟨nullCircleCoords a ha hlower s, nullCircleCoords_mem_domain ha hlower s⟩

theorem completeNullCircle_val (s : ℝ) :
    (completeNullCircle a ha hlower s : E4) = nullCircleCoords a ha hlower s := rfl

theorem completeNullCircle_isSpacetimeGeodesic :
    (spacetime a ha (nullWarpPositive hlower)).IsSpacetimeGeodesic
      (completeNullCircle a ha hlower) univ :=
  (spacetime_geodesic_iff a ha (nullWarpPositive hlower)).mpr (isGeodesic_nullCircleCoords ha hlower)

theorem completeNullCircle_isMaximal :
    (spacetime a ha (nullWarpPositive hlower)).IsMaximalSpacetimeGeodesic
      (completeNullCircle a ha hlower) univ :=
  ⟨completeNullCircle_isSpacetimeGeodesic ha hlower, fun _ _ _ _ _ => subset_univ _⟩

theorem completeNullCircle_vel (s : ℝ) :
    vel (E := E4) (completeNullCircle a ha hlower) s = nullCircleVelocity a ha hlower s := by
  rw [spacetime_vel]
  exact nullCircleCoords_deriv ha hlower s

theorem completeNullCircle_norm (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).gA (completeNullCircle a ha hlower)
      (vel (E := E4) (completeNullCircle a ha hlower))
      (vel (E := E4) (completeNullCircle a ha hlower)) s = 0 := by
  unfold LorentzSpacetime.gA
  rw [spacetime_g, completeNullCircle_vel]
  exact nullCircleCoords_norm ha hlower s

theorem completeNullCircle_future (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).IsFutureVec (completeNullCircle a ha hlower s)
      (vel (E := E4) (completeNullCircle a ha hlower) s) := by
  apply (spacetime_isFutureVec_iff a ha (nullWarpPositive hlower) _ _).mpr
  rw [completeNullCircle_vel]
  change 0 < radialU (nullCirclePoint _ _) (nullCircleVector _ _ _ _)
  rw [nullCircleVector_radialU]
  exact nullTimeSpeed_pos ha hlower s

theorem completeNullCircle_vel_ne_zero (s : ℝ) :
    vel (E := E4) (completeNullCircle a ha hlower) s ≠ 0 := by
  intro hzero
  have hpos := (spacetime_isFutureVec_iff a ha (nullWarpPositive hlower) _ _).mp
    (completeNullCircle_future ha hlower s)
  simp [hzero, radialU, edot] at hpos

theorem completeNullCircle_cCone (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).CCone (completeNullCircle a ha hlower s)
      (vel (E := E4) (completeNullCircle a ha hlower) s) := by
  refine ⟨completeNullCircle_vel_ne_zero ha hlower s, ?_, completeNullCircle_future ha hlower s⟩
  change (spacetime a ha (nullWarpPositive hlower)).gA (completeNullCircle a ha hlower)
    (vel (E := E4) (completeNullCircle a ha hlower))
    (vel (E := E4) (completeNullCircle a ha hlower)) s ≤ 0
  rw [completeNullCircle_norm ha hlower] <;> norm_num

theorem completeNullCircle_test :
    P07PlusSpec.IsCompleteNullLine (spacetime a ha (nullWarpPositive hlower))
      (completeNullCircle a ha hlower) :=
  ⟨completeNullCircle_isSpacetimeGeodesic ha hlower,
    completeNullCircle_cCone ha hlower, completeNullCircle_norm ha hlower⟩

theorem spacetime_nonemptyNull :
    P07PlusSpec.P07PlusNonemptyNull (spacetime a ha (nullWarpPositive hlower)) :=
  ⟨completeNullCircle a ha hlower, completeNullCircle_test ha hlower⟩

theorem collarSpacetime_nonemptyNull : P07PlusSpec.P07PlusNonemptyNull collarSpacetime := by
  simpa only [collarSpacetime] using
    (spacetime_nonemptyNull collarWarp_contDiff (fun t => (collarWarp_bounds t).1))

end SingularityLab.Geometry.RadialWarp
