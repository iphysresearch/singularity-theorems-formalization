import SingularityLab.Geometry.BounceWindowCircleKinematics

/-!
# Explicit retained complete timelike and null circle curves

Coordinates are concrete sine/cosine curves with the actual inverse integral clocks. Every
derivative, domain gate and actual connection equation is verified below; no curve or ODE
certificate is assumed as a field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4 ev)
open Flrw (sdot)

noncomputable def circlePoint (t θ : ℝ) : E4 := ![t, Real.sin θ, Real.cos θ, 0]
noncomputable def circleVector (θ T W : ℝ) : E4 := ![T, Real.cos θ * W, -Real.sin θ * W, 0]
noncomputable def circleCoord (k : CircleKind) (s : ℝ) : E4 :=
  circlePoint (circleTime k s) (circleAngle k s)
noncomputable def circleCoordVelocity (k : CircleKind) (s : ℝ) : E4 :=
  circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s)
noncomputable def circleTimeAcceleration (k : CircleKind) (s : ℝ) : ℝ :=
  -(circleMomentum k ^ 2 * circleTime k s) / (1 + circleTime k s ^ 2) ^ 2
noncomputable def circleAngularAcceleration (k : CircleKind) (s : ℝ) : ℝ :=
  -(2 * circleMomentum k * circleTime k s * circleTimeVelocity k s) /
    (1 + circleTime k s ^ 2) ^ 2
noncomputable def circleCoordAcceleration (k : CircleKind) (s : ℝ) : E4 :=
  ![circleTimeAcceleration k s,
    -Real.sin (circleAngle k s) * circleAngularVelocity k s ^ 2 +
      Real.cos (circleAngle k s) * circleAngularAcceleration k s,
    -Real.cos (circleAngle k s) * circleAngularVelocity k s ^ 2 -
      Real.sin (circleAngle k s) * circleAngularAcceleration k s, 0]

theorem circlePoint_spatialSquare (t θ : ℝ) : spatialSquare (circlePoint t θ) = 1 := by
  simp [spatialSquare, sdot, circlePoint]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem circlePoint_height (t θ : ℝ) : spatialHeight (circlePoint t θ) = Real.sin θ := by
  rw [spatialHeight, circlePoint_spatialSquare]
  simp [circlePoint]
  ring

theorem circlePoint_sdot_vector (t θ T W : ℝ) :
    sdot (circlePoint t θ) (circleVector θ T W) = 0 := by
  simp [sdot, circlePoint, circleVector]
  ring

theorem circleVector_sdot_self (θ T W : ℝ) :
    sdot (circleVector θ T W) (circleVector θ T W) = W ^ 2 := by
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * W ^ 2 := by
      change (Real.cos θ * W) * (Real.cos θ * W) +
        (-Real.sin θ * W) * (-Real.sin θ * W) + 0 * 0 = _
      ring
    _ = W ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem circlePoint_metric (t θ T W : ℝ) :
    g (circlePoint t θ) (circleVector θ T W) (circleVector θ T W) =
      -T ^ 2 + (1 + t ^ 2) * W ^ 2 := by
  rw [g_apply, circleVector_sdot_self]
  dsimp only [spatialCoefficient]
  rw [circlePoint_spatialSquare]
  change -(T * T) + 4 * (1 + t ^ 2) / (1 + 1) ^ 2 * W ^ 2 = _
  ring

theorem circleCoord_mem_windowDomain (k : CircleKind) (s : ℝ) :
    circleCoord k s ∈ windowDomain := by
  constructor
  · by_cases ht : circleTime k s = -windowTime
    · right
      rw [circleCoord, circlePoint_height]
      unfold circleAngle
      rw [ht, circleCosmicAngle_neg, Real.sin_neg]
      linarith [circleCosmicAngle_positive_cap k]
    · left
      exact ht
  · by_cases ht : circleTime k s = windowTime
    · right
      rw [circleCoord, circlePoint_height]
      unfold circleAngle
      rw [ht]
      exact circleCosmicAngle_positive_cap k
    · left
      exact ht

theorem circleCoord_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleCoord k) (circleCoordVelocity k s) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact circleTime_hasDerivAt k s
  · convert (circleAngle_hasDerivAt k s).sin using 1 <;> rfl
  · convert (circleAngle_hasDerivAt k s).cos using 1 <;> rfl
  · exact hasDerivAt_const s 0

theorem circleCoord_deriv (k : CircleKind) (s : ℝ) :
    deriv (circleCoord k) s = circleCoordVelocity k s := (circleCoord_hasDerivAt k s).deriv

theorem circleCoordVelocity_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleCoordVelocity k) (circleCoordAcceleration k s) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact circleTimeVelocity_hasDerivAt k s
  · have h := ((circleAngle_hasDerivAt k s).cos).mul (circleAngularVelocity_hasDerivAt k s)
    convert h using 1 <;> first | rfl | (dsimp [circleCoordAcceleration, circleAngularAcceleration]; ring)
  · have h := ((circleAngle_hasDerivAt k s).sin.neg).mul (circleAngularVelocity_hasDerivAt k s)
    convert h using 1 <;> first | rfl | (dsimp [circleCoordAcceleration, circleAngularAcceleration]; ring)
  · exact hasDerivAt_const s 0

theorem Γ_circlePoint_zero (t θ T W : ℝ) (hz : circlePoint t θ ∈ windowDomain) :
    metric.Γ (circlePoint t θ) (circleVector θ T W) (circleVector θ T W) 0 = t * W ^ 2 := by
  rw [Γ_apply_zero hz, circlePoint_spatialSquare, circleVector_sdot_self]
  change 4 * t / (1 + 1) ^ 2 * W ^ 2 = t * W ^ 2
  norm_num

theorem Γ_circlePoint_succ (t θ T W : ℝ) (hz : circlePoint t θ ∈ windowDomain) (i : Fin 3) :
    metric.Γ (circlePoint t θ) (circleVector θ T W) (circleVector θ T W) i.succ =
      2 * t / (1 + t ^ 2) * T * circleVector θ T W i.succ +
        W ^ 2 * circlePoint t θ i.succ := by
  rw [Γ_apply_succ hz, circlePoint_spatialSquare, circleVector_sdot_self,
    circlePoint_sdot_vector]
  simp [circlePoint, circleVector]
  ring

theorem circleCoordAcceleration_eq_neg_Γ (k : CircleKind) (s : ℝ) :
    circleCoordAcceleration k s =
      -metric.Γ (circleCoord k s) (circleCoordVelocity k s) (circleCoordVelocity k s) := by
  have hz := circleCoord_mem_windowDomain k s
  have hA0 : 1 + circleTime k s ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp only [circleCoord, circleCoordVelocity] at hz ⊢
  ext i
  fin_cases i
  · change circleCoordAcceleration k s 0 = -(metric.Γ
      (circlePoint (circleTime k s) (circleAngle k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s)) 0)
    have hΓ := Γ_circlePoint_zero (circleTime k s) (circleAngle k s)
      (circleTimeVelocity k s) (circleAngularVelocity k s) hz
    refine Eq.trans ?_ (congrArg (fun r : ℝ => -r) hΓ.symm)
    dsimp [circleCoordAcceleration, circleTimeAcceleration, circleAngularVelocity]
    field_simp [hA0]
  · change circleCoordAcceleration k s 1 = -(metric.Γ
      (circlePoint (circleTime k s) (circleAngle k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s)) 1)
    have hΓ := Γ_circlePoint_succ (circleTime k s) (circleAngle k s)
      (circleTimeVelocity k s) (circleAngularVelocity k s) hz 0
    refine Eq.trans ?_ (congrArg (fun r : ℝ => -r) hΓ.symm)
    simp [circleCoordAcceleration, circlePoint, circleVector, circleAngularAcceleration,
      circleAngularVelocity]
    field_simp [hA0]
  · change circleCoordAcceleration k s 2 = -(metric.Γ
      (circlePoint (circleTime k s) (circleAngle k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s)) 2)
    have hΓ := Γ_circlePoint_succ (circleTime k s) (circleAngle k s)
      (circleTimeVelocity k s) (circleAngularVelocity k s) hz 1
    refine Eq.trans ?_ (congrArg (fun r : ℝ => -r) hΓ.symm)
    simp [circleCoordAcceleration, circlePoint, circleVector, circleAngularAcceleration,
      circleAngularVelocity]
    field_simp [hA0]
    ring
  · change circleCoordAcceleration k s 3 = -(metric.Γ
      (circlePoint (circleTime k s) (circleAngle k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s))
      (circleVector (circleAngle k s) (circleTimeVelocity k s) (circleAngularVelocity k s)) 3)
    have hΓ := Γ_circlePoint_succ (circleTime k s) (circleAngle k s)
      (circleTimeVelocity k s) (circleAngularVelocity k s) hz 2
    refine Eq.trans ?_ (congrArg (fun r : ℝ => -r) hΓ.symm)
    simp [circleCoordAcceleration, circlePoint, circleVector]

theorem circleCoord_isGeodesic (k : CircleKind) : metric.IsGeodesic (circleCoord k) univ := by
  have hd : deriv (circleCoord k) = circleCoordVelocity k := funext (circleCoord_deriv k)
  refine ⟨isOpen_univ, isPreconnected_univ, Set.univ_nonempty,
    fun s _ => circleCoord_mem_windowDomain k s, fun s _ => ?_, fun s _ => ?_⟩
  · rw [hd]
    exact circleCoord_hasDerivAt k s
  · rw [hd]
    rw [← circleCoordAcceleration_eq_neg_Γ]
    exact circleCoordVelocity_hasDerivAt k s

theorem circleCoord_norm (k : CircleKind) (s : ℝ) :
    g (circleCoord k s) (circleCoordVelocity k s) (circleCoordVelocity k s) = -circleEnergy k := by
  rw [circleCoord, circleCoordVelocity, circlePoint_metric]
  dsimp [circleTimeVelocity, circleAngularVelocity]
  rw [circleLapse_sq]
  field_simp [(show 1 + circleTime k s ^ 2 ≠ 0 from ne_of_gt (by positivity))]
  ring

/-- The actual retained curve into the same open-subtype spacetime, on all affine times. -/
noncomputable def completeCircle (k : CircleKind) (s : ℝ) : Window :=
  ⟨circleCoord k s, circleCoord_mem_windowDomain k s⟩

theorem completeCircle_coordinates (k : CircleKind) (s : ℝ) :
    (completeCircle k s : E4) = circleCoord k s := rfl

theorem completeCircle_isSpacetimeGeodesic (k : CircleKind) :
    spacetime.IsSpacetimeGeodesic (completeCircle k) univ := by
  apply spacetime_geodesic_iff.mpr
  exact circleCoord_isGeodesic k

theorem completeCircle_velocity (k : CircleKind) (s : ℝ) :
    vel (E := E4) (completeCircle k) s = circleCoordVelocity k s := by
  rw [spacetime_vel]
  exact circleCoord_deriv k s

theorem completeCircle_norm (k : CircleKind) (s : ℝ) :
    spacetime.gA (completeCircle k) (vel (completeCircle k)) (vel (completeCircle k)) s =
      -circleEnergy k := by
  change g (circleCoord k s) (vel (completeCircle k) s) (vel (completeCircle k) s) = _
  rw [completeCircle_velocity]
  exact circleCoord_norm k s

theorem completeCircle_future (k : CircleKind) (s : ℝ) :
    spacetime.IsFutureVec (completeCircle k s) (vel (completeCircle k) s) := by
  apply (spacetime_isFutureVec_iff _ _).mpr
  rw [completeCircle_velocity]
  change 0 < circleTimeVelocity k s
  exact circleLapse_pos k (circleTime k s)

theorem completeCircle_velocity_ne_zero (k : CircleKind) (s : ℝ) :
    vel (E := E4) (completeCircle k) s ≠ 0 := by
  intro hzero
  have hp := (spacetime_isFutureVec_iff _ _).mp (completeCircle_future k s)
  simp [hzero] at hp

theorem completeCircle_cCone (k : CircleKind) (s : ℝ) :
    spacetime.CCone (completeCircle k s) (vel (completeCircle k) s) := by
  refine ⟨completeCircle_velocity_ne_zero k s, ?_, completeCircle_future k s⟩
  change spacetime.gA (completeCircle k) (vel (completeCircle k)) (vel (completeCircle k)) s ≤ 0
  rw [completeCircle_norm]
  cases k <;> norm_num [circleEnergy]

/-- A concrete complete future timelike test in the frozen test class. -/
theorem completeTimelikeCircle_line :
    P07PlusSpec.IsCompleteTimelikeLine spacetime (completeCircle .timelike) := by
  refine ⟨completeCircle_isSpacetimeGeodesic _, fun s => ⟨?_, completeCircle_future _ s⟩⟩
  change spacetime.gA (completeCircle .timelike) (vel (completeCircle .timelike))
    (vel (completeCircle .timelike)) s < 0
  rw [completeCircle_norm]
  norm_num [circleEnergy]

/-- A concrete complete nonzero future null test in the original frozen definition. -/
theorem completeNullCircle_line :
    P07PlusSpec.IsCompleteNullLine spacetime (completeCircle .null) := by
  refine ⟨completeCircle_isSpacetimeGeodesic _, completeCircle_cCone _, fun s => ?_⟩
  simpa only [circleEnergy, neg_zero] using completeCircle_norm .null s

theorem completeTimelikeFamily_nonempty : P07PlusSpec.P07PlusNonemptyTimelike spacetime :=
  ⟨completeCircle .timelike, completeTimelikeCircle_line⟩

theorem completeNullFamily_nonempty : P07PlusSpec.P07PlusNonemptyNull spacetime :=
  ⟨completeCircle .null, completeNullCircle_line⟩

/-- Both complete families belong to this one actual spacetime. -/
theorem completeFamilies_same_spacetime :
    P07PlusSpec.P07PlusNonemptyTimelike spacetime ∧ P07PlusSpec.P07PlusNonemptyNull spacetime :=
  ⟨completeTimelikeFamily_nonempty, completeNullFamily_nonempty⟩

/-- Actual negative Ricci occurs on the very same explicit complete timelike test. -/
theorem completeTimelikeCircle_ricci_zero : spacetime.ricA (completeCircle .timelike) 0 = -3 := by
  rw [spacetime_ricA]
  change metric.ricci (circleCoord .timelike 0)
    (deriv (circleCoord .timelike) 0) (deriv (circleCoord .timelike) 0) = -3
  rw [circleCoord_deriv]
  apply ricci_unit_at_bounce (circleCoord_mem_windowDomain .timelike 0)
    (circleCoordVelocity .timelike 0)
  · change circleTime .timelike 0 = 0
    exact circleTime_zero _
  · simpa only [circleEnergy] using circleCoord_norm .timelike 0

theorem negativeRicciOnCompleteTimelikeTest : P07PlusSpec.P07PlusNegativeRicciOnTestLine spacetime :=
  ⟨completeCircle .timelike, Or.inl completeTimelikeCircle_line, 0,
    by rw [completeTimelikeCircle_ricci_zero]; norm_num⟩

end SingularityLab.Geometry.BounceWindow
