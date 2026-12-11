import SingularityLab.Geometry.RadialWarpNullScreenPoint
import SingularityLab.Geometry.AlongODE
import SingularityLab.Geometry.C2AlongBridge

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4)

/-- Whole-function equality is needed before differentiating rep. -/
theorem rep_chart_id (γ : ℝ → Carrier) (V : ℝ → E4) : rep chart γ V = V := by
  funext s
  unfold rep
  rw [chartAt_eq, trD_self (e := chart) (x := γ s)
    (by rw [chart_source]; exact mem_univ _)]
  rfl

theorem covDA_coordinate (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (γ : ℝ → Carrier) (V : ℝ → E4) (s : ℝ) :
    (spacetime a ha hpos).covDA γ V s = deriv V s +
      (metric a ha hpos).Γ (γ s : E4) (deriv (fun u => (γ u : E4)) s) (V s) := by
  unfold LorentzSpacetime.covDA
  rw [chartAt_eq, rep_chart_id]
  rfl

noncomputable def nullScreenField (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (i : Fin 2) (s : ℝ) : E4 :=
  nullPointScreen a (nullTime a ha hlower s) i
noncomputable def nullCompanionField (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  nullPointL a (nullTime a ha hlower s) (nullAngle a ha hlower s)
noncomputable def nullCompanionDerivative (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (s : ℝ) : E4 :=
  ((Real.sqrt 2)⁻¹ * (deriv a (nullTime a ha hlower s) * nullTimeSpeed a ha hlower s +
    a (nullTime a ha hlower s) * nullTimeSpeed a ha hlower s + nullAngleSpeed a ha hlower s)) •
      nullCircleCoords a ha hlower s

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem nullScreenField_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (nullScreenField a ha hlower i)
      (((1 - deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s)) *
        nullTimeSpeed a ha hlower s) • nullScreenField a ha hlower i s) s := by
  have hA : a (nullTime a ha hlower s) ≠ 0 := (nullWarpPositive hlower _).ne'
  have h := ((nullTime_hasDerivAt ha hlower s).exp.div
    (nullTime_warp_hasDerivAt ha hlower s) hA).smul_const (nullScreenAxis i)
  convert h using 1 <;> first | rfl | (ext j; simp [nullScreenField, nullPointScreen]; field_simp [hA] <;> ring)

theorem Γ_nullScreenField (i : Fin 2) (s : ℝ) :
    (metric a ha (nullWarpPositive hlower)).Γ (nullCircleCoords a ha hlower s)
      (nullCircleVelocity a ha hlower s) (nullScreenField a ha hlower i s) =
      (((deriv a (nullTime a ha hlower s) / a (nullTime a ha hlower s) - 1) *
        nullTimeSpeed a ha hlower s) • nullScreenField a ha hlower i s) := by
  have huK : radialU (nullCircleCoords a ha hlower s) (nullCircleVelocity a ha hlower s) =
      nullTimeSpeed a ha hlower s := nullCircleVector_radialU _ _ _ _
  have huE : radialU (nullCircleCoords a ha hlower s) (nullScreenField a ha hlower i s) = 0 :=
    nullPointScreen_u a _ _ i
  have hq : angularQ (nullCircleCoords a ha hlower s)
      (nullCircleVelocity a ha hlower s) (nullScreenField a ha hlower i s) = 0 := by
    rw [angularQ_symm]
    exact nullPointScreen_q_k a _ _ i
  rw [Γ_eq ha (nullWarpPositive hlower) (nullCircleCoords_mem_domain ha hlower s)]
  simp only [Gam, huK, huE, hq, zero_smul, add_zero, zero_mul, mul_zero, sub_zero]
  simp only [hubble, warpPrime, warpValue, nullCircleCoords_cosmicTime, smul_smul]

theorem nullScreenField_parallel (i : Fin 2) :
    (spacetime a ha (nullWarpPositive hlower)).IsParallelAlong
      (completeNullCircle a ha hlower) (nullScreenField a ha hlower i) univ := by
  intro s _
  refine ⟨?_, ?_⟩
  · rw [chartAt_eq, rep_chart_id]
    exact (nullScreenField_hasDerivAt ha hlower i s).differentiableAt
  · rw [covDA_coordinate, (nullScreenField_hasDerivAt ha hlower i s).deriv]
    change _ + (metric a ha (nullWarpPositive hlower)).Γ (nullCircleCoords a ha hlower s)
      (deriv (nullCircleCoords a ha hlower) s) (nullScreenField a ha hlower i s) = 0
    rw [nullCircleCoords_deriv ha hlower, Γ_nullScreenField ha hlower]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

theorem nullCompanionField_hasDerivAt (s : ℝ) :
    HasDerivAt (nullCompanionField a ha hlower) (nullCompanionDerivative a ha hlower s) s := by
  have hA : a (nullTime a ha hlower s) ≠ 0 := (nullWarpPositive hlower _).ne'
  have h := (((nullTime_warp_hasDerivAt ha hlower s).smul
    (nullCircleCoords_hasDerivAt ha hlower s)).sub
    (nullCircleMovingTangent_hasDerivAt ha hlower s)).const_smul ((Real.sqrt 2)⁻¹)
  convert h using 1 <;> first | rfl | (ext j; simp [nullCompanionField, nullCompanionDerivative, nullPointL, nullCircleVelocity, nullCircleTangentVelocity, nullAngleSpeed]; field_simp [hA] <;> ring)

/-- Actual point contractions of l before the connection calculation. -/
theorem nullPointL_u (t θ : ℝ) :
    radialU (nullCirclePoint t θ) (nullPointL a t θ) = (Real.sqrt 2)⁻¹ * a t := by
  rw [← radialUForm_apply]
  simp [nullPointL, map_smul, map_sub, radialUForm_apply,
    radialU_self (nullCirclePoint_mem_domain t θ), nullCircleTangent_radialU, smul_eq_mul]

theorem nullPointL_q_k (t θ : ℝ) :
    angularQ (nullCirclePoint t θ) (nullPointL a t θ) (nullPointK a t θ) =
      -(Real.sqrt 2)⁻¹ * ((Real.sqrt 2 * a t)⁻¹ / a t) := by
  rw [← angularRightForm_apply]
  simp only [nullPointL, map_smul, map_sub, angularRightForm_apply, smul_eq_mul,
    angularQ_radial (nullCirclePoint_mem_domain t θ)]
  rw [angularQ_symm _ (nullCircleTangent t θ)]
  simp [nullPointK, nullCircleVector_angular_left,
    angularQ_radial (nullCirclePoint_mem_domain t θ), nullCircleTangent_angularQ] <;> ring

theorem Γ_nullCompanionField (s : ℝ) :
    (metric a ha (nullWarpPositive hlower)).Γ (nullCircleCoords a ha hlower s)
      (nullCircleVelocity a ha hlower s) (nullCompanionField a ha hlower s) =
      -nullCompanionDerivative a ha hlower s := by
  have hA : a (nullTime a ha hlower s) ≠ 0 := (nullWarpPositive hlower _).ne'
  have huK : radialU (nullCircleCoords a ha hlower s) (nullCircleVelocity a ha hlower s) =
      nullTimeSpeed a ha hlower s := nullCircleVector_radialU _ _ _ _
  have huL : radialU (nullCircleCoords a ha hlower s) (nullCompanionField a ha hlower s) =
      (Real.sqrt 2)⁻¹ * a (nullTime a ha hlower s) := nullPointL_u _ _
  have hq : angularQ (nullCircleCoords a ha hlower s)
      (nullCircleVelocity a ha hlower s) (nullCompanionField a ha hlower s) =
      -(Real.sqrt 2)⁻¹ * nullAngleSpeed a ha hlower s := by
    rw [angularQ_symm]
    exact nullPointL_q_k _ _
  rw [Γ_eq ha (nullWarpPositive hlower) (nullCircleCoords_mem_domain ha hlower s)]
  simp only [Gam, huK, huL, hq]
  simp only [hubble, warpPrime, warpValue, nullCircleCoords_cosmicTime]
  ext j
  simp only [nullCompanionDerivative, nullCompanionField, nullPointL, nullCircleVelocity,
    nullCircleCoords, nullCircleMovingTangent, nullAngleSpeed, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp [hA] <;> ring

theorem nullCompanionField_parallel :
    (spacetime a ha (nullWarpPositive hlower)).IsParallelAlong
      (completeNullCircle a ha hlower) (nullCompanionField a ha hlower) univ := by
  intro s _
  refine ⟨?_, ?_⟩
  · rw [chartAt_eq, rep_chart_id]
    exact (nullCompanionField_hasDerivAt ha hlower s).differentiableAt
  · rw [covDA_coordinate, (nullCompanionField_hasDerivAt ha hlower s).deriv]
    change _ + (metric a ha (nullWarpPositive hlower)).Γ (nullCircleCoords a ha hlower s)
      (deriv (nullCircleCoords a ha hlower) s) (nullCompanionField a ha hlower s) = 0
    rw [nullCircleCoords_deriv ha hlower, Γ_nullCompanionField ha hlower]
    exact add_neg_cancel _

end SingularityLab.Geometry.RadialWarp
