import SingularityLab.Geometry.RadialWarpControlTargetL1
import SingularityLab.Geometry.RadialWarpControlledAxisBlend
import SingularityLab.Geometry.AverageIntegralBridge

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Filter Topology MeasureTheory
open ControlProfile MatrixODE
open Minkowski (E4)

theorem warpLower (t : ℝ) : 1 ≤ collarWarp t := (collarWarp_bounds t).1
noncomputable def affineClock : ℝ ≃ₜ ℝ := nullAffineClock collarWarp collarWarp_contDiff warpLower
noncomputable def nullLine : ℝ → OpenMetric.Carrier metric :=
  Tube.completeNull collarWarp_contDiff warpLower Q_contDiff L_contDiff

theorem nullLine_test : P07PlusSpec.IsCompleteNullLine spacetime nullLine :=
  Tube.completeNull_test collarWarp_contDiff warpLower Q_contDiff L_contDiff

theorem nullLine_isMaximal : spacetime.IsMaximalSpacetimeGeodesic nullLine univ :=
  Tube.completeNull_isMaximal collarWarp_contDiff warpLower Q_contDiff L_contDiff

noncomputable def cosmicRicciError (t : ℝ) : ℝ :=
  (1 - blend t) * (2 * nullPointTidalScalar collarWarp t - (targetK (affineClock t)).trace)

private theorem tidalScalar_continuous : Continuous (nullPointTidalScalar collarWarp) := by
  have he : nullPointTidalScalar collarWarp =
      fun t => cTrace collarWarp t / (2 * collarWarp t ^ 2) :=
    funext (nullPointTidalScalar_eq_cTrace warpLower)
  rw [he]
  exact (cTrace_contDiff collarWarp_contDiff warpLower).continuous.div
    (continuous_const.mul (collarWarp_contDiff.continuous.pow 2))
    (fun t => mul_ne_zero (by norm_num) (pow_ne_zero 2 (collarWarp_pos t).ne'))

theorem cosmicRicciError_continuous : Continuous cosmicRicciError :=
  (continuous_const.sub blend_contDiff.continuous).mul
    ((continuous_const.mul tidalScalar_continuous).sub
      (targetK_trace_continuous.comp affineClock.continuous))

theorem cosmicRicciError_hasCompactSupport : HasCompactSupport cosmicRicciError := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro t ht
  have hsq : 9 / 256 ≤ t ^ 2 := by
    by_contra hn
    have hsmall : t ^ 2 < 9 / 256 := lt_of_not_ge hn
    apply ht
    constructor
    · nlinarith [sq_nonneg (t + 1)]
    · nlinarith [sq_nonneg (t - 1)]
  unfold cosmicRicciError
  rw [blend_one hsq]
  ring

theorem nullLine_ricA_eq (s : ℝ) :
    spacetime.ricA nullLine s = (targetK s).trace + cosmicRicciError (affineClock.symm s) := by
  let t := nullTime collarWarp collarWarp_contDiff warpLower s
  have hclock : affineClock t = s := affineClock.apply_symm_apply s
  have hr := controlledMetric_ricci_null collarWarp_contDiff warpLower t
    (nullAngle collarWarp collarWarp_contDiff warpLower s)
  rw [Tube.metric_ricci_null] at hr
  change _ = (1 - blend t) * (2 * nullPointTidalScalar collarWarp t) +
    blend t * (targetK (affineClock t)).trace at hr
  rw [hclock] at hr
  calc
    spacetime.ricA nullLine s =
        (1 - blend t) * (2 * nullPointTidalScalar collarWarp t) + blend t * (targetK s).trace := by
      change (Tube.spacetime collarWarp_contDiff (nullWarpPositive warpLower) Q_contDiff L_contDiff).ricA
        (Tube.completeNull collarWarp_contDiff warpLower Q_contDiff L_contDiff) s = _
      rw [Tube.completeNull_ricA]
      exact hr
    _ = _ := by
      change _ = (targetK s).trace + cosmicRicciError t
      unfold cosmicRicciError
      rw [hclock]
      ring

theorem nullLine_ricA_continuous : Continuous (spacetime.ricA nullLine) := by
  have he : spacetime.ricA nullLine = fun s =>
      (targetK s).trace + cosmicRicciError (affineClock.symm s) := funext nullLine_ricA_eq
  rw [he]
  exact targetK_trace_continuous.add (cosmicRicciError_continuous.comp affineClock.symm.continuous)

theorem nullLine_ricA_integrable : Integrable (spacetime.ricA nullLine) := by
  have hc : HasCompactSupport (fun s => cosmicRicciError (affineClock.symm s)) :=
    cosmicRicciError_hasCompactSupport.comp_homeomorph affineClock.symm
  have hi : Integrable (fun s => cosmicRicciError (affineClock.symm s)) :=
    (cosmicRicciError_continuous.comp affineClock.symm.continuous).integrable_of_hasCompactSupport hc
  have hs : Integrable (fun s => (targetK s).trace + cosmicRicciError (affineClock.symm s)) :=
    targetK_trace_integrable.add hi
  exact hs.congr (Filter.Eventually.of_forall fun s => (nullLine_ricA_eq s).symm)

theorem nullLine_ricA_neg (s : ℝ) : spacetime.ricA nullLine s < 0 := by
  have hn := Tube.completeNull_norm collarWarp_contDiff warpLower Q_contDiff L_contDiff s
  change metric.g (nullCircleCoords collarWarp collarWarp_contDiff warpLower s)
    (deriv (nullCircleCoords collarWarp collarWarp_contDiff warpLower) s)
    (deriv (nullCircleCoords collarWarp collarWarp_contDiff warpLower) s) = 0 at hn
  rw [nullCircleCoords_deriv, nullCircleVelocity_eq_pointK] at hn
  have hk := Tube.completeNull_vel_ne_zero collarWarp_contDiff warpLower Q_contDiff L_contDiff s
  rw [Tube.completeNull_vel, nullCircleVelocity_eq_pointK] at hk
  change metric.ricci (nullCircleCoords collarWarp collarWarp_contDiff warpLower s)
    (deriv (nullCircleCoords collarWarp collarWarp_contDiff warpLower) s)
    (deriv (nullCircleCoords collarWarp collarWarp_contDiff warpLower) s) < 0
  rw [nullCircleCoords_deriv, nullCircleVelocity_eq_pointK]
  exact metric_axis_ricci_neg _ _ _ hk hn.le

theorem nullLine_ricA_total_neg : (∫ s : ℝ, spacetime.ricA nullLine s) < 0 := by
  have hp : 0 < ∫ s : ℝ, -spacetime.ricA nullLine s :=
    integral_pos_of_integrable_nonneg_nonzero nullLine_ricA_continuous.neg
      nullLine_ricA_integrable.neg (fun s => (neg_pos.mpr (nullLine_ricA_neg s)).le)
      (ne_of_gt (neg_pos.mpr (nullLine_ricA_neg 0)))
  rw [integral_neg] at hp
  linarith

/-- The same actual complete line refutes the frozen all-null-lines condition.
Only this line's L1 theorem is used, not an all-lines integrability assumption. -/
theorem not_NewFixed : ¬ P07PlusSpec.NewFixed spacetime := by
  intro h
  have hc := nullLine_test
  have hh := h.2 nullLine hc.1 hc.2.1 hc.2.2
  have hp := (twoSidedHalfPlateauAverage_iff nullLine_ricA_integrable).mp hh 0
  have he := total_eq_pastPart_add_futurePart nullLine_ricA_integrable 0
  have hn : total (spacetime.ricA nullLine) < 0 := nullLine_ricA_total_neg
  rw [he] at hn
  linarith [hp.1, hp.2]

end SingularityLab.Geometry.RadialWarp.ControlledTube
