import SingularityLab.Geometry.RadialWarpTubeCurvature
import SingularityLab.Geometry.RadialWarpControlTraces

/-! Actual axis curvature for the prescribed control matrices. This evaluates
the constructed Tube metric, rather than prescribing its curvature as data. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open Matrix

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

include hlower in
theorem nullPointTidalScalar_eq_cTrace (t : ℝ) :
    nullPointTidalScalar a t = cTrace a t / (2 * a t ^ 2) := by
  have hn : a t ≠ 0 := (lt_of_lt_of_le zero_lt_one (hlower t)).ne'
  unfold nullPointTidalScalar cTrace bRatio aRatio
  field_simp [hn] <;> ring

theorem qControl_symm (t : ℝ) :
    (qControl a ha hlower t).transpose = qControl a ha hlower t := by
  simp only [qControl, Matrix.transpose_smul, qStar_symm]
theorem lControl_symm (t : ℝ) :
    (lControl a ha hlower t).transpose = lControl a ha hlower t := by
  simp only [lControl, Matrix.transpose_smul, lStar_symm]

theorem qControl_trace (t : ℝ) :
    (qControl a ha hlower t).trace = blend t * (-controlP a ha hlower t - cTrace a t) := by
  simp [qControl, Matrix.trace_smul, qStar_trace, smul_eq_mul]

theorem controlledMetric_tidal (t φ : ℝ) :
    quadraticPointTidal
      (Tube.metric a ha (nullWarpPositive hlower) (qControl a ha hlower) (lControl a ha hlower)
        (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)) a t φ =
      ((1 - blend t) * nullPointTidalScalar a t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        blend t • targetK (nullAffineClock a ha hlower t) := by
  rw [Tube.metric_tidal, qControl_symm]
  have hn : a t ≠ 0 := (lt_of_lt_of_le zero_lt_one (hlower t)).ne'
  rw [nullPointTidalScalar_eq_cTrace hlower]
  ext i j
  simp only [qControl, qStar, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hn]
  ring

theorem controlledMetric_ricci_null (t φ : ℝ) :
    (Tube.metric a ha (nullWarpPositive hlower) (qControl a ha hlower) (lControl a ha hlower)
      (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)).ricci (nullCirclePoint t φ)
        (nullPointK a t φ) (nullPointK a t φ) =
      (1 - blend t) * (2 * nullPointTidalScalar a t) +
        blend t * (targetK (nullAffineClock a ha hlower t)).trace := by
  rw [Tube.metric_ricci_null, qControl_trace, nullPointTidalScalar_eq_cTrace hlower]
  unfold controlP
  have hn : a t ≠ 0 := (lt_of_lt_of_le zero_lt_one (hlower t)).ne'
  field_simp [hn]
  ring

theorem controlledMetric_tidal_outer {t : ℝ} (ht : 9 / 256 ≤ t ^ 2) (φ : ℝ) :
    quadraticPointTidal
      (Tube.metric a ha (nullWarpPositive hlower) (qControl a ha hlower) (lControl a ha hlower)
        (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)) a t φ =
      targetK (nullAffineClock a ha hlower t) := by
  rw [controlledMetric_tidal ha hlower, blend_one ht]
  simp

theorem controlledMetric_ricci_null_outer_neg {t : ℝ} (ht : 9 / 256 ≤ t ^ 2) (φ : ℝ) :
    (Tube.metric a ha (nullWarpPositive hlower) (qControl a ha hlower) (lControl a ha hlower)
      (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)).ricci (nullCirclePoint t φ)
        (nullPointK a t φ) (nullPointK a t φ) < 0 := by
  rw [controlledMetric_ricci_null ha hlower, blend_one ht]
  simpa using targetK_trace_neg (nullAffineClock a ha hlower t)

end SingularityLab.Geometry.RadialWarp.ControlProfile
