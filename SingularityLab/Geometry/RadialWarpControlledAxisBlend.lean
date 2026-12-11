import SingularityLab.Geometry.RadialWarpStarRicciConsumer
import SingularityLab.Geometry.RadialWarpCollarInnerRicciBound
import SingularityLab.Geometry.RadialWarpControlledSpacetime

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem controlledMetric_ricci_axis_blend (t φ : ℝ) (V : E4) :
    (Tube.metric a ha (nullWarpPositive hlower) (qControl a ha hlower) (lControl a ha hlower)
      (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)).ricci (nullCirclePoint t φ) V V =
      (1 - blend t) * (RadialWarp.metric a ha (nullWarpPositive hlower)).ricci (nullCirclePoint t φ) V V +
        blend t * (RicciControl.starMetric a ha hlower).ricci (nullCirclePoint t φ) V V := by
  have h1 := Tube.metric_ricci_all ha (nullWarpPositive hlower)
    (qControl_contDiff ha hlower) (lControl_contDiff ha hlower) t φ V
  simp only [qControl, lControl, Matrix.trace_smul, smul_eq_mul] at h1
  have h2 := Tube.metric_ricci_all ha (nullWarpPositive hlower)
    (qStar_contDiff ha hlower) (lStar_contDiff ha hlower) t φ V
  change _ - _ = _ at h2
  change _ = (1 - blend t) * _ + blend t * _
  dsimp only [RicciControl.starMetric]
  linear_combination h1 - blend t * h2

end SingularityLab.Geometry.RadialWarp.ControlProfile

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Minkowski (E4)
open ControlProfile

theorem metric_axis_ricci_neg (t φ : ℝ) (V : E4) (hV : V ≠ 0)
    (hcausal : metric.g (nullCirclePoint t φ) V V ≤ 0) :
    metric.ricci (nullCirclePoint t φ) V V < 0 := by
  let ha := collarWarp_contDiff
  let hlower : ∀ t, 1 ≤ collarWarp t := fun t => (collarWarp_bounds t).1
  have hc0 : g collarWarp (nullCirclePoint t φ) V V ≤ 0 := by
    change (Tube.metric collarWarp ha collarWarp_pos Q L Q_contDiff L_contDiff).g
      (nullCirclePoint t φ) V V ≤ 0 at hcausal
    rw [(Tube.metric_axis_firstJet ha collarWarp_pos Q_contDiff L_contDiff t φ).1] at hcausal
    exact hcausal
  have hcs : (RicciControl.starMetric collarWarp ha hlower).g (nullCirclePoint t φ) V V ≤ 0 := by
    change (Tube.metric collarWarp ha (nullWarpPositive hlower)
      (qStar collarWarp ha hlower) (lStar collarWarp ha hlower)
      (qStar_contDiff ha hlower) (lStar_contDiff ha hlower)).g (nullCirclePoint t φ) V V ≤ 0
    rw [(Tube.metric_axis_firstJet ha (nullWarpPositive hlower)
      (qStar_contDiff ha hlower) (lStar_contDiff ha hlower) t φ).1]
    exact hc0
  have hstar := RicciControl.starMetric_axis_ricci_neg ha hlower t φ V hV hcs
  change (Tube.metric collarWarp ha (nullWarpPositive hlower)
    (qControl collarWarp ha hlower) (lControl collarWarp ha hlower)
    (qControl_contDiff ha hlower) (lControl_contDiff ha hlower)).ricci (nullCirclePoint t φ) V V < 0
  rw [controlledMetric_ricci_axis_blend ha hlower]
  by_cases ht : 9 / 256 ≤ t ^ 2
  · rw [blend_one ht]
    simpa using hstar
  · have hb := collarMetric_ricci_axis_transition_bound (le_of_not_ge ht) φ V hV hc0
    have hbase : collarMetric.ricci (nullCirclePoint t φ) V V < 0 := lt_of_le_of_lt hb.1 hb.2
    have hz := blend_bounds t
    by_cases he : blend t = 1
    · rw [he]
      simpa using hstar
    · have hl : 0 < 1 - blend t := by
        by_contra hn
        exact he (by linarith [hz.2])
      have hn := mul_neg_of_pos_of_neg hl hbase
      have hs := mul_nonpos_of_nonneg_of_nonpos hz.1 hstar.le
      exact add_neg_of_neg_of_nonpos hn hs

end SingularityLab.Geometry.RadialWarp.ControlledTube
