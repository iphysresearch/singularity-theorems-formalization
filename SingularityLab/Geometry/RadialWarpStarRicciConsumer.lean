import SingularityLab.Geometry.RadialWarpAxisRicciStar
import SingularityLab.Geometry.RadialWarpControlTraces

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.RicciControl
open Minkowski (E4)
open ControlProfile

theorem axisC_eq_cTrace (a : ℝ → ℝ) (t : ℝ) : axisC a t = cTrace a t := rfl
theorem axisD_eq_youngD (a : ℝ → ℝ) (t : ℝ) : axisD a t = youngD a t := rfl

/-- A genuine already-constructed Tube metric with the actual star profiles.
This is a control metric, not the final blended/Good/gates candidate. -/
noncomputable def starMetric (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) : LorentzMetric E4 :=
  Tube.metric a ha (nullWarpPositive hlower) (qStar a ha hlower) (lStar a ha hlower)
    (qStar_contDiff ha hlower) (lStar_contDiff ha hlower)

/-- Trace inputs and P positivity are all discharged from the actual controls. -/
theorem starMetric_axis_ricci_neg {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
    (t φ : ℝ) (V : E4) (hV : V ≠ 0)
    (hcausal : (starMetric a ha hlower).g (nullCirclePoint t φ) V V ≤ 0) :
    (starMetric a ha hlower).ricci (nullCirclePoint t φ) V V < 0 := by
  exact tube_axis_ricci_neg_of_star_traces
    (Q := qStar a ha hlower) (L := lStar a ha hlower)
    ha (nullWarpPositive hlower) (qStar_contDiff ha hlower) (lStar_contDiff ha hlower)
    t φ (controlP a ha hlower t) (controlP_pos ha hlower t)
    (by simpa only [axisC_eq_cTrace] using qStar_trace ha hlower t)
    (by simpa only [axisC_eq_cTrace, axisD_eq_youngD] using lStar_trace ha hlower t)
    V hV hcausal

end SingularityLab.Geometry.RadialWarp.RicciControl
