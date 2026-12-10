-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpGateCauchyAchronal

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

theorem curve_fixed_time_continuousAt (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    ContinuousAt (fun y : Carrier => curve y t) x := by
  have heq : (fun y : Carrier => (curve y t:E4))=ᶠ[𝓝 x]
      (fun y : Carrier => Real.exp t • (y:E4)) := by
    filter_upwards [(partialSource_isOpen t).mem_nhds ht] with y hy
    exact curve_val y hy
  apply (OpenMetric.val_isOpenEmbedding (ControlledTube.Gate.gateMetric G2Strict.radius)).isEmbedding.isInducing.continuousAt_iff.mpr
  change ContinuousAt (fun y : Carrier => (curve y t).val) x
  have hv : Continuous (fun y : Carrier => y.val) := continuous_subtype_val
  have hc : ContinuousAt (fun y : Carrier => Real.exp t • y.val) x :=
    (hv.const_smul (Real.exp t)).continuousAt
  exact hc.congr_of_eventuallyEq heq

theorem curve_chron (x : Carrier) {a b : ℝ} (ha : a∈dom x) (hb : b∈dom x) (hab : a<b) :
    G2Strict.spacetime.Chron (curve x a) (curve x b) :=
  ⟨curve x,a,b,curve_piece x ha hb hab,rfl,rfl⟩

variable (Sigma : Set Carrier)
variable (hSigma : G2Strict.spacetime.CauchyForInextendibleTimelike Sigma)

/-- Both inequalities use the SAME actual Sigma's derived achronality. -/
theorem hitTime_strict_bracket (y : Carrier) {a b : ℝ}
    (ha : a∈dom y) (hb : b∈dom y) (s : Sigma)
    (hleft : G2Strict.spacetime.Chron (curve y a) (s:Carrier))
    (hright : G2Strict.spacetime.Chron (s:Carrier) (curve y b)) :
    a<hitTime Sigma hSigma y ∧ hitTime Sigma hSigma y<b := by
  have hacho := standardCauchy_achronal hSigma
  have hhit := hitTime_spec Sigma hSigma y
  constructor
  · by_contra hn
    have hle : hitTime Sigma hSigma y ≤ a := le_of_not_gt hn
    have hc : G2Strict.spacetime.Chron (projection Sigma hSigma y:Carrier) (s:Carrier) := by
      rcases hle.lt_or_eq with hlt | heq
      · exact (curve_chron y hhit.1 ha hlt).trans hleft
      · simpa only [projection,heq] using hleft
    exact hacho _ (projection Sigma hSigma y).property _ s.property hc
  · by_contra hn
    have hle : b ≤ hitTime Sigma hSigma y := le_of_not_gt hn
    have hc : G2Strict.spacetime.Chron (s:Carrier) (projection Sigma hSigma y:Carrier) := by
      rcases hle.lt_or_eq with hlt | heq
      · exact hright.trans (curve_chron y hb hhit.1 hlt)
      · simpa only [projection,← heq] using hright
    exact hacho _ s.property _ (projection Sigma hSigma y).property hc

theorem continuousAt_hitTime (x : Carrier) : ContinuousAt (hitTime Sigma hSigma) x := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hxhit := hitTime_spec Sigma hSigma x
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds hxhit.1)
  let δ : ℝ := min (ε/2) (r/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδε : δ<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδr : δ<r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let a : ℝ := hitTime Sigma hSigma x-δ
  let b : ℝ := hitTime Sigma hSigma x+δ
  have ha : a∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    change |hitTime Sigma hSigma x-δ-hitTime Sigma hSigma x|<r
    rw [show hitTime Sigma hSigma x-δ-hitTime Sigma hSigma x = -δ by ring,
      abs_neg,abs_of_pos hδ]
    exact hδr)
  have hb : b∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    change |hitTime Sigma hSigma x+δ-hitTime Sigma hSigma x|<r
    rw [show hitTime Sigma hSigma x+δ-hitTime Sigma hSigma x = δ by ring,abs_of_pos hδ]
    exact hδr)
  have hL : G2Strict.spacetime.Chron (curve x a) (projection Sigma hSigma x:Carrier) :=
    curve_chron x ha hxhit.1 (by dsimp [a];linarith)
  have hR : G2Strict.spacetime.Chron (projection Sigma hSigma x:Carrier) (curve x b) :=
    curve_chron x hxhit.1 hb (by dsimp [b];linarith)
  have hevA : ∀ᶠ y in 𝓝 x,a∈dom y := (partialSource_isOpen a).mem_nhds ha
  have hevB : ∀ᶠ y in 𝓝 x,b∈dom y := (partialSource_isOpen b).mem_nhds hb
  have hevL : ∀ᶠ y in 𝓝 x,
      G2Strict.spacetime.Chron (curve y a) (projection Sigma hSigma x:Carrier) :=
    (curve_fixed_time_continuousAt x ha).preimage_mem_nhds
      ((G2Strict.spacetime.isOpen_chronPast _).mem_nhds hL)
  have hevR : ∀ᶠ y in 𝓝 x,
      G2Strict.spacetime.Chron (projection Sigma hSigma x:Carrier) (curve y b) :=
    (curve_fixed_time_continuousAt x hb).preimage_mem_nhds
      ((G2Strict.spacetime.isOpen_chronFuture _).mem_nhds hR)
  filter_upwards [hevA,hevB,hevL,hevR] with y hyA hyB hyL hyR
  have hbr := hitTime_strict_bracket Sigma hSigma y hyA hyB (projection Sigma hSigma x) hyL hyR
  rw [Real.dist_eq,abs_lt]
  dsimp [a,b] at hbr
  constructor <;> linarith

theorem continuous_hitTime : Continuous (hitTime Sigma hSigma) :=
  continuous_iff_continuousAt.mpr (continuousAt_hitTime Sigma hSigma)

theorem projection_raw (x : Carrier) :
    ((projection Sigma hSigma x:Carrier):E4)=Real.exp (hitTime Sigma hSigma x) • (x:E4) :=
  curve_val x (hitTime_spec Sigma hSigma x).1

theorem continuous_projection : Continuous (projection Sigma hSigma) := by
  have hraw : Continuous (fun x : Carrier => ((projection Sigma hSigma x:Carrier):E4)) := by
    have heq : (fun x : Carrier => ((projection Sigma hSigma x:Carrier):E4))=
        (fun x : Carrier => Real.exp (hitTime Sigma hSigma x) • (x:E4)) :=
      funext (projection_raw Sigma hSigma)
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_hitTime Sigma hSigma)).smul continuous_subtype_val
  have hcarrier : Continuous (fun x : Carrier => (projection Sigma hSigma x:Carrier)) :=
    (OpenMetric.val_isOpenEmbedding (ControlledTube.Gate.gateMetric G2Strict.radius)).isEmbedding.isInducing.continuous_iff.mpr hraw
  exact hcarrier.subtype_mk _

include hSigma in
theorem connected_standardCauchy : ConnectedSpace Sigma := by
  letI : ConnectedSpace Carrier := G2Strict.carrier_connected
  exact (projection_surjective Sigma hSigma).connectedSpace (continuous_projection Sigma hSigma)

end SingularityLab.Geometry.RadialWarp.G2RawOrbit
