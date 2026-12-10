-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Geometry.RadialWarpGateCauchyPolar
import SingularityLab.Geometry.StandardCauchyCurves
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty
abbrev Carrier := G2Strict.Carrier

def times (x : Carrier) : Set ℝ :=
  {t | Real.exp t • (x:E4)∈ControlledTube.Gate.carrierSet G2Strict.radius}
noncomputable def dom (x : Carrier) : Set ℝ := connectedComponentIn (times x) 0

theorem times_isOpen (x : Carrier) : IsOpen (times x) :=
  (ControlledTube.Gate.isOpen_carrierSet G2Strict.radius).preimage
    (Real.continuous_exp.smul continuous_const)
theorem zero_mem_times (x : Carrier) : (0 : ℝ)∈times x := by
  change Real.exp 0 • x.val∈ControlledTube.Gate.carrierSet G2Strict.radius
  rw [Real.exp_zero,one_smul]
  exact x.property
theorem zero_mem_dom (x : Carrier) : (0 : ℝ)∈dom x := mem_connectedComponentIn (zero_mem_times x)
theorem dom_isOpen (x : Carrier) : IsOpen (dom x) := (times_isOpen x).connectedComponentIn
theorem dom_isPreconnected (x : Carrier) : IsPreconnected (dom x) := isPreconnected_connectedComponentIn
theorem dom_subset_times (x : Carrier) : dom x⊆times x := connectedComponentIn_subset _ _

noncomputable def curve (x : Carrier) (t : ℝ) : Carrier := by
  classical
  exact if h : t∈times x then ⟨Real.exp t • (x:E4),h⟩ else x

theorem curve_val (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    (curve x t:E4)=Real.exp t • (x:E4) := by
  classical
  have hh : (if h : t∈times x then (⟨Real.exp t • x.val,h⟩ : Carrier) else x)=
      (⟨Real.exp t • x.val,dom_subset_times x ht⟩ : Carrier) :=
    dif_pos (dom_subset_times x ht)
  exact congrArg (fun y : Carrier => y.val) hh

theorem curve_val_germ (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    (fun s => (curve x s:E4))=ᶠ[𝓝 t] fun s => Real.exp s • (x:E4) := by
  filter_upwards [(dom_isOpen x).mem_nhds ht] with s hs
  exact curve_val x hs

theorem curve_hasDerivAt (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    HasDerivAt (fun s => (curve x s:E4)) (Real.exp t • (x:E4)) t :=
  ((Real.hasDerivAt_exp t).smul_const (x:E4)).congr_of_eventuallyEq (curve_val_germ x ht)

theorem curve_c1At (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    LorentzSpacetime.C1At (E:=E4) (curve x) t := by
  have hread : ContDiffAt ℝ 1 (fun s => (curve x s:E4)) t :=
    (Real.contDiff_exp.smul contDiff_const).contDiffAt.congr_of_eventuallyEq (curve_val_germ x ht)
  refine ⟨?_,hread⟩
  exact (OpenMetric.val_isOpenEmbedding (ControlledTube.Gate.gateMetric G2Strict.radius)).isEmbedding.isInducing.continuousAt_iff.mpr hread.continuousAt

theorem curve_vel (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    vel (E:=E4) (curve x) t=(curve x t:E4) := by
  change deriv (fun s => (curve x s:E4)) t=(curve x t:E4)
  rw [(curve_hasDerivAt x ht).deriv,curve_val x ht]

theorem curve_timelike (x : Carrier) {t : ℝ} (ht : t∈dom x) :
    G2Strict.spacetime.TCone (curve x t) (vel (E:=E4) (curve x) t) := by
  rw [curve_vel x ht]
  exact G2Strict.spacetime.tCone_timeAt (curve x t)

theorem curve_piece (x : Carrier) {a b : ℝ} (ha : a∈dom x) (hb : b∈dom x) (hab : a<b) :
    G2Strict.spacetime.IsTimelikeCurve (curve x) a b := by
  refine .piece (curve x) ⟨hab,?_,?_⟩ (fun _ _ => rfl)
  · intro t ht
    exact curve_c1At x ((dom_isPreconnected x).ordConnected.out ha hb ht)
  · intro t ht
    exact curve_timelike x ((dom_isPreconnected x).ordConnected.out ha hb ht)

private theorem raw_mem_domain (x : Carrier) : (x:E4)∈RadialWarp.domain :=
  (ControlledTube.Gate.carrierSet_subset_good G2Strict.radius x.property).1

theorem continuous_cosmicTime : Continuous (fun x : Carrier => cosmicTime (x:E4)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (cosmicTime_contDiffOn.contDiffAt
    (RadialWarp.isOpen_domain.mem_nhds (raw_mem_domain x))).continuousAt.comp
      continuous_subtype_val.continuousAt

/-- Relative endpoint membership: insert a closure point that is still in the
actual open carrier-time domain, then use connected-component maximality. -/
theorem mem_dom_of_mem_closure_and_times (x : Carrier) {b : ℝ}
    (hbcl : b∈closure (dom x)) (hbt : b∈times x) : b∈dom x := by
  have hp : IsPreconnected (insert b (dom x)) :=
    (dom_isPreconnected x).subset_closure (subset_insert b (dom x)) (by
      intro t ht
      rcases ht with rfl | ht
      · exact hbcl
      · exact subset_closure ht)
  have hsub : insert b (dom x)⊆times x := by
    intro t ht
    rcases ht with rfl | ht
    · exact hbt
    · exact dom_subset_times x ht
  exact hp.subset_connectedComponentIn (mem_insert_of_mem b (zero_mem_dom x)) hsub (mem_insert b _)

/-- This argument treats finite and infinite possible endpoints at once: an
endpoint in X would make t=cosmicTime(curve)-cosmicTime(x) tend to a FINITE b. -/
theorem no_future_end (x : Carrier) :
    ¬ ∃ p : Carrier,Tendsto (fun t : dom x => curve x (t:ℝ)) atTop (𝓝 p) := by
  rintro ⟨p,hp⟩
  letI : Nonempty (dom x) := ⟨⟨0,zero_mem_dom x⟩⟩
  let b : ℝ := cosmicTime (p:E4)-cosmicTime (x:E4)
  have hclock := (continuous_cosmicTime.continuousAt.tendsto.comp hp).sub_const (cosmicTime (x:E4))
  have htlim : Tendsto (fun t : dom x => (t:ℝ)) atTop (𝓝 b) := by
    convert hclock using 1
    funext t
    change (t:ℝ)=cosmicTime (curve x (t:ℝ)).val-cosmicTime x.val
    rw [curve_val x t.property,cosmicTime_exp_smul (raw_mem_domain x)]
    ring
  have hlub : IsLUB (dom x) b := by
    have hh := isLUB_of_tendsto_atTop
      (show Monotone (fun t : dom x => (t:ℝ)) from fun _ _ h => h) htlim
    simpa only [Subtype.range_coe] using hh
  have hbcl : b∈closure (dom x) :=
    mem_closure_of_tendsto htlim (Eventually.of_forall (fun t : dom x => t.property))
  have hrawp : Tendsto (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) atTop (𝓝 (p:E4)) := by
    have hh := continuous_subtype_val.continuousAt.tendsto.comp hp
    have heq : (fun t : dom x => (curve x (t:ℝ):E4))=
        (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) :=
      funext (fun t => curve_val x t.property)
    change Tendsto (fun t : dom x => (curve x (t:ℝ)).val) _ (𝓝 p.val) at hh
    rw [heq] at hh
    exact hh
  have hrawb : Tendsto (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) atTop
      (𝓝 (Real.exp b • (x:E4))) :=
    (Real.continuous_exp.smul continuous_const).continuousAt.tendsto.comp htlim
  have he := tendsto_nhds_unique hrawb hrawp
  have hbt : b∈times x := by
    change Real.exp b • (x:E4)∈ControlledTube.Gate.carrierSet G2Strict.radius
    rw [he]
    exact p.property
  have hbD := mem_dom_of_mem_closure_and_times x hbcl hbt
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds hbD)
  have hlarger : b+δ/2∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    have heq : |b+δ/2-b|=δ/2 := by rw [show b+δ/2-b=δ/2 by ring,abs_of_pos (by linarith)]
    rw [heq]
    linarith)
  have hh := hlub.1 hlarger
  linarith

theorem no_past_end (x : Carrier) :
    ¬ ∃ p : Carrier,Tendsto (fun t : dom x => curve x (t:ℝ)) atBot (𝓝 p) := by
  rintro ⟨p,hp⟩
  letI : Nonempty (dom x) := ⟨⟨0,zero_mem_dom x⟩⟩
  let b : ℝ := cosmicTime (p:E4)-cosmicTime (x:E4)
  have hclock := (continuous_cosmicTime.continuousAt.tendsto.comp hp).sub_const (cosmicTime (x:E4))
  have htlim : Tendsto (fun t : dom x => (t:ℝ)) atBot (𝓝 b) := by
    convert hclock using 1
    funext t
    change (t:ℝ)=cosmicTime (curve x (t:ℝ)).val-cosmicTime x.val
    rw [curve_val x t.property,cosmicTime_exp_smul (raw_mem_domain x)]
    ring
  have hglb : IsGLB (dom x) b := by
    have hh := isGLB_of_tendsto_atBot
      (show Monotone (fun t : dom x => (t:ℝ)) from fun _ _ h => h) htlim
    simpa only [Subtype.range_coe] using hh
  have hbcl : b∈closure (dom x) :=
    mem_closure_of_tendsto htlim (Eventually.of_forall (fun t : dom x => t.property))
  have hrawp : Tendsto (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) atBot (𝓝 (p:E4)) := by
    have hh := continuous_subtype_val.continuousAt.tendsto.comp hp
    have heq : (fun t : dom x => (curve x (t:ℝ):E4))=
        (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) :=
      funext (fun t => curve_val x t.property)
    change Tendsto (fun t : dom x => (curve x (t:ℝ)).val) _ (𝓝 p.val) at hh
    rw [heq] at hh
    exact hh
  have hrawb : Tendsto (fun t : dom x => Real.exp (t:ℝ) • (x:E4)) atBot
      (𝓝 (Real.exp b • (x:E4))) :=
    (Real.continuous_exp.smul continuous_const).continuousAt.tendsto.comp htlim
  have he := tendsto_nhds_unique hrawb hrawp
  have hbt : b∈times x := by
    change Real.exp b • (x:E4)∈ControlledTube.Gate.carrierSet G2Strict.radius
    rw [he]
    exact p.property
  have hbD := mem_dom_of_mem_closure_and_times x hbcl hbt
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds hbD)
  have hsmaller : b-δ/2∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    have heq : |b-δ/2-b|=δ/2 := by
      rw [show b-δ/2-b=-(δ/2) by ring,abs_neg,abs_of_pos (by linarith)]
    rw [heq]
    linarith)
  have hh := hglb.1 hsmaller
  linarith

theorem inextendible_timelike (x : Carrier) :
    LorentzSpacetime.IsInextendiblePWCurveOn G2Strict.spacetime.TCone (curve x) (dom x) :=
  ⟨dom_isOpen x,dom_isPreconnected x,⟨0,zero_mem_dom x⟩,
    fun _ ha _ hb hab => curve_piece x ha hb hab,no_past_end x,no_future_end x⟩

end SingularityLab.Geometry.RadialWarp.G2RawOrbit
