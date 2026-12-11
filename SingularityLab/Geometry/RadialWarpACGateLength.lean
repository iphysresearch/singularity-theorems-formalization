-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.ACChartBridge
import SingularityLab.Geometry.RadialWarpNormalSRay
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology MeasureTheory
open Minkowski (E4)

/-- Actual causal-or-zero velocities, including pauses, in the SAME raw
Gate metric and time orientation. No sign choice is inferred from an
absolute value or from the new metric lower bound. -/
def RawFutureCausalOrZero (x V : E4) : Prop :=
  V=0 ∨ (V≠0 ∧ metric.g x V V≤0 ∧ metric.g x (timeVector x) V<0)

noncomputable def rawACSpeed (z : ℝ → E4) (t : ℝ) : ℝ :=
  Real.sqrt (-metric.g (z t) (deriv z t) (deriv z t))

noncomputable def rawACLength (z : ℝ → E4) (a b : ℝ) : ℝ :=
  ∫ t in a..b,rawACSpeed z t

/-- The previously proved all-vector bound is used only after the ACTUAL
future-cone equivalence supplies the nonnegative clock derivative. -/
theorem rawAC_speed_le_radialU {x : E4} (hx : x∈RadialWarp.domain)
    {V : E4} (hV : RawFutureCausalOrZero x V) :
    Real.sqrt (-metric.g x V V)≤radialU x V := by
  rcases hV with rfl | ⟨hne,hcausal,hfuture⟩
  · simp [radialU,edot]
  · have hu : 0<radialU x V :=
      (Tube.metricField_future_iff collarWarp collarWarp_pos Q L hx hne hcausal).mp hfuture
    apply (Real.sqrt_le_left hu.le).2
    have hmetric := normalRay_actual_metric_clock_bound hx V
    linarith

/-- Clock composition AC is PROVED from C1 near the actual compact image
and the companion epsilon-delta composition theorem. Mere continuity of z
or of CT is never substituted for absolute continuity. -/
theorem rawAC_cosmicTime_absolutelyContinuous
    (ε : ℝ) {z : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hgate : ∀ t∈Icc a b,z t∈carrierSet ε) :
    AbsolutelyContinuousOnInterval (fun t => cosmicTime (z t)) a b := by
  apply ACChartBridge.comp_contDiffAt_image hz
  rintro x ⟨t,ht,rfl⟩
  have ht' : t∈Icc a b := by simpa only [uIcc_of_le hab] using ht
  have hx : z t∈RadialWarp.domain := (carrierSet_subset_good ε (hgate t ht')).1
  exact (cosmicTime_contDiffOn.contDiffAt
    (RadialWarp.isOpen_domain.mem_nhds hx)).of_le (by norm_num)

/-- Measurability of the actual Lorentzian speed is obtained from the
actual smooth metric on the image and measurability of the raw derivative.
The storage function need not be measurable away from the closed interval. -/
theorem rawAC_speed_aestronglyMeasurable
    (ε : ℝ) {z : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hgate : ∀ t∈Icc a b,z t∈carrierSet ε) :
    AEStronglyMeasurable (rawACSpeed z) (volume.restrict (Icc a b)) := by
  have hzc : ContinuousOn z (Icc a b) := by
    simpa only [uIcc_of_le hab] using hz.continuousOn
  have hmap : MapsTo z (Icc a b) metric.U := by
    intro t ht
    exact (carrierSet_subset_good ε (hgate t ht)).1
  have hgc : ContinuousOn (fun t => metric.g (z t)) (Icc a b) :=
    metric.smooth.continuousOn.comp hzc hmap
  have hgm := hgc.aestronglyMeasurable (μ:=volume) measurableSet_Icc
  have hdm : AEStronglyMeasurable (deriv z) (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_deriv z _
  have heval : Continuous (fun q : (E4 →L[ℝ] E4 →L[ℝ] ℝ) × E4 => q.1 q.2 q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact heval.neg.sqrt.comp_aestronglyMeasurable (hgm.prodMk hdm)

/-- Finite AC curves, with a.e. actual future causal OR ZERO derivative.
Both actual speed integrability and the endpoint clock estimate are
conclusions. No integrability, clock AC, or FTC provider is supplied. -/
theorem rawAC_length_le_cosmicTime
    (ε : ℝ) {z : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hgate : ∀ t∈Icc a b,z t∈carrierSet ε)
    (hcausal : ∀ᵐ t : ℝ,t∈Icc a b → RawFutureCausalOrZero (z t) (deriv z t)) :
    IntervalIntegrable (rawACSpeed z) volume a b ∧
      rawACLength z a b≤cosmicTime (z b)-cosmicTime (z a) := by
  have hclock := rawAC_cosmicTime_absolutelyContinuous ε hab hz hgate
  have hclockInt := hclock.intervalIntegrable_deriv
  have hdiff := ACChartBridge.ae_differentiableAt_E4 hz
  have hspeed : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b),
      rawACSpeed z t≤deriv (fun s => cosmicTime (z s)) t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Icc,
      ae_restrict_of_ae hdiff,ae_restrict_of_ae hcausal] with t ht hd hc
    have ht' : t∈uIcc a b := by simpa only [uIcc_of_le hab] using ht
    have hx : z t∈RadialWarp.domain := (carrierSet_subset_good ε (hgate t ht)).1
    have hct := cosmicTime_hasDerivAt_comp (hd ht').hasDerivAt hx
    rw [hct.deriv]
    exact rawAC_speed_le_radialU hx (hc ht)
  have hclockOn : IntegrableOn (deriv (fun s => cosmicTime (z s))) (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hclockInt
  have hspeedOn : IntegrableOn (rawACSpeed z) (Icc a b) volume :=
    hclockOn.mono_nonneg (rawAC_speed_aestronglyMeasurable ε hab hz hgate)
      (Eventually.of_forall (fun t => Real.sqrt_nonneg _)) hspeed
  have hspeedInt : IntervalIntegrable (rawACSpeed z) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hspeedOn
  refine ⟨hspeedInt,?_⟩
  calc
    rawACLength z a b=∫ t in a..b,rawACSpeed z t := rfl
    _ ≤ ∫ t in a..b,deriv (fun s => cosmicTime (z s)) t :=
      intervalIntegral.integral_mono_ae_restrict hab hspeedInt hclockInt hspeed
    _ = cosmicTime (z b)-cosmicTime (z a) := hclock.integral_deriv_eq_sub

/-- Locally Lipschitz coordinate curves on a compact parameter segment
are genuinely AC there; no endpoint extension across that segment is
required. The same actual length estimate therefore holds. -/
theorem rawLocLip_length_le_cosmicTime
    (ε : ℝ) {z : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (hz : LocallyLipschitzOn (Icc a b) z)
    (hgate : ∀ t∈Icc a b,z t∈carrierSet ε)
    (hcausal : ∀ᵐ t : ℝ,t∈Icc a b → RawFutureCausalOrZero (z t) (deriv z t)) :
    IntervalIntegrable (rawACSpeed z) volume a b ∧
      rawACLength z a b≤cosmicTime (z b)-cosmicTime (z a) := by
  apply rawAC_length_le_cosmicTime ε hab
    (ACChartBridge.locallyLipschitzOn_absolutelyContinuous
      (by simpa only [uIcc_of_le hab] using hz)) hgate hcausal

attribute [local instance] gateCarrier_nonempty

/-- The actual Gate has one inclusion chart, so the manifold coordinate
local-Lipschitz condition is literally the raw coordinate condition. -/
theorem gate_chart_locallyLipschitzOn_iff (ε : ℝ) (p : GateCarrier ε)
    (c : ℝ → GateCarrier ε) (a b : ℝ) :
    LocallyLipschitzOn (Icc a b) (fun t => chartAt E4 p (c t)) ↔
      LocallyLipschitzOn (Icc a b) (fun t => (c t:E4)) := Iff.rfl

theorem rawFutureCausalOrZero_gate_iff (ε : ℝ) (x : GateCarrier ε) (V : E4) :
    RawFutureCausalOrZero (x:E4) V ↔ V=0 ∨ (gateSpacetime ε).CCone x V := Iff.rfl

/-- Exact SAME properTime, now controlled for the strictly broader actual
Gate-carrier AC competitors, including zero speed a.e. No new length
functional replaces the project's properTime. -/
theorem gate_AC_causalOrZero_length_bound (ε : ℝ) {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hab : a≤b)
    (hc : AbsolutelyContinuousOnInterval (fun t => (c t:E4)) a b)
    (hcone : ∀ᵐ t : ℝ,t∈Icc a b → vel (E:=E4) c t=0 ∨
      (gateSpacetime ε).CCone (c t) (vel (E:=E4) c t)) :
    (gateSpacetime ε).properTime c a b≤cosmicTime (c b:E4)-cosmicTime (c a:E4) := by
  have hraw : ∀ᵐ t : ℝ,t∈Icc a b →
      RawFutureCausalOrZero (c t:E4) (deriv (fun s => (c s:E4)) t) := by
    filter_upwards [hcone] with t ht hmem
    exact (rawFutureCausalOrZero_gate_iff ε (c t) (vel (E:=E4) c t)).mpr (ht hmem)
  exact (rawAC_length_le_cosmicTime ε hab hc
    (fun t _ => (c t).property) hraw).2

theorem gate_locLip_causalOrZero_length_bound (ε : ℝ) {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hab : a≤b)
    (hc : LocallyLipschitzOn (Icc a b) (fun t => (c t:E4)))
    (hcone : ∀ᵐ t : ℝ,t∈Icc a b → vel (E:=E4) c t=0 ∨
      (gateSpacetime ε).CCone (c t) (vel (E:=E4) c t)) :
    (gateSpacetime ε).properTime c a b≤cosmicTime (c b:E4)-cosmicTime (c a:E4) := by
  exact gate_AC_causalOrZero_length_bound ε hab
    (ACChartBridge.locallyLipschitzOn_absolutelyContinuous
      (by simpa only [uIcc_of_le hab] using hc)) hcone

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
