import SingularityLab.Geometry.RadialWarpControlledSpacetime
import SingularityLab.Geometry.RadialWarpCollarRicci
import SingularityLab.Geometry.MetricJetComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

/-- Pure actual coefficient evaluation; valid even without angular membership. -/
theorem quadraticAmplitude_eq_zero_of_coeff_zero
    (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4)
    (hQ : Q (cosmicTime z) = 0) : quadraticAmplitude a Q z = 0 := by
  simp [quadraticAmplitude, transverseQuadraticTerm, transverseCoefficient, hQ]

/-- Zero actual Q/L values kill the perturbation, independently of raw coframe regularity. -/
theorem Tube.metricField_eq_g_of_coeff_zero
    (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4)
    (hQ : Q (cosmicTime z) = 0) (hL : L (cosmicTime z) = 0) :
    Tube.metricField a Q L z = g a z := by
  have hA := quadraticAmplitude_eq_zero_of_coeff_zero a Q z hQ
  have hB := quadraticAmplitude_eq_zero_of_coeff_zero a L z hL
  ext V W
  change g a z V W + Tube.cutoff a Q L z *
    (-(quadraticAmplitude a Q z * coframeSquare (doubleNullPlus a z) V W) -
      quadraticAmplitude a L z * coframeSquare (doubleNullMinus a z) V W) = g a z V W
  rw [hA, hB]
  ring

namespace ControlledTube

/-- A genuine ambient-neighborhood germ on the punctured coordinate domain. -/
theorem metric_inner_collar_germ {z : E4} (hz : z ∈ domain)
    (ht : cosmicTime z ^ 2 < 1 / 64) :
    metric.g =ᶠ[𝓝 z] collarMetric.g := by
  have hc := (cosmicTime_contDiffOn.contDiffAt (isOpen_domain.mem_nhds hz)).continuousAt
  have hsmall : ∀ᶠ y : E4 in 𝓝 z, cosmicTime y ^ 2 < 1 / 64 :=
    (hc.pow 2).eventually_lt continuousAt_const ht
  change Tube.metricField collarWarp Q L =ᶠ[𝓝 z] g collarWarp
  filter_upwards [hsmall] with y hy
  have hQ : Q (cosmicTime y) = 0 := by
    simp only [Q, ControlProfile.qControl, ControlProfile.blend_zero hy.le, zero_smul]
  have hL : L (cosmicTime y) = 0 := by
    simp only [L, ControlProfile.lControl, ControlProfile.blend_zero hy.le, zero_smul]
  exact Tube.metricField_eq_g_of_coeff_zero collarWarp Q L y hQ hL

theorem metric_unitSlice_germ {x : OpenMetric.Carrier metric}
    (hx : radiusSquare (x : E4) = 1) :
    metric.g =ᶠ[𝓝 (x : E4)] collarMetric.g := by
  have hct : cosmicTime (x : E4) = 0 := by simp [cosmicTime, hx]
  apply metric_inner_collar_germ x.property
  rw [hct]
  norm_num

/-- Both actual domains are explicit, and second jets come from derivative germs. -/
theorem metric_unitSlice_ricci_eq {x : OpenMetric.Carrier metric}
    (hx : radiusSquare (x : E4) = 1) (V W : E4) :
    metric.ricci (x : E4) V W = collarMetric.ricci (x : E4) V W := by
  have hg := metric_unitSlice_germ hx
  have h1 : fderiv ℝ metric.g (x : E4) = fderiv ℝ collarMetric.g (x : E4) := hg.fderiv_eq
  have hdg : fderiv ℝ metric.g =ᶠ[𝓝 (x : E4)] fderiv ℝ collarMetric.g := hg.fderiv
  have h2 : fderiv ℝ (fderiv ℝ metric.g) (x : E4) =
      fderiv ℝ (fderiv ℝ collarMetric.g) (x : E4) := hdg.fderiv_eq
  exact LorentzMetric.ricci_eq_of_secondJet (M := collarMetric) (N := metric)
    (show (x : E4) ∈ collarMetric.U from x.property) x.property
    hg.self_of_nhds h1 h2 V W

/-- Every actual same-carrier radius-one point, and every nonzero causal vector. -/
theorem metric_unitSlice_ricci_bound {x : OpenMetric.Carrier metric}
    (hx : radiusSquare (x : E4) = 1) (V : E4) (hV : V ≠ 0)
    (hc : metric.g (x : E4) V V ≤ 0) :
    metric.ricci (x : E4) V V ≤ -6 * (radialU (x : E4) V)^2 ∧
      -6 * (radialU (x : E4) V)^2 < 0 := by
  let xb : RadialWarp.Carrier := ⟨(x : E4), x.property⟩
  have hxb : xb ∈ RadialWarp.unitSlice := hx
  have h0 := (metric_unitSlice_germ hx).self_of_nhds
  have hc0 : g collarWarp (xb : E4) V V ≤ 0 := by
    rw [h0] at hc
    exact hc
  have hb := collarMetric_ricci_unitSlice_bound hxb hV hc0
  rw [metric_unitSlice_ricci_eq hx V V]
  exact hb

theorem metric_unitSlice_ricci_neg {x : OpenMetric.Carrier metric}
    (hx : radiusSquare (x : E4) = 1) (V : E4) (hV : V ≠ 0)
    (hc : metric.g (x : E4) V V ≤ 0) : metric.ricci (x : E4) V V < 0 := by
  have hb := metric_unitSlice_ricci_bound hx V hV hc
  exact lt_of_le_of_lt hb.1 hb.2

end ControlledTube
end SingularityLab.Geometry.RadialWarp
