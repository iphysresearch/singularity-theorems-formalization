import SingularityLab.Geometry.SpacetimeHomothety
import SingularityLab.Geometry.RadialWarpG2StrictInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Homothety
open Set Filter Topology ContinuousLinearMap ControlledTube
open Minkowski (E4)

abbrev Carrier := G2Strict.Carrier
attribute [local instance] G2Strict.carrier_nonempty

def parameterDomain : Set ℝ := Ioo (-1) 1
def baseParameter : ℝ := 0
noncomputable def lengthScale (p : ℝ) : ℝ := Real.exp p
noncomputable def metricScale (p : ℝ) : ℝ := Real.exp (2*p)
noncomputable def timeScale (p : ℝ) : ℝ := Real.exp (-p)

theorem base_mem_parameterDomain : baseParameter∈parameterDomain := by
  norm_num [baseParameter,parameterDomain]

theorem parameterDomain_nontrivial :
    (0 : ℝ)∈parameterDomain ∧ (1/2 : ℝ)∈parameterDomain ∧ (0 : ℝ)≠1/2 := by
  norm_num [parameterDomain]

theorem lengthScale_pos (p : ℝ) : 0 < lengthScale p := Real.exp_pos p
theorem metricScale_pos (p : ℝ) : 0 < metricScale p := Real.exp_pos (2*p)
theorem timeScale_pos (p : ℝ) : 0 < timeScale p := Real.exp_pos (-p)

noncomputable def spacetime (p : ℝ) : LorentzSpacetime E4 Carrier :=
  G2Strict.spacetime.homothety (metricScale p) (timeScale p)
    (metricScale_pos p) (timeScale_pos p)

def initialCarrier : Set Carrier := {x | radiusSquare (x:E4)=1}
noncomputable def normal (p : ℝ) (x : Carrier) : E4 := timeScale p • (x:E4)

theorem metricScale_base : metricScale baseParameter=1 := by
  simp [metricScale,baseParameter]
theorem timeScale_base : timeScale baseParameter=1 := by
  simp [timeScale,baseParameter]

theorem metricScale_timeScale_cancel (p : ℝ) :
    metricScale p*timeScale p*timeScale p=1 := by
  unfold metricScale timeScale
  rw [← Real.exp_add,← Real.exp_add]
  convert Real.exp_zero using 1 <;> congr 1 <;> ring

private theorem raw_mem_domain (x : Carrier) : (x:E4)∈RadialWarp.domain :=
  (Gate.carrierSet_subset_good G2Strict.radius x.property).1

private def parentPoint (x : Carrier) : OpenMetric.Carrier ControlledTube.metric :=
  ⟨(x:E4),raw_mem_domain x⟩

private def radialPoint (x : Carrier) : RadialWarp.Carrier :=
  ⟨(x:E4),raw_mem_domain x⟩

/-- Actual same-carrier raw radial vector; this is not an external Ricci input. -/
theorem base_normalRicci (x : Carrier) (hx : x∈initialCarrier) :
    (G2Strict.spacetime.met x).ricci (chartAt E4 x x) (x:E4) (x:E4) = -12 := by
  change ControlledTube.metric.ricci x.val x.val x.val = -12
  calc
    _ = collarMetric.ricci x.val x.val x.val :=
      ControlledTube.metric_unitSlice_ricci_eq (x:=parentPoint x) hx x.val x.val
    _ = 6 * angularQ x.val x.val x.val -
        12 * radialU x.val x.val * radialU x.val x.val :=
      collarMetric_ricci_unitSlice (x:=radialPoint x) hx x.val x.val
    _ = -12 := by
      rw [angularQ_radial (raw_mem_domain x),radialU_self (raw_mem_domain x)]
      norm_num

theorem base_normal_norm (x : Carrier) (hx : x∈initialCarrier) :
    (G2Strict.spacetime.met x).g (chartAt E4 x x) (x:E4) (x:E4) = -1 := by
  change ControlledTube.metric.g x.val x.val x.val = -1
  have he : ControlledTube.metric.g x.val = collarMetric.g x.val :=
    (ControlledTube.metric_unitSlice_germ (x:=parentPoint x) hx).self_of_nhds
  rw [he]
  exact g_time_time collarWarp x.val (raw_mem_domain x)

theorem normal_norm (p : ℝ) (x : Carrier) (hx : x∈initialCarrier) :
    ((spacetime p).met x).g (chartAt E4 x x) (normal p x) (normal p x) = -1 := by
  change metricScale p * (G2Strict.spacetime.met x).g (chartAt E4 x x)
    (normal p x) (normal p x) = -1
  unfold normal
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [base_normal_norm x hx]
  have hh := metricScale_timeScale_cancel p
  nlinarith

noncomputable def normalRicci (p : ℝ) (x : Carrier) : ℝ :=
  ((spacetime p).met x).ricci (chartAt E4 x x) (normal p x) (normal p x)

theorem normalRicci_exact (p : ℝ) (x : Carrier) (hx : x∈initialCarrier) :
    normalRicci p x = -12*Real.exp (-2*p) := by
  have hxU : chartAt E4 x x∈(G2Strict.spacetime.met x).U :=
    G2Strict.spacetime.met_mem_U x
  change ((G2Strict.spacetime.met x).homothety (metricScale p) (metricScale_pos p)).ricci
    (chartAt E4 x x) (normal p x) (normal p x) = _
  rw [LorentzMetric.homothety_ricci _ (metricScale_pos p) hxU]
  unfold normal
  rw [LorentzMetric.ricci_smul_mid,LorentzMetric.ricci_smul_last,base_normalRicci x hx]
  unfold timeScale
  have he : Real.exp (-p)*Real.exp (-p)=Real.exp (-2*p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith

theorem normalRicci_strictMono (x : Carrier) (hx : x∈initialCarrier) :
    StrictMono (fun p : ℝ => normalRicci p x) := by
  intro p q hpq
  change normalRicci p x < normalRicci q x
  rw [normalRicci_exact p x hx,normalRicci_exact q x hx]
  have hh : -2*q < -2*p := by linarith
  have he := Real.exp_lt_exp.mpr hh
  linarith

theorem parameter_eq_of_normalRicci_eq (x : Carrier) (hx : x∈initialCarrier)
    {p q : ℝ} (he : normalRicci p x=normalRicci q x) : p=q :=
  (normalRicci_strictMono x hx).injective he

end SingularityLab.Geometry.RadialWarp.G2Homothety
