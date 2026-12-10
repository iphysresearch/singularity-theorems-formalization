-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpGateCauchyContinuity
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

def flowOnSource (t : ℝ) (z : partialSource t) : Carrier := curve (z:Carrier) t

theorem flowOnSource_isOpenMap (t : ℝ) : IsOpenMap (flowOnSource t) := by
  intro V hV
  let j : partialSource t → E4 := fun z => ((z:Carrier):E4)
  have hj : IsOpenMap j :=
    (OpenMetric.val_isOpenEmbedding (ControlledTube.Gate.gateMetric G2Strict.radius)).isOpenMap.comp
      ((partialSource_isOpen t).isOpenEmbedding_subtypeVal.isOpenMap)
  have hW : IsOpen ((fun u : E4 => Real.exp t • u) '' (j '' V)) :=
    (Homeomorph.smulOfNeZero (Real.exp t) (Real.exp_ne_zero t)).isOpenMap _ (hj V hV)
  have heq : flowOnSource t '' V=
      (Subtype.val : Carrier → E4) ⁻¹' ((fun u : E4 => Real.exp t • u) '' (j '' V)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨j z,⟨z,hz,rfl⟩,(curve_val (z:Carrier) z.property).symm⟩
    · rintro ⟨u,⟨z,hz,hzu⟩,hux⟩
      rw [← hzu] at hux
      refine ⟨z,hz,?_⟩
      apply Subtype.ext
      exact (curve_val (z:Carrier) z.property).trans hux
  rw [heq]
  exact hW.preimage continuous_subtype_val

variable (Sigma : Set Carrier)
variable (hSigma : G2Strict.spacetime.CauchyForInextendibleTimelike Sigma)

theorem same_projection_actual_flow (x y : Carrier)
    (heq : projection Sigma hSigma x=projection Sigma hSigma y) :
    ∃ t∈dom y,curve y t=x := by
  let H := hitTime Sigma hSigma x
  let K := hitTime Sigma hSigma y
  have hH : H∈dom x := (hitTime_spec Sigma hSigma x).1
  have hK : K∈dom y := (hitTime_spec Sigma hSigma y).1
  have hpoint : curve x H=curve y K := congrArg (fun z : Sigma => (z:Carrier)) heq
  have hbackX : -H∈dom (curve x H) := by
    apply (dom_shift x hH (-H)).mpr
    simpa only [neg_add_cancel] using zero_mem_dom x
  rw [hpoint] at hbackX
  have ht : -H+K∈dom y := (dom_shift y hK (-H)).mp hbackX
  refine ⟨-H+K,ht,?_⟩
  have hshiftY := curve_shift y hK (t:=-H) ht
  have hshiftX := curve_shift x hH (t:=-H)
    (by simpa only [neg_add_cancel] using zero_mem_dom x)
  rw [neg_add_cancel,curve_zero] at hshiftX
  rw [← hpoint] at hshiftY
  exact hshiftY.symm.trans hshiftX

theorem projection_saturation (O : Set Carrier) :
    (projection Sigma hSigma) ⁻¹' ((projection Sigma hSigma) '' O)=
      ⋃ t : ℝ,flowOnSource t '' ((Subtype.val : partialSource t → Carrier) ⁻¹' O) := by
  ext x
  constructor
  · rintro ⟨y,hy,hpy⟩
    obtain ⟨t,ht,hflow⟩ := same_projection_actual_flow Sigma hSigma x y hpy.symm
    exact mem_iUnion.mpr ⟨t,⟨⟨y,ht⟩,hy,hflow⟩⟩
  · intro hx
    obtain ⟨t,z,hz,hzx⟩ := mem_iUnion.mp hx
    refine ⟨(z:Carrier),hz,?_⟩
    rw [← hzx]
    exact (projection_shift Sigma hSigma (z:Carrier) z.property).symm

theorem projection_isQuotientMap : IsQuotientMap (projection Sigma hSigma) :=
  IsQuotientMap.of_inverse continuous_subtype_val (continuous_projection Sigma hSigma)
    (projection_fix Sigma hSigma)

theorem projection_isOpenMap : IsOpenMap (projection Sigma hSigma) := by
  intro O hO
  apply (projection_isQuotientMap Sigma hSigma).isCoinducing.isOpen_preimage.mp
  rw [projection_saturation Sigma hSigma]
  exact isOpen_iUnion (fun t => flowOnSource_isOpenMap t _ (hO.preimage continuous_subtype_val))

/-- The joint ACTUAL partial-flow domain. This is proved open using one compact
time window, not supplied as a global-flow or projection structure field. -/
def partialDomain : Set (ℝ × Carrier) := {q | q.1∈dom q.2}

theorem partialDomain_isOpen : IsOpen partialDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t,x⟩ ht
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds ht)
  let δ : ℝ := r/2
  have hδ : 0<δ := by dsimp [δ];linarith
  have htm : t-δ∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show t-δ-t = -δ by ring,abs_neg,abs_of_pos hδ]
    dsimp [δ]
    linarith)
  have htp : t+δ∈dom x := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show t+δ-t = δ by ring,abs_of_pos hδ]
    dsimp [δ]
    linarith)
  let a : ℝ := min 0 (t-δ)
  let b : ℝ := max 0 (t+δ)
  have ha : a∈dom x := by
    dsimp [a]
    rcases le_total 0 (t-δ) with h | h
    · simpa only [min_eq_left h] using zero_mem_dom x
    · simpa only [min_eq_right h] using htm
  have hb : b∈dom x := by
    dsimp [b]
    rcases le_total 0 (t+δ) with h | h
    · simpa only [max_eq_right h] using htp
    · simpa only [max_eq_left h] using zero_mem_dom x
  have hK0 : (0 : ℝ)∈Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
  obtain ⟨V,hV,hxV,hVD⟩ := compact_time_window_stability x (Icc a b)
    isCompact_Icc isPreconnected_Icc hK0 ((dom_isPreconnected x).ordConnected.out ha hb)
  have hN : Ioo (t-δ) (t+δ) ×ˢ V∈𝓝 (t,x) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (hV.mem_nhds hxV)
  apply mem_of_superset hN
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  apply hVD y hy
  constructor
  · exact le_trans (min_le_right _ _) hs.1.le
  · exact le_trans hs.2.le (le_max_right _ _)

end SingularityLab.Geometry.RadialWarp.G2RawOrbit
