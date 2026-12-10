import SingularityLab.Geometry.RadialWarpRestrictedEmbeddedSlice
import SingularityLab.Geometry.C2CausalSmoothBridge
import SingularityLab.Geometry.RadialWarpTubeChronology
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set
open Minkowski (E4)
variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]
noncomputable def restrictedClock (x : OpenMetric.Carrier (restrictedMetric V hV hVG)) : ℝ :=
  cosmicTime (x : E4)
theorem restrictedSpacetime_future_iff (x : OpenMetric.Carrier (restrictedMetric V hV hVG))
    {v : E4} (hv : v ≠ 0) (hc : metric.g (x : E4) v v ≤ 0) :
    (restrictedSpacetime V hV hVG).IsFutureVec x v ↔ 0 < radialU (x : E4) v :=
  Tube.metricField_future_iff collarWarp collarWarp_pos Q L (hVG x.property).1 hv hc
theorem restrictedClock_lt_of_piece
    {σ : ℝ → OpenMetric.Carrier (restrictedMetric V hV hVG)} {l r : ℝ}
    (h : LorentzSpacetime.IsPiece (restrictedSpacetime V hV hVG).CCone σ l r) :
    restrictedClock V hV hVG (σ l) < restrictedClock V hV hVG (σ r) := by
  have hd : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => (σ u : E4)) (deriv (fun u => (σ u : E4)) t) t := by
    intro t ht
    have h1 := (h.c1 t ht).2
    have hcoord : (fun u => chartAt E4 (σ t) (σ u)) = fun u => (σ u : E4) := by
      funext u
      exact OpenMetric.chartAt_apply _ _ _
    rw [hcoord] at h1
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hposclock : ∀ t ∈ Icc l r,
      0 < radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t) := by
    intro t ht
    have hc := h.cone t ht
    have hf := (restrictedSpacetime_future_iff V hV hVG (σ t) hc.1 hc.2.1).mp hc.2.2
    exact hf
  have hdc : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => restrictedClock V hV hVG (σ u))
        (radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t)) t :=
    fun t ht => cosmicTime_hasDerivAt_comp (hd t ht) (hVG (σ t).property).1
  have hm : StrictMonoOn (fun u => restrictedClock V hV hVG (σ u)) (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun t ht => (hdc t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hdc t ht').deriv]
    exact hposclock t ht'
  exact hm (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

theorem restrictedClock_lt_of_causalCurve
    (c : ℝ → OpenMetric.Carrier (restrictedMetric V hV hVG)) (l r : ℝ)
    (h : (restrictedSpacetime V hV hVG).IsCausalCurve c l r) : restrictedClock V hV hVG (c l) < restrictedClock V hV hVG (c r) := by
  induction h with
  | piece σ hσ heq =>
    rw [heq (left_mem_Icc.mpr hσ.lt.le), heq (right_mem_Icc.mpr hσ.lt.le)]
    exact restrictedClock_lt_of_piece V hV hVG hσ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem spacetime_chron_time_lt
    {x y : OpenMetric.Carrier (restrictedMetric V hV hVG)}
    (h : (restrictedSpacetime V hV hVG).Chron x y) : restrictedClock V hV hVG x < restrictedClock V hV hVG y := by
  obtain ⟨c, l, r, hc, hcl, hcr⟩ := h
  have ht := restrictedClock_lt_of_causalCurve V hV hVG c l r hc.causal
  rwa [hcl, hcr] at ht

theorem spacetime_isChronological : (restrictedSpacetime V hV hVG).IsChronological := by
  intro x hx
  exact lt_irrefl (restrictedClock V hV hVG x) (spacetime_chron_time_lt V hV hVG hx)


theorem restrictedSpacetime_c2_isChronological :
    (restrictedSpacetime V hV hVG).toC2.C2IsChronological :=
  ((restrictedSpacetime V hV hVG).toC2_isChronological_iff).mpr
    (spacetime_isChronological V hV hVG)

theorem restrictedSpacetime_not_allCausalGeodesicsConjugate
    (hSlice : unitSliceCoords ⊆ V) :
    ¬ (restrictedSpacetime V hV hVG).toC2.C2AllCausalGeodesicsConjugate := by
  intro hconj
  exact (RestrictedSlice.embeddedUnitSlice V hV hVG hSlice).contradiction_of_HP
    Minkowski.finrank_E4 (restrictedSpacetime_c2_isChronological V hV hVG) hconj

theorem negativeRegionSpacetime_c2_isChronological :
    negativeRegionSpacetime.toC2.C2IsChronological :=
  restrictedSpacetime_c2_isChronological good isOpen_good subset_rfl

theorem negativeRegionSpacetime_not_allCausalGeodesicsConjugate :
    ¬ negativeRegionSpacetime.toC2.C2AllCausalGeodesicsConjugate :=
  restrictedSpacetime_not_allCausalGeodesicsConjugate good isOpen_good subset_rfl
    unitSliceCoords_subset_good
end SingularityLab.Geometry.RadialWarp.ControlledTube
