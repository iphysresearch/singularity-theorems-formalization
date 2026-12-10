import SingularityLab.Geometry.C2TwoChartNull

/-!
# SG-20 (controls): pairing and curvature of physical fields

Physical (`H`-coordinate) fields read in preferred charts (`physField`) along the two control
curves of the SG-19 space-time.  General dictionary facts only (no parallelism, Jacobi or frame
statement about a specific field):

* `gA_physField`: the actual pairing `S.gA` of two physical fields is the strict metric `StrictC2.g`
  at the physical point `H (γ t)` of the physical vectors (each actual chart metric is the
  pullback of the strict metric along the physical coordinates);
* `riemA_physField`: the actual curvature `S.riemA` of physical fields is the preferred reading of
  the strict curvature of the physical vectors (SG-18 tensoriality `riem_pullback`);
* `physField_add`, `vel_gamma_phys` (the actual velocity of `gamma` is the physical `e₀` read
  through the actual chart derivative), curve differentiability of `gamma` and `gammaN`, and the
  physical coordinates `H ∘ γ` of both curves as functions.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem H_comp_gamma : (fun r => H (gamma r)) = StrictC2.gam := funext fun r => H_gamma r

theorem H_comp_gammaN :
    (fun r => H (gammaN r)) = fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4) :=
  funext fun r => H_gammaN r

theorem gamma_curveDiff (s : ℝ) : CurveDiffAt (E := E4) gamma s :=
  gamma_isSpacetimeGeodesic.curveDiffAt S (mem_univ s)

theorem gammaN_curveDiff (s : ℝ) : CurveDiffAt (E := E4) gammaN s :=
  gammaN_isSpacetimeGeodesic.curveDiffAt S (mem_univ s)

theorem physField_add (γ : ℝ → Carrier) (w w' : ℝ → E4) (t : ℝ) :
    physField γ w t + physField γ w' t = physField γ (fun r => w r + w' r) t := by
  simp only [physField, toPref, map_add]

/-- The actual velocity of `gamma` is the physical `e₀` read through the actual chart derivative. -/
theorem vel_gamma_phys (s : ℝ) :
    vel (E := E4) gamma s = physField gamma (fun _ => StrictC2.ev 0) s := by
  rw [vel_gamma]
  by_cases hs : s < 0
  · rw [if_pos hs, physField_gamma_neg hs]
  · rw [if_neg hs, physField_gamma_nonneg (not_lt.1 hs), DP_apply, cPlus_zero]
    simp [StrictC2.ev]

theorem vel_gamma_eq : (vel (E := E4) gamma) = physField gamma (fun _ => StrictC2.ev 0) :=
  funext vel_gamma_phys

theorem vel_gammaN_eq :
    (vel (E := E4) gammaN) = physField gammaN (fun _ => (StrictC2.ev 0 + StrictC2.ev 2 : E4)) :=
  funext vel_gammaN_phys

/-- **Pairing of physical fields**: the actual `S.gA` is the strict metric at the physical point. -/
theorem gA_physField (γ : ℝ → Carrier) (u w : ℝ → E4) (t : ℝ) :
    S.gA γ (physField γ u) (physField γ w) t = StrictC2.g (H (γ t)) (u t) (w t) := by
  have hc : chartAt E4 (γ t) ∈ atlas E4 Carrier := chart_mem_atlas E4 (γ t)
  have htc : γ t ∈ (chartAt E4 (γ t)).source := mem_chart_source E4 (γ t)
  have hI := isInvertible_fderiv_phys hc (chartAt E4 (γ t) (γ t))
  have h1 : ∀ x : ℝ → E4,
      fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ t)) (physField γ x t) = x t :=
    fun x => hI.self_apply_inverse (x t)
  rw [S.gA_chart hc htc, rep_chartAt, rep_chartAt, metric_g, h1 u, h1 w, phys_chart htc]

/-- **Curvature of physical fields**: the actual `S.riemA` is the preferred reading of the strict
curvature of the physical vectors (tensoriality of the pulled-back curvature). -/
theorem riemA_physField (γ : ℝ → Carrier) (u v w : ℝ → E4) (t : ℝ) :
    S.riemA γ (physField γ u) (physField γ v) (physField γ w) t =
      physField γ (fun r => StrictC2.metric.riem (H (γ r)) (u r) (v r) (w r)) t := by
  have hc : chartAt E4 (γ t) ∈ atlas E4 Carrier := chart_mem_atlas E4 (γ t)
  have htc : γ t ∈ (chartAt E4 (γ t)).source := mem_chart_source E4 (γ t)
  have hV : chartAt E4 (γ t) (γ t) ∈ (physChart (chartAt E4 (γ t)) hc).V :=
    (chartAt E4 (γ t)).map_source htc
  have hI := isInvertible_fderiv_phys hc (chartAt E4 (γ t) (γ t))
  have h1 : ∀ x : ℝ → E4,
      fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ t)) (physField γ x t) = x t :=
    fun x => hI.self_apply_inverse (x t)
  have key := (physChart (chartAt E4 (γ t)) hc).riem_pullback hV (physField γ u t)
    (physField γ v t) (physField γ w t)
  simp only [physChart_φ] at key
  rw [h1 u, h1 v, h1 w, phys_chart htc] at key
  show (physChart (chartAt E4 (γ t)) hc).pullback.riem (chartAt E4 (γ t) (γ t))
      (physField γ u t) (physField γ v t) (physField γ w t) =
    (fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ t))).inverse
      (StrictC2.metric.riem (H (γ t)) (u t) (v t) (w t))
  rw [← key]
  exact (hI.inverse_apply_self _).symm

end TwoChart

end SingularityLab.Geometry
