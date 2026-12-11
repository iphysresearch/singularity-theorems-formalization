import SingularityLab.Geometry.C2TwoChart
import SingularityLab.Geometry.C2TwoChartFieldDefs

/-!
# SG-20 (controls): physical fields read through the actual chart derivatives

A physical (`H`-coordinate) field `w` along a curve is read in the preferred charts by
`physField` (inverse of the actual derivative of the physical coordinates).  This file proves the
chart dictionary for such readings: in any atlas chart `e`, `rep e γ (physField γ w) t` is the
actual inverse derivative of `phys e` applied to `w t` (`rep_physField`); in `eMinus` it is `w t`,
in `ePlus` it is `DP (ePlus (γ t)) (w t)`; along `gamma` the preferred reading is `w s` for
`s < 0` and `DP (cPlus s) (w s)` for `s ≥ 0`.  No parallelism or Jacobi property is used here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-- Abstract transport of an inverse through a factorisation `C = L ∘ M` of invertible maps. -/
theorem inv_transport {C L M : E4 →L[ℝ] E4} (hL : L.IsInvertible) (hC : C.IsInvertible)
    (h : C = L.comp M) (w : E4) : M (C.inverse w) = L.inverse w := by
  have h1 : C (C.inverse w) = w := hC.self_apply_inverse w
  have h2 : L (M (C.inverse w)) = w := by
    have h' := congrArg (fun K : E4 →L[ℝ] E4 => K (C.inverse w)) h
    simp only [ContinuousLinearMap.comp_apply] at h'
    exact h'.symm.trans h1
  have h3 := hL.inverse_apply_self (M (C.inverse w))
  rw [h2] at h3
  exact h3.symm

theorem inv_phys_eMinus (y w : E4) : (fderiv ℝ (phys eMinus) y).inverse w = w := by
  have h := (isInvertible_fderiv_phys eMinus_mem y).inverse_apply_self w
  have e : fderiv ℝ (phys eMinus) y w = w := by rw [fderiv_phys_eMinus]; rfl
  rw [e] at h
  exact h

theorem inv_phys_ePlus (y w : E4) : (fderiv ℝ (phys ePlus) y).inverse w = DP y w := by
  have h := (isInvertible_fderiv_phys ePlus_mem y).inverse_apply_self (DP y w)
  have e : fderiv ℝ (phys ePlus) y (DP y w) = w := by
    rw [fderiv_phys_ePlus]; exact DPinv_DP y w
  rw [e] at h
  exact h

theorem phys_chart {e : OpenPartialHomeomorph Carrier E4} {p : Carrier} (hp : p ∈ e.source) :
    phys e (e p) = H p := by
  simp only [phys, e.left_inv hp]

/-- **Chart dictionary for physical fields**: in every atlas chart `e ∋ γ t`, the actual
representative (through the actual transition derivative) of the preferred reading of `w` is the
inverse of the actual derivative of the physical coordinates applied to `w t`. -/
theorem rep_physField {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier)
    (γ : ℝ → Carrier) (w : ℝ → E4) {t : ℝ} (ht : γ t ∈ e.source) :
    rep e γ (physField γ w) t = (fderiv ℝ (phys e) (e (γ t))).inverse (w t) := by
  have hc : chartAt E4 (γ t) ∈ atlas E4 Carrier := chart_mem_atlas E4 (γ t)
  have htc : γ t ∈ (chartAt E4 (γ t)).source := mem_chart_source E4 (γ t)
  have hy := mem_transition_source htc ht
  have hτ := fderiv_phys_transition hc he hy
  rw [transition_apply_chart htc] at hτ
  have hL := isInvertible_fderiv_phys he (e (γ t))
  have hC := isInvertible_fderiv_phys hc (chartAt E4 (γ t) (γ t))
  exact inv_transport hL hC hτ (w t)

theorem rep_physField_eMinus (γ : ℝ → Carrier) (w : ℝ → E4) {t : ℝ} (ht : γ t ∈ eMinus.source) :
    rep eMinus γ (physField γ w) t = w t := by
  rw [rep_physField eMinus_mem γ w ht]; exact inv_phys_eMinus _ _

theorem rep_physField_ePlus (γ : ℝ → Carrier) (w : ℝ → E4) {t : ℝ} (ht : γ t ∈ ePlus.source) :
    rep ePlus γ (physField γ w) t = DP (ePlus (γ t)) (w t) := by
  rw [rep_physField ePlus_mem γ w ht]; exact inv_phys_ePlus _ _

/-- Preferred reading at a point whose preferred chart is `eMinus`. -/
theorem toPref_neg {p : Carrier} (h : (H p) 0 < 0) (w : E4) : toPref p w = w := by
  unfold toPref
  rw [chartAt_eq, if_pos h]
  exact inv_phys_eMinus _ w

/-- Preferred reading at a point whose preferred chart is `ePlus`. -/
theorem toPref_nonneg {p : Carrier} (h : ¬ (H p) 0 < 0) (w : E4) :
    toPref p w = DP (ePlus p) w := by
  unfold toPref
  rw [chartAt_eq, if_neg h]
  exact inv_phys_ePlus _ w

theorem physField_gamma_neg {s : ℝ} (hs : s < 0) (w : ℝ → E4) : physField gamma w s = w s := by
  show toPref (gamma s) (w s) = w s
  exact toPref_neg (p := gamma s) (by rw [H_gamma_zero]; exact hs) (w s)

theorem physField_gamma_nonneg {s : ℝ} (hs : 0 ≤ s) (w : ℝ → E4) :
    physField gamma w s = DP (cPlus s) (w s) := by
  have h : ePlus (gamma s) = cPlus s := congrFun ePlus_gamma s
  show toPref (gamma s) (w s) = DP (cPlus s) (w s)
  rw [toPref_nonneg (p := gamma s) (by rw [H_gamma_zero]; exact not_lt.2 hs) (w s), h]

end TwoChart

end SingularityLab.Geometry
