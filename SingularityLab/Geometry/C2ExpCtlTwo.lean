import SingularityLab.Geometry.C2ExpRadial
import SingularityLab.Geometry.SG26CtlSpec
import SingularityLab.Geometry.C2TwoChart

/-!
# SG-26 M4b: strict `C²` two-chart control (§7.2)

`TwoChart.S` (metric not `C³` at `H.symm 0` in `eMinus`):

* `gamma_mul_geo`: the actual rescaled time axis `t ↦ gamma (c t)` is an actual space-time
  geodesic on `ℝ` (the SG-26 actual affine rescaling; `c = 0` the actual constant geodesic).
* `famC_eMinus_axis`, `famC_ePlus_axis`: SG-22 `locRep_along` identifies the actual family member of
  the data `(0, c e₀)` in **each** chart with `gamma (c ·)`; in `ePlus` the actual data are computed
  from the actual reading `cPlus`, whose derivative at `0` is `c e₀` (the actual transition
  derivative at `0` is the identity).
* `controlTwoChartExp`: both charts call the general main root at `H.symm 0`; for small `c` the
  same actual endpoint `gamma c` has `eMinus` reading `c e₀` and `ePlus` reading `c e₀ + c² e₁`,
  both logs read back `c e₀` by their own local uniqueness, the general Gauss identity is
  instantiated in both charts, and for `c ≠ 0` the two chart readings differ.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem gamma_mul_geo (c : ℝ) : S.IsSpacetimeGeodesic (fun t => gamma (c * t)) univ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h : (fun t : ℝ => gamma (0 * t)) = fun _ => gamma 0 := funext fun t => by rw [zero_mul]
    rw [h]
    exact S.isSpacetimeGeodesic_const _
  · have := gamma_isSpacetimeGeodesic.comp_mul hc
    rwa [preimage_univ] at this

theorem famC_eMinus_axis (c : ℝ) :
    S.famC eMinus 0 ((0 : E4), c • StrictC2.ev 0) = fun t => gamma (c * t) := by
  have h : EqOn (fun t => gamma (c * t)) (S.famC eMinus 0 (eMinus (gamma (c * 0)),
      deriv (fun t => eMinus (gamma (c * t))) 0)) univ :=
    (LorentzSpacetimeC2.locRep_along (S := S) (t₀ := 0) eMinus_mem
 (gamma_mul_geo c) (mem_univ 0)
      (by show gamma (c * 0) ∈ eMinus.source; rw [mul_zero]; exact gamma_mem_eMinus (by norm_num))).1.2
  have h1 : eMinus (gamma (c * 0)) = 0 := by rw [mul_zero, eMinus_apply, H_gamma, zero_smul]
  have h2 : deriv (fun t => eMinus (gamma (c * t))) 0 = c • StrictC2.ev 0 := by
    have hf : (fun t => eMinus (gamma (c * t))) = fun t : ℝ => (c * t) • StrictC2.ev 0 :=
      funext fun t => by rw [eMinus_apply, H_gamma]
    rw [hf]
    have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul c).smul_const (StrictC2.ev 0)
    rw [hd.deriv, mul_one]
  rw [h1, h2] at h
  exact funext fun t => (h (mem_univ t)).symm

theorem famC_ePlus_axis (c : ℝ) :
    S.famC ePlus 0 ((0 : E4), c • StrictC2.ev 0) = fun t => gamma (c * t) := by
  have h : EqOn (fun t => gamma (c * t)) (S.famC ePlus 0 (ePlus (gamma (c * 0)),
      deriv (fun t => ePlus (gamma (c * t))) 0)) univ :=
    (LorentzSpacetimeC2.locRep_along (S := S) (t₀ := 0) ePlus_mem
 (gamma_mul_geo c) (mem_univ 0)
      (by show gamma (c * 0) ∈ ePlus.source; rw [mul_zero]; exact gamma_mem_ePlus (by norm_num))).1.2
  have hf : (fun t => ePlus (gamma (c * t))) =
      fun t : ℝ => (c * t) • StrictC2.ev 0 + (c * t) ^ 2 • StrictC2.ev 1 :=
    funext fun t => congrFun ePlus_gamma (c * t)
  have h1 : ePlus (gamma (c * 0)) = 0 := by
    rw [mul_zero]
    exact (congrFun ePlus_gamma 0).trans (by simp [cPlus])

  have h2 : deriv (fun t => ePlus (gamma (c * t))) 0 = c • StrictC2.ev 0 := by
    rw [hf]
    have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul c).smul_const (StrictC2.ev 0)
    have hd2 := (((hasDerivAt_id' (0 : ℝ)).const_mul c).pow 2).smul_const (StrictC2.ev 1)
    have hsum : HasDerivAt (fun t : ℝ => (c * t) • StrictC2.ev 0 + (c * t) ^ 2 • StrictC2.ev 1)
        (c • StrictC2.ev 0) 0 := (hd1.fun_add hd2).congr_deriv (by simp)
    exact hsum.deriv
  rw [h1, h2] at h
  exact funext fun t => (h (mem_univ t)).symm

theorem norm_smul_ev_le (c : ℝ) (i : Fin 4) : ‖c • StrictC2.ev i‖ ≤ |c| := by
  rw [norm_smul, StrictC2.ev, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- **§7.2 strict `C²` two-chart control.** -/
theorem controlTwoChartExp : SG26Spec.ControlTwoChartExp := by
  have hpm : H.symm (0 : E4) ∈ eMinus.source := by
    show (H (H.symm 0)) 0 < 1
    rw [H.apply_symm_apply]
    simp
  have hpp : H.symm (0 : E4) ∈ ePlus.source := by
    show -1 < (H (H.symm 0)) 0
    rw [H.apply_symm_apply]
    simp
  have hxm : eMinus (H.symm 0) = 0 := by rw [eMinus_apply]; exact H.apply_symm_apply 0
  have hxp : ePlus (H.symm 0) = 0 := by
    show P (H (H.symm 0)) = 0
    rw [H.apply_symm_apply]
    simp [P]
  obtain ⟨ρm, κm, rm, Φm, hρm, hκm, hDm, hZm, hLm, hRm, hGm⟩ :=
    LorentzSpacetimeC2.uniformLocalExp S eMinus eMinus_mem _ hpm
  obtain ⟨ρp, κp, rp, Φp, hρp, hκp, hDp, hZp, hLp, hRp, hGp⟩ :=
    LorentzSpacetimeC2.uniformLocalExp S ePlus ePlus_mem _ hpp
  rw [hxm] at hDm hZm hLm hRm hGm
  rw [hxp] at hDp hZp hLp hRp hGp
  have hrm := hLm.1
  have hrp := hLp.1
  set ε := min (min ρm ρp) (min rm (min (rp / 2) 1)) with hε_def
  have hε : 0 < ε := lt_min (lt_min hρm hρp) (lt_min hrm (lt_min (by linarith) one_pos))
  refine ⟨control_metric.2.2.2.2.1, LorentzSpacetimeC2.expChartChange S, hxm, hxp, ?_, ?_,
    ρm, κm, rm, ρp, κp, rp, ε, Φm, Φp, hρm, hκm, hDm, hZm, hLm, hRm, hGm,
    hρp, hκp, hDp, hZp, hLp, hRp, hGp, hε, fun c hc => ?_⟩
  · rw [transition_mp_coe]
    simp [P]
  · intro w
    rw [transition_mp_coe, (hasFDerivAt_P 0).fderiv]
    simp [DP]
  · have hc1 : |c| < 1 := lt_of_lt_of_le hc ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hcm : c • StrictC2.ev 0 ∈ Metric.ball (0 : E4) ρm := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_smul_ev_le c 0) (lt_of_lt_of_le hc
        ((min_le_left _ _).trans (min_le_left _ _)))
    have hcp : c • StrictC2.ev 0 ∈ Metric.ball (0 : E4) ρp := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_smul_ev_le c 0) (lt_of_lt_of_le hc
        ((min_le_left _ _).trans (min_le_right _ _)))
    have hcrm : c • StrictC2.ev 0 ∈ Metric.ball (0 : E4) rm := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_smul_ev_le c 0) (lt_of_lt_of_le hc
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hcrp : c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1 ∈ Metric.ball (0 : E4) rp := by
      rw [Metric.mem_ball, dist_zero_right]
      have hb1 := norm_smul_ev_le c 0
      have hb2 := norm_smul_ev_le (c ^ 2) 1
      have hsq : |c ^ 2| ≤ |c| := by
        rw [abs_pow, sq]
        exact mul_le_of_le_one_left (abs_nonneg c) hc1.le
      have hcε : |c| < rp / 2 := lt_of_lt_of_le hc ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      calc ‖c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1‖
          ≤ ‖c • StrictC2.ev 0‖ + ‖c ^ 2 • StrictC2.ev 1‖ := norm_add_le _ _
        _ < rp := by linarith
    have hEm := famC_eMinus_axis c
    have hEp := famC_ePlus_axis c
    have hreadm : S.expRead eMinus 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0 := by
      show eMinus (S.famC eMinus 0 ((0 : E4), c • StrictC2.ev 0) 1) = c • StrictC2.ev 0
      rw [hEm]
      show eMinus (gamma (c * 1)) = c • StrictC2.ev 0
      rw [mul_one, eMinus_apply, H_gamma]

    have hreadp : S.expRead ePlus 0 (c • StrictC2.ev 0) =
        c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1 := by
      show ePlus (S.famC ePlus 0 ((0 : E4), c • StrictC2.ev 0) 1) = _
      rw [hEp]
      show ePlus (gamma (c * 1)) = _
      rw [mul_one]
      exact congrFun ePlus_gamma c

    have h0m : (0 : E4) ∈ Metric.ball (0 : E4) rm := Metric.mem_ball_self hrm
    have h0p : (0 : E4) ∈ Metric.ball (0 : E4) rp := Metric.mem_ball_self hrp
    have h0ρm : (0 : E4) ∈ Metric.ball (0 : E4) ρm := Metric.mem_ball_self hρm
    have h0ρp : (0 : E4) ∈ Metric.ball (0 : E4) ρp := Metric.mem_ball_self hρp
    have hΦm := hLm.2.2.2.2.2.2.1 0 h0m (c • StrictC2.ev 0) hcm (by rw [hreadm]; exact hcrm)
    have hΦp := hLp.2.2.2.2.2.2.1 0 h0p (c • StrictC2.ev 0) hcp (by rw [hreadp]; exact hcrp)
    rw [hreadm] at hΦm
    rw [hreadp] at hΦp
    refine ⟨hcm, hcp, fun t => congrFun hEm t, hEp.trans hEm.symm, ?_, ?_, hreadm, hreadp, hΦm,
      hΦp, fun u => (hGm 0 h0ρm _ hcm u).2.2.2.2.2.2.2,
      fun u => (hGp 0 h0ρp _ hcp u).2.2.2.2.2.2.2, fun hc0 h => ?_⟩
    · show S.famC eMinus 0 ((0 : E4), c • StrictC2.ev 0) 1 = gamma c
      rw [hEm]
      show gamma (c * 1) = gamma c
      rw [mul_one]
    · show S.famC ePlus 0 ((0 : E4), c • StrictC2.ev 0) 1 = gamma c
      rw [hEp]
      show gamma (c * 1) = gamma c
      rw [mul_one]

    · rw [hreadm, hreadp] at h
      have h1 := congrFun h 1
      simp [StrictC2.ev] at h1
      exact hc0 ((pow_eq_zero_iff two_ne_zero).1 h1.symm)


end TwoChart

end SingularityLab.Geometry
