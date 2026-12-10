import SingularityLab.Geometry.SG38Ctl
import SingularityLab.Geometry.SG38Main

/-!
# SG-38 consumer: the control family obtains its connection **through G30**

Same actual object `TwoChart.S` (strict `C²`, two charts).  The hypotheses of the general criterion
`SG38Spec.normalFamilyCriterion` (G30) are checked for the corrected family `famTC nuTC`:
chart-local `C²` regularity at every `(0,t)`, `t ∈ [0, 5/2]` (chart `eMinus` for `t < 2`, `ePlus`
otherwise — no single chart covers the family), first order `0`, second order `−28/125`; the null
base and the future base are **not** supplied here: G30 derives them from the null normal surface,
the future `ℓ(0)` and the maximal geodesic (G29).  The conclusion `∃ δ, IsFamilySurfaceConnection` is
obtained from G30; the audit checks that this proof does not reach the direct witness
`tcFamilyWitness`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38Spec.Control

open ContinuousLinearMap Filter Topology Set SG32Spec SG35Spec SG36Spec TwoChart

/-- Joint smoothness of the family reading in physical coordinates. -/
theorem contDiff_famPhys_joint : ContDiff ℝ 2 (fun p : ℝ × ℝ => famPhys nuTC p.1 p.2) := by
  have hφ : ContDiff ℝ 2 phiTC := contDiff_phiTC.of_le le_top
  have hν : ContDiff ℝ 2 nuTC := contDiff_nuTC.of_le le_top
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      -5 / 4 + p.2 - phiTC p.2 * p.1 ^ 2 / 4 + p.1 ^ 2 * nuTC p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ × ℝ => (0 : ℝ)
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      -5 / 4 + p.2 + phiTC p.2 * p.1 ^ 2 / 4 - p.1 ^ 2 * nuTC p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => phiTC p.2 * p.1
    fun_prop

/-- Joint smoothness of the family velocity in physical coordinates. -/
theorem contDiff_famVel_joint : ContDiff ℝ 2 (fun p : ℝ × ℝ => famVel nuD p.1 p.2) := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      1 - phiD p.2 * p.1 ^ 2 / 4 + p.1 ^ 2 * nuD p.2 / 2
    unfold phiD nuD; fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ × ℝ => (0 : ℝ)
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      1 + phiD p.2 * p.1 ^ 2 / 4 - p.1 ^ 2 * nuD p.2 / 2
    unfold phiD nuD; fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => phiD p.2 * p.1
    unfold phiD; fun_prop

theorem famTime_continuous : Continuous fun p : ℝ × ℝ => (famPhys nuTC p.1 p.2) 0 :=
  (continuous_apply 0).comp contDiff_famPhys_joint.continuous

theorem famTime_base (t : ℝ) : (famPhys nuTC 0 t) 0 = -5 / 4 + t := by
  simp [famPhys]

/-- **Chart-local regularity at every base point** (the chart depends on `t`). -/
theorem chartC2_famTC (t : ℝ) : IsChartC2FamilyAt (E := StrictC2.E4) (famTC nuTC) t := by
  by_cases ht : t < 2
  · refine ⟨eMinus, eMinus_mem, ?_, ?_, ?_⟩
    · have hlt : (famPhys nuTC (0 : ℝ) t) 0 < 1 := by rw [famTime_base]; linarith
      have hev := famTime_continuous.continuousAt.eventually_lt continuousAt_const
        (show (fun p : ℝ × ℝ => (famPhys nuTC p.1 p.2) 0) ((0 : ℝ), t) < 1 from hlt)
      filter_upwards [hev] with p hp
      rw [eMinus_source]
      show (H (famTC nuTC p.1 p.2)) 0 < 1
      rw [H_famTC]; exact hp
    · have hfun : famRead eMinus (famTC nuTC) = fun p : ℝ × ℝ => famPhys nuTC p.1 p.2 := by
        funext p; show eMinus (H.symm _) = _; rw [eMinus_apply', H_H_symm']
      rw [hfun]; exact contDiff_famPhys_joint.contDiffAt
    · have hfun : famVelRead eMinus (famTC nuTC) = fun p : ℝ × ℝ => famVel nuD p.1 p.2 := by
        funext p
        show deriv (fun r => eMinus (H.symm (famPhys nuTC p.1 r))) p.2 = _
        have h : (fun r => eMinus (H.symm (famPhys nuTC p.1 r))) = famPhys nuTC p.1 :=
          funext fun r => by rw [eMinus_apply', H_H_symm']
        rw [h]; exact (hasDerivAt_famVel_nu p.1 p.2).deriv
      rw [hfun]; exact contDiff_famVel_joint.contDiffAt
  · refine ⟨ePlus, ePlus_mem, ?_, ?_, ?_⟩
    · have hlt : -1 < (famPhys nuTC (0 : ℝ) t) 0 := by rw [famTime_base]; linarith [not_lt.1 ht]
      have hev := continuousAt_const.eventually_lt famTime_continuous.continuousAt
        (show (-1 : ℝ) < (fun p : ℝ × ℝ => (famPhys nuTC p.1 p.2) 0) ((0 : ℝ), t) from hlt)
      filter_upwards [hev] with p hp
      rw [ePlus_source]
      show -1 < (H (famTC nuTC p.1 p.2)) 0
      rw [H_famTC]; exact hp
    · have hfun : famRead ePlus (famTC nuTC) = fun p : ℝ × ℝ => P (famPhys nuTC p.1 p.2) := by
        funext p; show ePlus (H.symm _) = _; rw [ePlus_apply, H_H_symm']
      rw [hfun]; exact (contDiff_P.comp contDiff_famPhys_joint).contDiffAt
    · have hfun : famVelRead ePlus (famTC nuTC) = fun p : ℝ × ℝ =>
          famVel nuD p.1 p.2 + (2 * (famPhys nuTC p.1 p.2) 0 * (famVel nuD p.1 p.2) 0) •
            (StrictC2.ev 1 : StrictC2.E4) := by
        funext p
        show deriv (fun r => ePlus (H.symm (famPhys nuTC p.1 r))) p.2 = _
        have h : (fun r => ePlus (H.symm (famPhys nuTC p.1 r))) =
            fun r => P (famPhys nuTC p.1 r) :=
          funext fun r => by rw [ePlus_apply, H_H_symm']
        rw [h]
        have hd : HasDerivAt (fun r => P (famPhys nuTC p.1 r))
            (DP (famPhys nuTC p.1 p.2) (famVel nuD p.1 p.2)) p.2 :=
          (hasFDerivAt_P _).comp_hasDerivAt p.2 (hasDerivAt_famVel_nu p.1 p.2)
        rw [hd.deriv, DP_apply]
      rw [hfun]
      have h0 : ContDiff ℝ 2 fun p : ℝ × ℝ => (famPhys nuTC p.1 p.2) 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_famPhys_joint
      have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (famVel nuD p.1 p.2) 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_famVel_joint
      exact (contDiff_famVel_joint.add (((contDiff_const.mul h0).mul h1).smul
        contDiff_const)).contDiffAt

theorem famDensity_fun_nu (t : ℝ) :
    (fun s => famDensity TwoChart.S (famTC nuTC) s t) = fun s : ℝ => -(14 / 125) * s ^ 2 :=
  funext fun s => famDensity_nuTC s t

theorem deriv_density_nu : deriv (fun s : ℝ => -(14 / 125) * s ^ 2) = fun s => -(14 / 125) * (2 * s) := by
  funext s
  have h := (hasDerivAt_pow 2 s).const_mul (-(14 / 125) : ℝ)
  rw [h.deriv]
  ring

/-- **Consumer: the control family obtains its connection through G30.** -/
theorem tcFamilyViaCriterion : TCFamilyViaCriterion := by
  obtain ⟨hσ, -, hfut, -, hdom, hgeo⟩ := tcSurfaceData
  have hfirst : ∀ t ∈ Icc (0 : ℝ) (5 / 2),
      deriv (fun s => famDensity TwoChart.S (famTC nuTC) s t) 0 = 0 := by
    intro t _
    rw [famDensity_fun_nu, deriv_density_nu]
    ring
  have hsecond : ∀ t ∈ Icc (0 : ℝ) (5 / 2),
      deriv (deriv (fun s => famDensity TwoChart.S (famTC nuTC) s t)) 0 = -(28 / 125) := by
    intro t _
    rw [famDensity_fun_nu, deriv_density_nu]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_mul (-(14 / 125) : ℝ)
    rw [show (fun s : ℝ => -(14 / 125) * (2 * s)) = fun s => -(14 / 125) * (2 * id s) from rfl,
      h.deriv]
    norm_num
  have hbase : famTC nuTC 0 = normalGeo TwoChart.S sigTC ellTC 0 :=
    funext fun t => (famTC_base nuTC t).trans (hgeo t).symm
  have hend : ∀ s, famTC nuTC s (5 / 2) = normalGeo TwoChart.S sigTC ellTC 0 (5 / 2) := by
    intro s; rw [hgeo]; exact famTC_end nuTC nuTC_end s
  refine ⟨fun t _ => chartC2_famTC t, hfirst, hsecond, ?_⟩
  exact normalFamilyCriterion TwoChart.S 2 sigTC ellTC 0 (uStd 1) (5 / 2) (famTC nuTC)
    (by norm_num) hσ hfut (by rw [hdom]; exact subset_univ _) hbase
    (fun s => famTC_start nuTC nuTC_zero s) hend (fun t _ => chartC2_famTC t) hfirst
    (fun t ht => by rw [hsecond t ht]; norm_num)

end SG38Spec.Control

end SingularityLab.Geometry
