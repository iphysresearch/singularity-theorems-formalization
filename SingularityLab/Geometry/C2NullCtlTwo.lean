import SingularityLab.Geometry.C2NullMain
import SingularityLab.Geometry.SG25CtlSpec
import SingularityLab.Geometry.C2RadialCtlTwo
import SingularityLab.Geometry.C2TwoChartJField

/-!
# SG-25 §6.3: strict-`C²` two-chart null control with an only-`C¹` correction field

Same frozen objects: `TwoChart.S` (metric `C²`, not `C³` at `0`), the cross-chart null curve
`gammaN = H⁻¹(t(e₀+e₂))`, the parallel `nAux` (physical `(e₀−e₂)/2`, `g(K, nAux) = −1`).
`V = f e₁` (`f = 4 − t²`), `Z = ψ nAux` (`ψ = f a'`, `a' = 3t|t|`).  From the same actual
`covDA`/`riemA`/`gA`: `q_V = (a f' + a' f)² + a a'' f²`, `g(D_tZ, K) = −ψ'`, so
`Q = (a f' + a' f)² + a a'' f² − ψ'`; `Z`'s fixed-chart representative is not `C²` at `0` (else
`a'` would be `C²` and `|t|` differentiable at `0`).  The general common-family and
uniform-estimate bridges are **called**; no sign of `Q` and no conjugacy is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

local notation "e1" => (StrictC2.ev 1 : E4)
local notation "kP" => (StrictC2.ev 0 + StrictC2.ev 2 : E4)
local notation "uN" => ((1 / 2 : ℝ) • (StrictC2.ev 0 - StrictC2.ev 2) : E4)

theorem gA_ptN {A B : ℝ → E4} {u w : E4} {t : ℝ} (hA : A t = physField gammaN (fun _ => u) t)
    (hB : B t = physField gammaN (fun _ => w) t) :
    S.gA gammaN A B t = StrictC2.g (H (gammaN t)) u w := by
  show (S.met (gammaN t)).g _ (A t) (B t) = _
  rw [hA, hB]
  exact gA_physField gammaN (fun _ => u) (fun _ => w) t

theorem covDA_fe1_N {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    S.covDA gammaN (physField gammaN (fun r => c r • e1)) t =
      physField gammaN (fun _ => (c' + StrictC2.da t / StrictC2.a t * c t) • e1) t := by
  rw [covDA_physField (gammaN_curveDiff t) (hc.smul_const e1).differentiableAt, H_comp_gammaN]
  simp only [physField]
  rw [covD_null_field (hc.smul_const e1)]
  congr 1
  rw [add_smul]
  simp [StrictC2.ev]

theorem riemA_fe1_N (c : ℝ → ℝ) (t : ℝ) :
    S.riemA gammaN (physField gammaN (fun r => c r • e1)) (vel gammaN) (vel gammaN) t =
      physField gammaN (fun _ => (c t * (-(StrictC2.dda t / StrictC2.a t))) • e1) t := by
  rw [vel_gammaN_eq, riemA_physField]
  simp only [physField]
  congr 1
  have h1 := (StrictC2.metric.riemOp (H (gammaN t)) kP kP).map_smul (c t) e1
  simp only [LorentzMetricC2.riemOp_apply] at h1
  rw [h1, riem_e1_null_null, H_gammaN_zero, smul_smul]

theorem indexDensity_fe1_N {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    S.indexDensity gammaN (physField gammaN (fun r => c r • e1)) t =
      (StrictC2.a t * c' + StrictC2.da t * c t) ^ 2 +
        StrictC2.a t * StrictC2.dda t * c t ^ 2 := by
  have ha := (StrictC2.a_pos t).ne'
  simp only [LorentzSpacetimeC2.indexDensity]
  rw [gA_ptN (covDA_fe1_N hc) (covDA_fe1_N hc), gA_ptN (riemA_fe1_N c t) (physField_pt _ _ t),
    StrictC2.g_apply, StrictC2.g_apply, H_gammaN_zero]
  simp [StrictC2.ev]
  field_simp

theorem vTN_eq : SG25Spec.vTN = physField gammaN (fun r => (4 - r ^ 2) • e1) := rfl

theorem gA_covDA_vTN_vel (t : ℝ) :
    S.gA gammaN (S.covDA gammaN SG25Spec.vTN) (vel gammaN) t = 0 := by
  rw [vTN_eq, gA_ptN (covDA_fe1_N (hasDerivAt_fTC t)) (congrFun vel_gammaN_eq t),
    StrictC2.g_apply]
  simp [StrictC2.ev]

theorem zTN_eq : SG25Spec.zTN = physField gammaN (fun r => SG25Spec.psiTN r • uN) := by
  funext r
  simp only [SG25Spec.zTN, nAux, physField, toPref, map_smul]

theorem hasDerivAt_psiTN (t : ℝ) : HasDerivAt SG25Spec.psiTN
    (-2 * t * StrictC2.da t + (4 - t ^ 2) * StrictC2.dda t) t := by
  have h := (hasDerivAt_fTC t).fun_mul (StrictC2.hasDerivAt_da t)
  exact h.congr_deriv (by simp only [StrictC2.dda])

theorem covDA_zTN (t : ℝ) : S.covDA gammaN SG25Spec.zTN t = physField gammaN
    (fun _ => (-2 * t * StrictC2.da t + (4 - t ^ 2) * StrictC2.dda t) • uN) t := by
  rw [zTN_eq]
  have hw := (hasDerivAt_psiTN t).smul_const uN
  rw [covDA_physField (gammaN_curveDiff t) hw.differentiableAt, H_comp_gammaN]
  simp only [physField]
  rw [covD_null_field hw]
  congr 1
  simp [StrictC2.ev]

theorem gA_covDA_zTN_vel (t : ℝ) : S.gA gammaN (S.covDA gammaN SG25Spec.zTN) (vel gammaN) t =
    -(-2 * t * StrictC2.da t + (4 - t ^ 2) * StrictC2.dda t) := by
  rw [gA_ptN (covDA_zTN t) (congrFun vel_gammaN_eq t), StrictC2.g_apply]
  simp [StrictC2.ev]
  ring

theorem corrDensity_TN (t : ℝ) :
    S.corrDensity gammaN SG25Spec.vTN SG25Spec.zTN t = SG25Spec.qTN t := by
  simp only [LorentzSpacetimeC2.corrDensity]
  rw [gA_covDA_zTN_vel, vTN_eq, indexDensity_fe1_N (hasDerivAt_fTC t)]
  simp only [SG25Spec.qTN]
  ring

theorem c1Along_vTN : C1Along gammaN SG25Spec.vTN univ := fun t _ => by
  have hc := chart_mem_atlas E4 (gammaN t)
  have hev : rep (chartAt E4 (gammaN t)) gammaN SG25Spec.vTN =ᶠ[𝓝 t]
      fun r => (4 - r ^ 2) • e1 := by
    filter_upwards [eventually_mem_source (gammaN_isSpacetimeGeodesic.continuousAt S (mem_univ t))
      (mem_chart_source E4 (gammaN t))] with r hr
    exact rep_physField_e1 (mem_atlas_iff.1 hc) hr
  have hcd : ContDiffAt ℝ 1 (fun r : ℝ => (4 - r ^ 2) • e1) t := by fun_prop
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_da (t : ℝ) : ContDiffAt ℝ 1 StrictC2.da t :=
  LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on isOpen_univ (mem_univ t)
    (fun s _ => StrictC2.hasDerivAt_da s) (continuous_const.mul continuous_abs).continuousOn

theorem c1Along_zTN : C1Along gammaN SG25Spec.zTN univ := fun t ht => by
  have hn := LorentzSpacetimeC2.c1Along_of_parallel S gammaN_isSpacetimeGeodesic nAux_parallel t ht
  show ContDiffAt ℝ 1 (rep (chartAt E4 (gammaN t)) gammaN (fun r => SG25Spec.psiTN r • nAux r)) t
  rw [rep_fsmul]
  have hψ : ContDiffAt ℝ 1 SG25Spec.psiTN t := by
    have h1 : ContDiffAt ℝ 1 (fun r : ℝ => 4 - r ^ 2) t := by fun_prop
    exact h1.mul (contDiffAt_da t)
  exact hψ.smul hn

theorem not_contDiffAt_two_zTN :
    ¬ ContDiffAt ℝ 2 (rep (chartAt E4 (gammaN 0)) gammaN SG25Spec.zTN) 0 := by
  intro h
  have he : chartAt E4 (gammaN 0) = eMinus ∨ chartAt E4 (gammaN 0) = ePlus :=
    mem_atlas_iff.1 (chart_mem_atlas E4 (gammaN 0))
  have hsrc : ∀ᶠ r in 𝓝 (0 : ℝ), gammaN r ∈ (chartAt E4 (gammaN 0)).source :=
    eventually_mem_source (gammaN_isSpacetimeGeodesic.continuousAt S (mem_univ 0))
      (mem_chart_source E4 _)
  have hcomp : ∀ᶠ r in 𝓝 (0 : ℝ),
      rep (chartAt E4 (gammaN 0)) gammaN SG25Spec.zTN r 0 = SG25Spec.psiTN r * (1 / 2) := by
    filter_upwards [hsrc] with r hr
    rw [zTN_eq]
    rcases he with he | he
    · rw [he] at hr ⊢
      rw [rep_physField_eMinus gammaN _ hr]
      simp [StrictC2.ev]
    · rw [he] at hr ⊢
      rw [rep_physField_ePlus gammaN _ hr, DP_apply]
      simp [StrictC2.ev]
  have h0 : ContDiffAt ℝ 2 (fun r => rep (chartAt E4 (gammaN 0)) gammaN SG25Spec.zTN r 0) 0 :=
    contDiffAt_pi.1 h 0
  have hψ : ContDiffAt ℝ 2 SG25Spec.psiTN 0 := by
    refine (h0.const_smul (2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcomp] with r hr
    simp only [smul_eq_mul]
    rw [hr]
    ring
  have hda : ContDiffAt ℝ 2 StrictC2.da 0 := by
    have hden : ContDiffAt ℝ 2 (fun r : ℝ => 4 - r ^ 2) 0 := by fun_prop
    refine (hψ.div hden (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 2 by norm_num)]
      with r hr
    have hne : 4 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    show StrictC2.da r = (4 - r ^ 2) * StrictC2.da r / (4 - r ^ 2)
    field_simp

  have hdd : ContDiffAt ℝ 1 (deriv StrictC2.da) 0 :=
    StrictC2.contDiffAt_deriv_of_succ (n := 1) hda
  have hderiv : deriv StrictC2.da = fun t => 6 * |t| :=
    funext fun t => (StrictC2.hasDerivAt_da t).deriv
  rw [hderiv] at hdd
  have hdiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    refine ((hdd.differentiableAt (by norm_num)).const_mul (1 / 6 : ℝ)).congr_of_eventuallyEq

      (Eventually.of_forall fun t => ?_)
    show |t| = 1 / 6 * (6 * |t|)
    ring
  exact not_differentiableAt_abs_zero hdiff

theorem vTN_end {t : ℝ} (ht : 4 - t ^ 2 = 0) : SG25Spec.vTN t = 0 := by
  simp only [SG25Spec.vTN, physField, toPref, ht, zero_smul, map_zero]

theorem zTN_end {t : ℝ} (ht : 4 - t ^ 2 = 0) : SG25Spec.zTN t = 0 := by
  simp only [SG25Spec.zTN, SG25Spec.psiTN, ht, zero_mul, zero_smul]

end TwoChart

open TwoChart
open Filter Topology Set


/-- **§6.3** (`ControlTwoChartPeano`): the common-family and uniform-estimate bridges called on
the strict-`C²` two-chart null curve with an only-`C¹` correction field. -/
theorem controlTwoChartPeano : SG25Spec.ControlTwoChartPeano := by
  have hgeo := gammaN_isSpacetimeGeodesic
  have h2 : 4 - (2 : ℝ) ^ 2 = 0 := by norm_num
  have hm2 : 4 - (-2 : ℝ) ^ 2 = 0 := by norm_num
  obtain ⟨η, L, R, hη, hL, hR, -, hA, hE, hC⟩ := LorentzSpacetimeC2.corrCommonFamily S gammaN univ
    SG25Spec.vTN SG25Spec.zTN (-2) 2 hgeo (by norm_num) (subset_univ _) c1Along_vTN c1Along_zTN
  have hU := LorentzSpacetimeC2.corrEnergyUniform S gammaN univ SG25Spec.vTN SG25Spec.zTN (-2) 2
    hgeo (by norm_num) (subset_univ _) c1Along_vTN c1Along_zTN (fun t _ => gA_gammaN t)
    (fun t _ => gA_covDA_vTN_vel t)
  refine ⟨control_metric.2.2.2.2.1, gammaN_not_mem_eMinus (by norm_num),
    gammaN_not_mem_ePlus (by norm_num), hgeo, gA_gammaN, nAux_parallel, gA_vel_nAux,
    c1Along_vTN, c1Along_zTN, not_contDiffAt_two_zTN, vTN_end hm2, vTN_end h2, zTN_end hm2,
    zTN_end h2, gA_covDA_vTN_vel, fun t _ => corrDensity_TN t, fun s => ⟨?_, ?_⟩,
    ⟨η, L, R, hη, hL, hR, hA, hE, hC⟩, fun ε hε => ?_⟩
  · refine (S.radialVar_of_zero (V := fun r => SG25Spec.vTN r + (s / 2) • SG25Spec.zTN r) ?_
      s).1
    show SG25Spec.vTN (-2) + (s / 2) • SG25Spec.zTN (-2) = 0
    rw [vTN_end hm2, zTN_end hm2, smul_zero, add_zero]
  · refine (S.radialVar_of_zero (V := fun r => SG25Spec.vTN r + (s / 2) • SG25Spec.zTN r) ?_
      s).1
    show SG25Spec.vTN 2 + (s / 2) • SG25Spec.zTN 2 = 0
    rw [vTN_end h2, zTN_end h2, smul_zero, add_zero]
  · obtain ⟨δ, hδ, h⟩ := hU ε hε
    exact ⟨δ, hδ, fun s hs t ht => by rw [← corrDensity_TN t]; exact h s hs t ht⟩

end SingularityLab.Geometry
