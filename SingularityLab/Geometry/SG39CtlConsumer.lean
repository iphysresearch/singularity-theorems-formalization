import SingularityLab.Geometry.SG39Ctl
import SingularityLab.Geometry.SG39Main

/-!
# SG-39 consumers: the general theorems applied in the same actual object `TwoChart.S`

* `tcCorrectionViaG33`: `famXTC → famXA` is a normalized chart-local correction with the
  curvature-bearing profile `nuX = −f²(a a′ − c₀)/2` at every `t ∈ [0, 5/2]` — in `eMinus` for `t < 2`
  (`N = ν e₀`, `L = e₀`) and in `ePlus` otherwise (`N = ν e₀ + (2τν + s²ν²) e₁`,
  `L = e₀ + 2τ e₁`); G33 (normalized) then gives `Q_{famXA} = Q_{famXTC} − 4 ν_X′`.  Note that
  `famXA`'s `t`-velocity is **not** jointly `C²` (its profile derivative contains `a a″`), so this is
  outside the SG-38 G27/G28 regularity class.
* `tcSurfaceFamilyViaG34`: G34/G35 applied to the actual SG-35 surface-start family (radial pieces
  are actual exponential families) in `TwoChart.S` with `τ = 1`, `t₁ = 2`, `b = 5/2`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec.Control

open ContinuousLinearMap Filter Topology Set MeasureTheory SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec
  SG38Spec.Control TwoChart SG39Spec

local notation "e0" => (StrictC2.ev 0 : StrictC2.E4)
local notation "e1" => (StrictC2.ev 1 : StrictC2.E4)

/-! ### Consumer A: G33 in both atlas charts -/

theorem hasDerivAt_nuX (t : ℝ) : HasDerivAt nuX (-(kA t) / 2) t :=
  (hasDerivAt_mA t).neg.div_const 2

/-- SG-38's `x` family in physical coordinates. -/
noncomputable def fxPhys (s t : ℝ) : StrictC2.E4 := ![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0]

theorem famXTC_eq : famXTC = fun s t => H.symm (fxPhys s t) := rfl

theorem famXA_eq_corr (s t : ℝ) : famXAPhys s t = fxPhys s t + s ^ 2 • (nuX t • e0) := by
  funext k
  fin_cases k <;> simp [famXAPhys, fxPhys, nuX, fX, StrictC2.ev]
  ring

theorem hasDerivAt_fxPhys (s r : ℝ) : HasDerivAt (fxPhys s) (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) r :=
  hasDerivAt_famXTCPhys s r

theorem contDiff_fxPhys_s (t : ℝ) : ContDiff ℝ 2 fun s => fxPhys s t := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun _ : ℝ => -5 / 4 + t
    fun_prop
  · show ContDiff ℝ 2 fun s : ℝ => s * (1 - 2 * t / 5)
    fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ => -5 / 4 + t
    fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ)
    fun_prop

theorem contDiff_vel_s : ContDiff ℝ 2 fun s : ℝ => (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun _ : ℝ => (1 : ℝ)
    fun_prop
  · show ContDiff ℝ 2 fun s : ℝ => -(2 / 5) * s
    fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ => (1 : ℝ)
    fun_prop
  · show ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ)
    fun_prop

theorem continuous_nuX : Continuous nuX := by
  have h := continuous_iff_continuousAt.2 fun t => (hasDerivAt_nuX t).continuousAt
  exact h

theorem fxPhys_time (s t : ℝ) : fxPhys s t 0 = -5 / 4 + t := by simp [fxPhys]

theorem famXAPhys_time' (s t : ℝ) : famXAPhys s t 0 = -5 / 4 + t + s ^ 2 * nuX t := by
  rw [famXA_eq_corr]; simp [fxPhys, StrictC2.ev]

theorem time_eventually_lt {t : ℝ} (ht : -5 / 4 + t < 1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), t), famXTC p.1 p.2 ∈ eMinus.source ∧ famXA p.1 p.2 ∈ eMinus.source := by
  have c1 : Continuous fun p : ℝ × ℝ => -5 / 4 + p.2 + p.1 ^ 2 * nuX p.2 :=
    by have := continuous_nuX; fun_prop
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), -5 / 4 + p.2 < 1 :=
    (continuous_const.add continuous_snd).continuousAt.eventually_lt continuousAt_const ht
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), -5 / 4 + p.2 + p.1 ^ 2 * nuX p.2 < 1 :=
    c1.continuousAt.eventually_lt continuousAt_const (by simpa using ht)
  filter_upwards [h1, h2] with p hp1 hp2
  refine ⟨?_, ?_⟩
  · rw [eMinus_source]
    show (H (H.symm (fxPhys p.1 p.2))) 0 < 1
    rw [H_H_symm', fxPhys_time]; exact hp1
  · rw [eMinus_source]
    show (H (H.symm (famXAPhys p.1 p.2))) 0 < 1
    rw [H_H_symm', famXAPhys_time']; exact hp2

theorem time_eventually_gt {t : ℝ} (ht : -1 < -5 / 4 + t) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), t), famXTC p.1 p.2 ∈ ePlus.source ∧ famXA p.1 p.2 ∈ ePlus.source := by
  have c1 : Continuous fun p : ℝ × ℝ => -5 / 4 + p.2 + p.1 ^ 2 * nuX p.2 :=
    by have := continuous_nuX; fun_prop
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), -1 < -5 / 4 + p.2 :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_snd).continuousAt ht
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), -1 < -5 / 4 + p.2 + p.1 ^ 2 * nuX p.2 :=
    continuousAt_const.eventually_lt c1.continuousAt (by simpa using ht)
  filter_upwards [h1, h2] with p hp1 hp2
  refine ⟨?_, ?_⟩
  · rw [ePlus_source]
    show -1 < (H (H.symm (fxPhys p.1 p.2))) 0
    rw [H_H_symm', fxPhys_time]; exact hp1
  · rw [ePlus_source]
    show -1 < (H (H.symm (famXAPhys p.1 p.2))) 0
    rw [H_H_symm', famXAPhys_time']; exact hp2

theorem ev0_vec : e0 = (![1, 0, 0, 0] : StrictC2.E4) := by
  funext k; fin_cases k <;> simp [StrictC2.ev]

/-- The correction in `eMinus`. -/
theorem corr_eMinus {t : ℝ} (ht : t < 2) : IsChartCorrectionAt TwoChart.S famXTC famXA t nuX := by
  have hfun : ∀ s, (fun r => eMinus (famXTC s r)) = fxPhys s := fun s =>
    funext fun r => by rw [famXTC_eq, eMinus_apply', H_H_symm']
  have hvel : ∀ s, famVelRead eMinus famXTC (s, t) = (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) :=
    fun s => by
      show deriv (fun r => eMinus (famXTC s r)) t = _
      rw [hfun s]; exact (hasDerivAt_fxPhys s t).deriv
  have hNd : deriv (fun r => nuX r • e0) t = (-(kA t) / 2) • e0 :=
    ((hasDerivAt_nuX t).smul_const e0).deriv
  refine ⟨eMinus, eMinus_mem, fun _ r => nuX r • e0, fun _ => e0, ?_, ?_, ?_, ?_, ?_, ?_,
    Eventually.of_forall fun r => rfl, (hasDerivAt_nuX t).differentiableAt,
    differentiableAt_const _, ?_⟩
  · filter_upwards [time_eventually_lt (by linarith : -5 / 4 + t < 1)] with p hp
    refine ⟨hp.1, hp.2, ?_⟩
    show eMinus (H.symm (famXAPhys p.1 p.2)) = eMinus (H.symm (fxPhys p.1 p.2)) + _
    rw [eMinus_apply', eMinus_apply', H_H_symm', H_H_symm', famXA_eq_corr]
  · refine Eventually.of_forall fun s => ⟨?_, ((hasDerivAt_nuX t).smul_const e0).differentiableAt⟩
    rw [hfun s]; exact (hasDerivAt_fxPhys s t).differentiableAt
  · have h : (fun s => eMinus (famXTC s t)) = fun s => fxPhys s t :=
      funext fun s => by rw [famXTC_eq, eMinus_apply', H_H_symm']
    rw [h]; exact (contDiff_fxPhys_s t).contDiffAt
  · have h : (fun s => famVelRead eMinus famXTC (s, t)) =
        fun s : ℝ => (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) := funext hvel
    rw [h]; exact contDiff_vel_s.contDiffAt
  · exact contDiffAt_const
  · have h : (fun s : ℝ => deriv (fun r => nuX r • e0) t) = fun _ => (-(kA t) / 2) • e0 :=
      funext fun _ => hNd
    rw [h]; exact contDiffAt_const
  · refine Eventually.of_forall fun r => ?_
    have hd : deriv (fun r' => eMinus (famXTC 0 r')) r = (![1, -(2 / 5) * 0, 1, 0] : StrictC2.E4) := by
      rw [hfun 0]; exact (hasDerivAt_fxPhys 0 r).deriv
    rw [hd, metric_eMinus_g, ev0_vec, strictC2_g_vec]
    norm_num

/-- `P(y + s²ν e₀) = P y + s²(ν e₀ + (2 y⁰ ν + s² ν²) e₁)`. -/
theorem P_corr (y : StrictC2.E4) (s ν : ℝ) :
    P (y + s ^ 2 • (ν • e0)) = P y + s ^ 2 • (ν • e0 + (2 * y 0 * ν + s ^ 2 * ν ^ 2) • e1) := by
  funext k
  fin_cases k <;> simp [P, StrictC2.ev]
  ring

/-- The correction in `ePlus`. -/
theorem corr_ePlus {t : ℝ} (ht : 2 ≤ t) : IsChartCorrectionAt TwoChart.S famXTC famXA t nuX := by
  set N : ℝ → ℝ → StrictC2.E4 := fun s r =>
    nuX r • e0 + (2 * (-5 / 4 + r) * nuX r + s ^ 2 * nuX r ^ 2) • e1 with hNdef
  set Nd : ℝ → StrictC2.E4 := fun s => (-(kA t) / 2) • e0 +
    (2 * nuX t + 2 * (-5 / 4 + t) * (-(kA t) / 2) + s ^ 2 * (2 * nuX t * (-(kA t) / 2))) • e1
    with hNddef
  have hfun : ∀ s, (fun r => ePlus (famXTC s r)) = fun r => P (fxPhys s r) := fun s =>
    funext fun r => by rw [famXTC_eq, ePlus_apply, H_H_symm']
  have hvelP : ∀ s r, HasDerivAt (fun r => P (fxPhys s r))
      ((![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) +
        (2 * fxPhys s r 0 * (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) 0) • e1) r :=
    fun s r => hasDerivAt_P_comp (hasDerivAt_fxPhys s r)
  have hNder : ∀ s, HasDerivAt (fun r => N s r) (Nd s) t := by
    intro s
    have h1 := (hasDerivAt_nuX t).smul_const e0
    have hτ : HasDerivAt (fun r : ℝ => 2 * (-5 / 4 + r)) 2 t := by
      simpa using ((hasDerivAt_id t).const_add (-5 / 4 : ℝ)).const_mul (2 : ℝ)
    have h2 := ((hτ.mul (hasDerivAt_nuX t)).add (((hasDerivAt_nuX t).pow 2).const_mul (s ^ 2))).smul_const e1
    refine (h1.add h2).congr_deriv ?_
    simp only [hNddef]
    module
  refine ⟨ePlus, ePlus_mem, N, fun r => e0 + (2 * (-5 / 4 + r)) • e1, ?_, ?_, ?_, ?_, ?_, ?_,
    Eventually.of_forall fun r => ?_, (hasDerivAt_nuX t).differentiableAt, ?_, ?_⟩
  · filter_upwards [time_eventually_gt (by linarith : -1 < -5 / 4 + t)] with p hp
    refine ⟨hp.1, hp.2, ?_⟩
    show ePlus (H.symm (famXAPhys p.1 p.2)) = ePlus (H.symm (fxPhys p.1 p.2)) + _
    rw [ePlus_apply, ePlus_apply, H_H_symm', H_H_symm', famXA_eq_corr, P_corr, fxPhys_time]
  · refine Eventually.of_forall fun s => ⟨?_, (hNder s).differentiableAt⟩
    rw [hfun s]; exact (hvelP s t).differentiableAt
  · have h : (fun s => ePlus (famXTC s t)) = fun s => P (fxPhys s t) :=
      funext fun s => by rw [famXTC_eq, ePlus_apply, H_H_symm']
    rw [h]; exact (contDiff_P.comp (contDiff_fxPhys_s t)).contDiffAt
  · have h : (fun s => famVelRead ePlus famXTC (s, t)) = fun s : ℝ =>
        (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) + (2 * (-5 / 4 + t) * 1) • e1 := by
      funext s
      show deriv (fun r => ePlus (famXTC s r)) t = _
      rw [hfun s, (hvelP s t).deriv, fxPhys_time]
      simp
    rw [h]
    exact (contDiff_vel_s.add contDiff_const).contDiffAt
  · show ContDiffAt ℝ 2 (fun s : ℝ => nuX t • e0 + (2 * (-5 / 4 + t) * nuX t + s ^ 2 * nuX t ^ 2) • e1) 0
    fun_prop
  · have h : (fun s : ℝ => deriv (fun r => N s r) t) = Nd := funext fun s => (hNder s).deriv
    rw [h, hNddef]
    fun_prop
  · show nuX r • e0 + (2 * (-5 / 4 + r) * nuX r + (0 : ℝ) ^ 2 * nuX r ^ 2) • e1 =
      nuX r • (e0 + (2 * (-5 / 4 + r)) • e1)
    rw [smul_add, smul_smul]
    congr 1
    congr 1
    ring
  · have h : HasDerivAt (fun r : ℝ => e0 + (2 * (-5 / 4 + r)) • e1) ((2 : ℝ) • e1) t := by
      have := ((((hasDerivAt_id t).const_add (-5 / 4 : ℝ)).const_mul (2 : ℝ)).smul_const e1).const_add e0
      simpa using this
    exact h.differentiableAt
  · refine Eventually.of_forall fun r => ?_
    have hd : deriv (fun r' => ePlus (famXTC 0 r')) r =
        (![1, -(2 / 5) * 0, 1, 0] : StrictC2.E4) + (2 * (-5 / 4 + r) * 1) • e1 := by
      rw [hfun 0, (hvelP 0 r).deriv, fxPhys_time]
      simp
    rw [hd, metric_ePlus_g]
    have hy : (ePlus (famXTC 0 r)) 0 = -5 / 4 + r := by
      rw [famXTC_eq, ePlus_apply, H_H_symm', P_zero, fxPhys_time]
    rw [hy]
    simp [StrictC2.ev]

theorem famXTC_base (r : ℝ) : famXTC 0 r = gamTC r := by
  show H.symm (fxPhys 0 r) = H.symm ![-5 / 4 + r, 0, -5 / 4 + r, 0]
  congr 1
  funext k
  fin_cases k <;> simp [fxPhys]

/-- **Consumer A.** -/
theorem tcCorrectionViaG33 : TCCorrectionViaG33 := by
  intro t _
  have hc : IsChartCorrectionAt TwoChart.S famXTC famXA t nuX := by
    by_cases ht : t < 2
    · exact corr_eMinus ht
    · exact corr_ePlus (not_lt.1 ht)
  obtain ⟨-, -, -, -, h⟩ := (correctionCoefficient TwoChart.S).2 famXTC famXA gamTC univ t nuX
    gamTC_geo (mem_univ t) (Eventually.of_forall famXTC_base) hc
  exact ⟨hc, h⟩

/-! ### Consumer B: G34/G35 on the actual SG-35 family -/

theorem rep_physField_v0 {γ : ℝ → Carrier} {w : ℝ → StrictC2.E4}
    {e : OpenPartialHomeomorph Carrier StrictC2.E4} (he : e = eMinus ∨ e = ePlus) {t : ℝ}
    (ht : γ t ∈ e.source) (hw : w t 0 = 0) : rep e γ (physField γ w) t = w t := by
  rcases he with rfl | rfl
  · exact rep_physField_eMinus γ _ ht
  · rw [rep_physField_ePlus γ _ ht, DP_apply, hw]
    simp

theorem c1Along_VB : C1Along gamTC VB univ := by
  intro t _
  have hc := chart_mem_atlas StrictC2.E4 (gamTC t)
  have hev : rep (chartAt StrictC2.E4 (gamTC t)) gamTC VB =ᶠ[𝓝 t]
      fun r => fX r • ((StrictC2.ev 1 : StrictC2.E4) + (3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4)) := by
    filter_upwards [eventually_mem_source (gamTC_geo.continuousAt TwoChart.S (mem_univ t))
      (mem_chart_source StrictC2.E4 (gamTC t))] with r hr
    exact rep_physField_v0 (mem_atlas_iff.1 hc) hr (by simp [StrictC2.ev])
  exact (contDiff_fX.smul contDiff_const).contDiffAt.congr_of_eventuallyEq hev

theorem VB_zero : VB 0 = surfTan (E := StrictC2.E4) sigTC 0 wB := by
  rw [surfTan_sigTC]
  simp only [VB, physField]
  rw [toPref_neg (by rw [H_gamTC_time]; norm_num)]
  funext k
  fin_cases k <;> simp [fX, wB, uStd, StrictC2.ev]

theorem VB_end : VB (5 / 2) = 0 := by
  simp only [VB, physField, fX]
  norm_num
  simp [toPref]

theorem consumerB_hyps :
    IsNullNormalSurfaceAt TwoChart.S sigTC ellTC 0 ∧
    normalGeo TwoChart.S sigTC ellTC 0 = gamTC ∧ normalDom TwoChart.S sigTC ellTC 0 = univ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, normalGeo TwoChart.S sigTC ellTC 0 t ∈
      (chartAt StrictC2.E4 (sigTC 0)).source := by
  obtain ⟨hσ, hch, -, -, hdom, hgeo⟩ := tcSurfaceData
  have hg : normalGeo TwoChart.S sigTC ellTC 0 = gamTC := funext hgeo
  refine ⟨hσ, hg, hdom, fun t ht => ?_⟩
  rw [hg, hch, eMinus_source]
  show (H (gamTC t)) 0 < 1
  rw [H_gamTC_time]
  linarith [ht.2]

/-- **Consumer B.** -/
theorem tcSurfaceFamilyViaG34 : TCSurfaceFamilyViaG34 := by
  obtain ⟨hσ, hg, hdom, hsrc⟩ := consumerB_hyps
  obtain ⟨-, -, -, -, hST, hVX0, hVXb, -, -, -⟩ := tcXIndexData
  have hVX : C1Along (normalGeo TwoChart.S sigTC ellTC 0) VX (normalDom TwoChart.S sigTC ellTC 0) := by
    rw [hg, hdom]; exact c1Along_VX
  have hVB : C1Along (normalGeo TwoChart.S sigTC ellTC 0) VB (normalDom TwoChart.S sigTC ellTC 0) := by
    rw [hg, hdom]; exact c1Along_VB
  have hb : (5 / 2 : ℝ) ∈ normalDom TwoChart.S sigTC ellTC 0 := by rw [hdom]; exact mem_univ _
  have hVX0' : VX 0 = surfTan (E := StrictC2.E4) sigTC 0 (uStd 0) := by
    rw [hVX0, hST]
  -- the `x` direction
  have GX := surfaceDensityIndex TwoChart.S 2 sigTC ellTC 0 (uStd 0) hσ VX VX 1 2 (5 / 2) hVX hVX
    (by norm_num) (by norm_num) (by norm_num) hb hVX0' rfl hVXb hsrc
  have DX := surfaceCorrectionDichotomy TwoChart.S 2 sigTC ellTC 0 (uStd 0) hσ VX VX 1 2 (5 / 2) hVX
    hVX (by norm_num) (by norm_num) (by norm_num) hb hVX0' rfl hVXb hsrc
  obtain ⟨-, -, -, -, -, -, -, -, iX, -, hIX, -⟩ := GX
  have iq : IntervalIntegrable (TwoChart.S.indexDensity gamTC VX) volume 0 (5 / 2) := by
    have h : TwoChart.S.indexDensity gamTC VX = fun t => 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + kX t :=
      funext indexDensity_VX_eq
    rw [h]; exact ((continuous_const.mul continuous_aτsq).add continuous_kX).intervalIntegrable _ _
  have hSIX : surfaceIndex TwoChart.S sigTC ellTC 0 (uStd 0) VX VX 2 (5 / 2) =
      TwoChart.S.indexForm gamTC VX 0 (5 / 2) + chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0) := by
    simp only [surfaceIndex]
    rw [hg]
    unfold LorentzSpacetimeC2.indexForm
    rw [intervalIntegral.integral_add_adjacent_intervals (iq.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Icc_subset_Icc le_rfl (by norm_num))) (iq.mono_set (by
      rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 5 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Icc_subset_Icc (by norm_num) le_rfl))]
  have hXval : 2 * surfaceIndex TwoChart.S sigTC ellTC 0 (uStd 0) VX VX 2 (5 / 2) =
      ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
    rw [hSIX, indexForm_VX, chi_p, integral_a2_double]; ring
  have hSIXnn : 0 ≤ surfaceIndex TwoChart.S sigTC ellTC 0 (uStd 0) VX VX 2 (5 / 2) := by
    have h := integral_a2_pos
    rw [integral_a2_double] at hXval
    linarith
  -- the mixed direction
  have hVB0 := VB_zero
  have GB := surfaceDensityIndex TwoChart.S 2 sigTC ellTC 0 wB hσ VB VB 1 2 (5 / 2) hVB hVB
    (by norm_num) (by norm_num) (by norm_num) hb hVB0 rfl VB_end hsrc
  have DB := surfaceCorrectionDichotomy TwoChart.S 2 sigTC ellTC 0 wB hσ VB VB 1 2 (5 / 2) hVB hVB
    (by norm_num) (by norm_num) (by norm_num) hb hVB0 rfl VB_end hsrc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hIB, -⟩ := GB
  have iqB : IntervalIntegrable (TwoChart.S.indexDensity gamTC VB) volume 0 (5 / 2) := by
    have h : TwoChart.S.indexDensity gamTC VB =
        fun t => 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + kX t + 36 / 25 :=
      funext fun t => by rw [indexDensity_VB, indexDensity_VX_eq]
    rw [h]
    exact (((continuous_const.mul continuous_aτsq).add continuous_kX).add
      continuous_const).intervalIntegrable _ _
  have hSIB : surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) = 5 / 4 * avgB := by
    simp only [surfaceIndex]
    rw [hg]
    have hadd : TwoChart.S.indexForm gamTC VB 0 2 + TwoChart.S.indexForm gamTC VB 2 (5 / 2) =
        TwoChart.S.indexForm gamTC VB 0 (5 / 2) := by
      unfold LorentzSpacetimeC2.indexForm
      exact intervalIntegral.integral_add_adjacent_intervals (iqB.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Icc_subset_Icc le_rfl (by norm_num))) (iqB.mono_set (by
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 5 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Icc_subset_Icc (by norm_num) le_rfl))
    rw [hadd]
    exact mixedIndex
  refine ⟨?_, fun ν ν' hνc h0 hb' hder hint => DX.2 hSIXnn ν ν' hνc h0 hb' hder hint, ?_, ?_⟩
  · rw [hIX, hXval]
  · rw [hIB, hSIB]; ring
  · obtain ⟨ν, h0, hb', -, hder, -⟩ := DB.1
    refine ⟨ν, h0, hb', fun t ht => ?_⟩
    have h := hder t ht
    rw [hSIB] at h
    convert h using 2
    ring

end SG39Spec.Control

end SingularityLab.Geometry
