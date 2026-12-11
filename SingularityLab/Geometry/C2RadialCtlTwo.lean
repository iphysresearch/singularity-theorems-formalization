import SingularityLab.Geometry.C2RadialTime
import SingularityLab.Geometry.SG23CtlSpec
import SingularityLab.Geometry.C2CompactCtl
import SingularityLab.Geometry.C2TwoChartPara
import SingularityLab.Geometry.C2TwoChartPair
import SingularityLab.Geometry.C2TwoChartCov
import SingularityLab.Geometry.C2TwoChartFlowCtl

/-!
# SG-23 §6.1 and §7.1 controls on the frozen strict-`C²` two-chart space-time `TwoChart.S`

* `indexDensity_fe1`: for a physical field `c(t) e₁` along `γT`, from the actual `covDA`
  (`covDA_physField`, `covD_gam_field`), `riemA` (`riemA_physField`, `riem_e1_e0_e0`) and `gA`
  (`gA_physField`): `q = (a c′ + a′ c)² + a a″ c²` (actual `g`, `Γ`, `R` of the same space-time).
* `control_twoChart`: `V = (4 − t²) e₁`, `I(V) = 5824/9` by actual integration (`|t|` split at
  `0`, polynomial antiderivatives), and the general SG-23 roots on `[-2,2]`.
* `control_twoChartSharp`: `Vsharp = (4 − t²) a′(t) e₁` is `C¹` along `γT`, its fixed-chart
  representative is not `C²` at `0` (else `|·|` would be differentiable at `0`), general roots.
* `negative_endpointDrift`: `G(s,t) = famT(s², t)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)

theorem physField_pt (γ : ℝ → Carrier) (w : ℝ → E4) (t : ℝ) :
    physField γ w t = physField γ (fun _ => w t) t := rfl

theorem gA_pt {A B : ℝ → E4} {u w : E4} {t : ℝ} (hA : A t = physField gamma (fun _ => u) t)
    (hB : B t = physField gamma (fun _ => w) t) :
    S.gA gamma A B t = StrictC2.g (H (gamma t)) u w := by
  show (S.met (gamma t)).g _ (A t) (B t) = _
  rw [hA, hB]
  exact gA_physField gamma (fun _ => u) (fun _ => w) t

theorem covDA_fe1 {c : ℝ → ℝ} {c' : ℝ} {t : ℝ} (hc : HasDerivAt c c' t) :
    S.covDA gamma (physField gamma (fun r => c r • e1)) t =
      physField gamma (fun _ => (c' + StrictC2.da t / StrictC2.a t * c t) • e1) t := by
  rw [covDA_physField (gamma_curveDiff t) (hc.smul_const e1).differentiableAt, H_comp_gamma]
  simp only [physField]
  rw [covD_gam_field (hc.smul_const e1)]
  congr 1
  rw [add_smul]
  simp [StrictC2.ev]

theorem riemA_fe1 (c : ℝ → ℝ) (t : ℝ) :
    S.riemA gamma (physField gamma (fun r => c r • e1)) (vel gamma) (vel gamma) t =
      physField gamma (fun _ => (c t * (-(StrictC2.dda t / StrictC2.a t))) • e1) t := by
  rw [vel_gamma_eq, riemA_physField]
  simp only [physField]
  congr 1
  have h1 := (StrictC2.metric.riemOp (H (gamma t)) e0 e0).map_smul (c t) e1
  simp only [LorentzMetricC2.riemOp_apply] at h1
  rw [h1, riem_e1_e0_e0, H_gamma_zero, smul_smul]

/-- `q_V` for a physical field `c(t) e₁` along `γT`. -/
theorem indexDensity_fe1 {c : ℝ → ℝ} {c' : ℝ} {t : ℝ} (hc : HasDerivAt c c' t) :
    S.indexDensity gamma (physField gamma (fun r => c r • e1)) t =
      (StrictC2.a t * c' + StrictC2.da t * c t) ^ 2 +
        StrictC2.a t * StrictC2.dda t * c t ^ 2 := by
  have ha := (StrictC2.a_pos t).ne'
  simp only [LorentzSpacetimeC2.indexDensity]
  rw [gA_pt (covDA_fe1 hc) (covDA_fe1 hc), gA_pt (riemA_fe1 c t) (physField_pt _ _ t),
    StrictC2.g_apply, StrictC2.g_apply, H_gamma_zero]
  simp [StrictC2.ev]
  field_simp

theorem vel_gamma_pt (t : ℝ) : vel gamma t = physField gamma (fun _ => e0) t := by
  rw [vel_gamma_eq]

theorem gA_fe1_vel (c : ℝ → ℝ) (t : ℝ) :
    S.gA gamma (physField gamma (fun r => c r • e1)) (vel gamma) t = 0 := by
  rw [gA_pt (physField_pt _ _ t) (vel_gamma_pt t), StrictC2.g_apply]
  simp [StrictC2.ev]

theorem isFuture_gamma (t : ℝ) : S.IsFutureVecC2 (gamma t) (vel gamma t) := by
  have hc : chartAt E4 (gamma t) ∈ atlas E4 Carrier := chart_mem_atlas E4 (gamma t)
  have hT : vel gamma t = S.timeVecC2 (gamma t) := by rw [vel_gamma_pt]; rfl
  show (S.met (gamma t)).g _ (S.timeVecC2 (gamma t)) (vel gamma t) < 0
  rw [hT]
  exact S.timeField_timelike _ hc _ ((chartAt E4 (gamma t)).map_source (mem_chart_source E4 _))

theorem physField_end {c : ℝ → ℝ} {t : ℝ} (h : c t = 0) :
    physField gamma (fun r => c r • e1) t = 0 := by
  simp only [physField, toPref, h, zero_smul, map_zero]

theorem rep_eventually_fe1 (c : ℝ → ℝ) (t : ℝ) :
    rep (chartAt E4 (gamma t)) gamma (physField gamma (fun r => c r • e1)) =ᶠ[𝓝 t]
      fun r => c r • e1 := by
  have hc := chart_mem_atlas E4 (gamma t)
  filter_upwards [eventually_mem_source (gamma_isSpacetimeGeodesic.continuousAt S (mem_univ t))
    (mem_chart_source E4 (gamma t))] with r hr
  exact rep_physField_e1 (mem_atlas_iff.1 hc) hr

theorem c1Along_fe1 {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) :
    C1Along gamma (physField gamma (fun r => c r • e1)) univ := fun t _ =>
  (hc.smul contDiff_const).contDiffAt.congr_of_eventuallyEq (rep_eventually_fe1 c t)

/-! ### `I(V) = 5824/9` -/

theorem hasDerivAt_Gp (t : ℝ) : HasDerivAt (fun t : ℝ => 48 * t ^ 2 + 4 / 3 * t ^ 3 - 24 * t ^ 4 +
    48 * t ^ 5 + 13 / 3 * t ^ 6 - 24 * t ^ 7 + 31 / 9 * t ^ 9)
    (96 * t + 4 * t ^ 2 - 96 * t ^ 3 + 240 * t ^ 4 + 26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8) t := by
  have h := ((((((((hasDerivAt_pow 2 t).const_mul (48 : ℝ)).add
    ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ))).sub ((hasDerivAt_pow 4 t).const_mul (24 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (48 : ℝ))).add ((hasDerivAt_pow 6 t).const_mul (13 / 3 : ℝ))).sub
    ((hasDerivAt_pow 7 t).const_mul (24 : ℝ))).add ((hasDerivAt_pow 9 t).const_mul (31 / 9 : ℝ)))
  exact h.congr_deriv (by norm_num; ring)

theorem hasDerivAt_Gm (t : ℝ) : HasDerivAt (fun t : ℝ => -48 * t ^ 2 + 4 / 3 * t ^ 3 + 24 * t ^ 4 +
    48 * t ^ 5 - 13 / 3 * t ^ 6 - 24 * t ^ 7 + 31 / 9 * t ^ 9)
    (-96 * t + 4 * t ^ 2 + 96 * t ^ 3 + 240 * t ^ 4 - 26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8) t := by
  have h := ((((((((hasDerivAt_pow 2 t).const_mul (-48 : ℝ)).add
    ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ))).add ((hasDerivAt_pow 4 t).const_mul (24 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (48 : ℝ))).sub ((hasDerivAt_pow 6 t).const_mul (13 / 3 : ℝ))).sub
    ((hasDerivAt_pow 7 t).const_mul (24 : ℝ))).add ((hasDerivAt_pow 9 t).const_mul (31 / 9 : ℝ)))
  exact h.congr_deriv (by norm_num; ring)

/-- The explicit index density of `vTC`. -/
noncomputable def qTC (t : ℝ) : ℝ :=
  (StrictC2.a t * (-2 * t) + StrictC2.da t * (4 - t ^ 2)) ^ 2 +
    StrictC2.a t * StrictC2.dda t * (4 - t ^ 2) ^ 2

theorem continuous_qTC : Continuous qTC := by
  unfold qTC StrictC2.a StrictC2.da StrictC2.dda
  fun_prop

theorem integral_qTC : ∫ t in (-2 : ℝ)..2, qTC t = 5824 / 9 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_qTC.intervalIntegrable _ _) (continuous_qTC.intervalIntegrable _ _)]
  have hm : ∫ t in (-2 : ℝ)..0, qTC t = ∫ t in (-2 : ℝ)..0, (-96 * t + 4 * t ^ 2 + 96 * t ^ 3 +
      240 * t ^ 4 - 26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at ht
    have hab : |t| = -t := abs_of_nonpos ht.2
    simp only [qTC, StrictC2.a, StrictC2.da, StrictC2.dda, hab]
    ring
  have hp : ∫ t in (0 : ℝ)..2, qTC t = ∫ t in (0 : ℝ)..2, (96 * t + 4 * t ^ 2 - 96 * t ^ 3 +
      240 * t ^ 4 + 26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    have hab : |t| = t := abs_of_nonneg ht.1
    simp only [qTC, StrictC2.a, StrictC2.da, StrictC2.dda, hab]
    ring
  rw [hm, hp, integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Gm x)
      ((by fun_prop : Continuous fun t : ℝ => -96 * t + 4 * t ^ 2 + 96 * t ^ 3 + 240 * t ^ 4 -
        26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Gp x)
      ((by fun_prop : Continuous fun t : ℝ => 96 * t + 4 * t ^ 2 - 96 * t ^ 3 + 240 * t ^ 4 +
        26 * t ^ 5 - 168 * t ^ 6 + 31 * t ^ 8).intervalIntegrable _ _)]
  norm_num

theorem hasDerivAt_fTC (t : ℝ) : HasDerivAt (fun r : ℝ => 4 - r ^ 2) (-2 * t) t := by
  have h := (hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_pow 2 t)
  exact h.congr_deriv (by norm_num)

end TwoChart

open TwoChart ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)

/-- **§6.1 strict-`C²` two-chart positive control** (`I = 5824/9`). -/
theorem control_twoChart : SG23Spec.ControlTwoChart := by
  have hgeo := gamma_isSpacetimeGeodesic
  have hC1 : C1Along gamma SG23Spec.vTC univ :=
    c1Along_fe1 (c := fun r => 4 - r ^ 2) (contDiff_const.sub (contDiff_id.pow 2))
  have hV1 : SG23Spec.vTC (-2) = 0 := physField_end (c := fun r => 4 - r ^ 2) (by norm_num)
  have hV2 : SG23Spec.vTC 2 = 0 := physField_end (c := fun r => 4 - r ^ 2) (by norm_num)
  have hq : ∀ t, S.indexDensity gamma SG23Spec.vTC t = qTC t := fun t =>
    indexDensity_fe1 (c := fun r => 4 - r ^ 2) (hasDerivAt_fTC t)
  have hI : S.indexForm gamma SG23Spec.vTC (-2) 2 = 5824 / 9 := by
    show (∫ t in (-2 : ℝ)..2, S.indexDensity gamma SG23Spec.vTC t) = _
    simp only [hq]
    exact integral_qTC
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFP, hJP, hEP, hPT, -⟩ :=
    (timelikeSecondVariation (E := E4) (X := Carrier)) S gamma univ SG23Spec.vTC (-2) 2 hgeo
      (by norm_num) (subset_univ _) hC1 (fun t _ => gA_gamma t) (fun t _ => isFuture_gamma t)
      hV1 hV2 (fun t _ => gA_fe1_vel _ t)
  obtain ⟨-, -, -, -, -, -, -, δE, -, -, -, -, hI₁, -, -⟩ := id hEP
  rw [hI] at hI₁
  obtain ⟨δ, hδ, -, -, -, L₁, hLd, hL₁0, hL₁d⟩ := id hPT
  rw [hI] at hL₁d
  refine ⟨hgeo, hC1, hV1, hV2, gamma_not_mem_eMinus (by norm_num),
    gamma_not_mem_ePlus (by norm_num), fun e he t ht => rep_physField_e1 (mem_atlas_iff.1 he) ht,
    gA_gamma, isFuture_gamma, fun t => gA_fe1_vel _ t, hq, hI, η, L, R, hη, hLa, hbR, hFP, hJP,
    hEP, hPT, fun s => ⟨(S.radialVar_of_zero hV1 s).1, (S.radialVar_of_zero hV2 s).1⟩, hI₁,
    δ, hδ, L₁, hLd, hL₁0, hL₁d⟩

/-- **§6.1 `C¹`-only field control** (`Vsharp`). -/
theorem control_twoChartSharp : SG23Spec.ControlTwoChartSharp := by
  have hda1 : ContDiff ℝ 1 StrictC2.da := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (StrictC2.hasDerivAt_da t).differentiableAt, ?_⟩
    rw [show deriv StrictC2.da = fun t => 6 * |t| from
      funext fun t => (StrictC2.hasDerivAt_da t).deriv]
    fun_prop
  have hc : ContDiff ℝ 1 (fun r : ℝ => (4 - r ^ 2) * StrictC2.da r) :=
    (contDiff_const.sub (contDiff_id.pow 2)).mul hda1
  have hC1 : C1Along gamma SG23Spec.vSharp univ :=
    c1Along_fe1 (c := fun r => (4 - r ^ 2) * StrictC2.da r) hc
  have hV1 : SG23Spec.vSharp (-2) = 0 :=
    physField_end (c := fun r => (4 - r ^ 2) * StrictC2.da r) (by norm_num)
  have hV2 : SG23Spec.vSharp 2 = 0 :=
    physField_end (c := fun r => (4 - r ^ 2) * StrictC2.da r) (by norm_num)
  have hnot : ¬ ContDiffAt ℝ 2 (rep (chartAt E4 (gamma 0)) gamma SG23Spec.vSharp) 0 := by
    intro h
    have h1 : ContDiffAt ℝ 2 (fun r : ℝ => ((4 - r ^ 2) * StrictC2.da r) • e1) 0 :=
      h.congr_of_eventuallyEq (rep_eventually_fe1 (fun r => (4 - r ^ 2) * StrictC2.da r) 0).symm
    have h2 : ContDiffAt ℝ 2 (fun r : ℝ => (4 - r ^ 2) * StrictC2.da r) 0 := by
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
        1).contDiff.contDiffAt.comp (0 : ℝ) h1
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      simp [StrictC2.ev]
    have hinv : ContDiffAt ℝ 2 (fun r : ℝ => (4 - r ^ 2)⁻¹) 0 :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).inv (by norm_num)
    have h3 : ContDiffAt ℝ 2 StrictC2.da 0 := by
      refine (hinv.mul h2).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ r in 𝓝 (0 : ℝ), (4 : ℝ) - r ^ 2 ≠ 0 :=
        (continuous_const.sub (continuous_pow 2)).continuousAt.eventually_ne (by norm_num)
      filter_upwards [hne] with r hr
      field_simp
    have h4 : ContDiffAt ℝ 1 (fun x => fderiv ℝ StrictC2.da x 1) 0 :=
      (h3.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have h5 : DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
      have := h4.differentiableAt (by norm_num)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      show 6 * |x| = fderiv ℝ StrictC2.da x 1
      rw [← deriv, (StrictC2.hasDerivAt_da x).deriv]
    have h6 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have := h5.const_mul (1 / 6 : ℝ)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only
      ring
    exact not_differentiableAt_abs_zero h6
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFP, hJP, hEP, hend⟩ :=
    (radialSecondVariation (E := E4) (X := Carrier)) S gamma univ SG23Spec.vSharp (-2) 2 hgeoS
      (by norm_num) (subset_univ _) hC1
  exact ⟨hC1, hnot, hV1, hV2, η, L, R, hη, hLa, hbR, hFP, hJP, hEP, (hend hV1 hV2).1⟩
where
  hgeoS : S.IsSpacetimeGeodesic gamma univ := gamma_isSpacetimeGeodesic

/-- **§7.1 negative control**: first-order endpoint kernel without finite-`s` endpoint fixing. -/
theorem negative_endpointDrift : SG23Spec.NegativeEndpointDrift := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    have := hasDerivAt_pow 2 (0 : ℝ); simpa using this
  refine ⟨fun s => famT_isGeodesic (s ^ 2), fun t => ?_, fun t => ?_, ?_, ?_, fun s hs => ?_⟩
  · show famT ((0 : ℝ) ^ 2) t = gamma t
    rw [zero_pow two_ne_zero, famT_zero]
  · show vel (fun s => famT (s ^ 2) t) 0 = 0
    have hc : HasDerivAt (fun s : ℝ => t • e0 + (s ^ 2) • e1) ((0 : ℝ) • e1) 0 :=
      (hsq.smul_const e1).const_add _
    have := vel_H_symm hc
    rw [zero_smul] at this
    simp only [toPref, map_zero] at this
    exact this
  · have hE : HasDerivAt (fun σ => phaseRead eMinus famT σ (-2)) (e1, (0 : E4)) ((0 : ℝ) ^ 2) := by
      simpa using hasDerivAt_eMinus_famT (t := -2) (by norm_num)
    have h := hE.scomp (h := fun s : ℝ => s ^ 2) (0 : ℝ) hsq
    exact h.congr_deriv (by simp)
  · have hE : HasDerivAt (fun σ => phaseRead ePlus famT σ 2) (e1, (0 : E4)) ((0 : ℝ) ^ 2) := by
      simpa using hasDerivAt_ePlus_famT (t := 2) (by norm_num)
    have h := hE.scomp (h := fun s : ℝ => s ^ 2) (0 : ℝ) hsq
    exact h.congr_deriv (by simp)
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    constructor
    · intro h
      have := congrArg (fun p => (H p) 1) h
      simp [SG23Spec.driftFam, famT, gamma, StrictC2.ev] at this
      exact hs this
    · intro h
      have := congrArg (fun p => (H p) 1) h
      simp [SG23Spec.driftFam, famT, gamma, StrictC2.ev] at this
      exact hs this

end SingularityLab.Geometry
