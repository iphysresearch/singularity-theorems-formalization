import SingularityLab.Geometry.SG29CtlSpec
import SingularityLab.Geometry.SG29CtlSurgery
import SingularityLab.Geometry.C2ExpCtlHalf

/-!
# SG-29 §7.2: the nonlinear time-axis parameter `τ(t) = t + t²`, consuming §5 and refuting §6

On `SH`, `npt t = chart⁻¹((t + t²) e₀)` on `[0, δ]`: its actual length is `δ + δ² = ρ_x(y)` at
`y = npt δ`, so the frozen radial upper bound proves `LengthMaxIn` on `C = R` **internally**.  At
`m = δ/2` the two `C¹` pieces `t ↦ npt(t + δ/2)` and `t ↦ npt(δ/2 + t)` have the **same** actual
velocity (positive proportionality with `k = 1`, consumed from the §5 statement form), but the
parametrisation is genuinely nonlinear: an actual geodesic agrees with `npt` on `[0,δ]` only if its
affine preferred-chart reading `t ↦ c + t v` matches `t ↦ (t + t²)e₀` at every point of `[0,δ]`,
which is impossible.  Hence this is **not** a §6 instance: length-maximality plus differentiability
does not imply that the parametrisation is affine.

No geodesic convexity and no global maximality is claimed.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec

section HalfNonlin

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- The chart reading of `npt`. -/
theorem npt_chart (t : ℝ) : chart (npt t) = nlParam t • StrictC2.ev 0 := by
  show chart (chart.symm (nlParam t • StrictC2.ev 0)) = _
  exact chart_symm_chart_h (by simp [StrictC2.ev])

/-- The derivative of the nonlinear parameter. -/
theorem nlParam_hasDerivAt (t : ℝ) : HasDerivAt nlParam (1 + 2 * t) t := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h := (hasDerivAt_id t).add h2
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => by
    simp [nlParam, Pi.add_apply]))

/-- Continuity of the nonlinear parameter. -/
theorem nlParam_continuous : Continuous nlParam := by
  unfold nlParam
  fun_prop

/-- Smoothness of the nonlinear parameter. -/
theorem nlParam_contDiffAt (t : ℝ) : ContDiffAt ℝ 1 nlParam t := by
  unfold nlParam
  fun_prop

/-- The actual velocity of `npt` in the preferred chart. -/
theorem npt_deriv (t : ℝ) :
    deriv (fun s => chart (npt s)) t = (1 + 2 * t) • StrictC2.ev 0 := by
  have hfun : (fun s => chart (npt s)) = fun s => nlParam s • StrictC2.ev 0 :=
    funext npt_chart
  rw [hfun]
  have hs : HasDerivAt (fun s : ℝ => nlParam s • StrictC2.ev 0)
      ((1 + 2 * t) • StrictC2.ev 0) t :=
    (nlParam_hasDerivAt t).smul_const _
  exact hs.deriv

/-- The actual velocity of `npt`. -/
theorem npt_vel (t : ℝ) :
    vel (E := StrictC2.E4) npt t = (1 + 2 * t) • StrictC2.ev 0 := by
  show deriv (fun s => chart (npt s)) t = _
  exact npt_deriv t

/-- The actual metric pairing along `npt`. -/
theorem npt_gA (t : ℝ) :
    SH.gA npt (vel npt) (vel npt) t = -((1 + 2 * t) ^ 2) := by
  have hcont : ContinuousAt npt t :=
    (chart.continuousAt_symm (by
      rw [chart_target]
      show (nlParam t • StrictC2.ev 0 : StrictC2.E4) 1 < 1
      simp [StrictC2.ev])).comp (f := fun s => nlParam s • StrictC2.ev 0)
      ((nlParam_continuous.continuousAt).smul_const _)
  have hcd : ContDiffAt ℝ 1 (fun r => chart (npt r)) t := by
    have hfun : (fun r => chart (npt r)) = fun r => nlParam r • StrictC2.ev 0 :=
      funext npt_chart
    rw [hfun]
    exact (nlParam_contDiffAt t).smul_const _
  have hd : CurveDiffAt (E := StrictC2.E4) npt t :=
    ⟨hcont, hcd.differentiableAt (by norm_num)⟩
  rw [gA_vel_chart (S := SH) hd chart_mem (by rw [chart_source]; exact mem_univ _)]
  show (SH.metric chart chart_mem).g (chart (npt t))
    (deriv (fun s => chart (npt s)) t) (deriv (fun s => chart (npt s)) t) = _
  rw [npt_deriv, metric_half, Minkowski.eta_apply]
  simp [StrictC2.ev]
  ring

/-- The actual proper time of `npt` on `[0,δ]`. -/
theorem npt_properTime {δ : ℝ} (hδ : 0 < δ) :
    SH.properTimeC2 npt 0 δ = δ + δ ^ 2 := by
  unfold properTimeC2
  have hcongr : ∫ t in (0 : ℝ)..δ, Real.sqrt (-(SH.gA npt (vel npt) (vel npt) t))
      = ∫ t in (0 : ℝ)..δ, (1 + 2 * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    show Real.sqrt (-(SH.gA npt (vel npt) (vel npt) t)) = 1 + 2 * t
    rw [npt_gA t]
    have ht' : t ∈ Icc (0 : ℝ) δ := by
      rwa [uIcc_of_le hδ.le] at ht
    have h1 : (0 : ℝ) ≤ 1 + 2 * t := by linarith [ht'.1]
    rw [show -(-((1 + 2 * t) ^ 2)) = (1 + 2 * t) ^ 2 by ring]
    exact Real.sqrt_sq h1
  rw [hcongr]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun t : ℝ => t + t ^ 2) (1 + 2 * t) t := by
    intro t _
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h := (hasDerivAt_id t).add h2
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => by
      simp [Pi.add_apply]))
  rw [integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  ring

/-- §7.2 **the nonlinear time-axis parameter**. -/
theorem controlSHNonlinearParam : ControlSHNonlinearParam := by
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  have hRM : RadialMaxProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ :=
    hA.2.2.2.2.2.2.2.2
  set δ : ℝ := min (ri / 8) (min (ρ / 8) (min (ro / 8) (1 / 8))) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hδri8 : δ ≤ ri / 8 := by rw [hδdef]; exact min_le_left _ _
  have hδro8 : δ ≤ ro / 8 := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ18 : δ ≤ 1 / 8 := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ < 1 := by linarith
  have hδlt : δ < 1 / 4 := by linarith
  have hδri : nlParam δ < ri := by
    rw [nlParam]
    have hsq : δ ^ 2 ≤ δ := by nlinarith [hδpos, hδ1]
    nlinarith [hδri8, hsq, hδpos, hri]
  have hnlδ_nonneg : 0 ≤ nlParam δ := by rw [nlParam]; nlinarith
  have hnlδ_lt_ro : nlParam δ < ro := by
    rw [nlParam]
    have hsq : δ ^ 2 ≤ δ := by nlinarith [hδpos, hδ1]
    nlinarith [hδro8, hsq, hδpos, hro]
  -- generic membership and bounds, for `t ∈ Icc 0 δ`
  have hmemR : ∀ t ∈ Icc (0 : ℝ) δ,
      npt t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    have hnl_nonneg : 0 ≤ nlParam t := by rw [nlParam]; nlinarith [ht.1]
    have hnl_le : nlParam t ≤ nlParam δ := by
      rw [nlParam, nlParam]
      nlinarith [mul_self_le_mul_self ht.1 ht.2, ht.1, hδpos]
    refine mem_ballSet ?_ ?_
    · show (nlParam t • StrictC2.ev 0 : StrictC2.E4) 1 < 1
      simp [StrictC2.ev]
    · exact (norm_smul_ev0_le hnl_nonneg).trans_lt (lt_of_le_of_lt hnl_le hnlδ_lt_ro)
  -- the `C¹` future causal piece on `[0,δ]`
  have hcc : SH.CCPiece npt 0 δ := by
    refine ⟨hδpos, fun t ht => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- continuity
      exact (chart.continuousAt_symm (by
        rw [chart_target]
        show (nlParam t • StrictC2.ev 0 : StrictC2.E4) 1 < 1
        simp [StrictC2.ev])).comp (f := fun s => nlParam s • StrictC2.ev 0)
        ((nlParam_continuous.continuousAt).smul_const _)
    · -- `C¹` in the preferred chart
      have hfun : (fun r => chartAt E4 (npt t) (npt r)) = fun r => nlParam r • StrictC2.ev 0 := by
        funext r
        rw [chartAt_eq]
        exact npt_chart r
      rw [hfun]
      exact (nlParam_contDiffAt t).smul_const _
    · -- nonzero velocity
      rw [npt_vel t]
      intro h
      have h2 := congrFun h 0
      simp [StrictC2.ev] at h2
      linarith [ht.1]
    · -- causal
      rw [npt_gA t]
      nlinarith
    · -- future directed
      show (SH.met (npt t)).g (chartAt E4 (npt t) (npt t)) (SH.timeVecC2 (npt t))
        (vel (E := StrictC2.E4) npt t) < 0
      have hmet : SH.met (npt t) = SH.metric chart chart_mem := rfl
      rw [hmet]
      show Minkowski.eta (StrictC2.ev 0) (vel (E := StrictC2.E4) npt t) < 0
      rw [npt_vel, Minkowski.eta_apply]
      simp [StrictC2.ev]
      nlinarith [ht.1]
  -- the frozen radial data from `0` to `npt δ`
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hyU : npt δ ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    refine mem_ballSet ?_ ?_
    · show (nlParam δ • StrictC2.ev 0 : StrictC2.E4) 1 < 1
      simp [StrictC2.ev]
    · exact (norm_smul_ev0_le hnlδ_nonneg).trans_lt hδri
  have hLz : logVec chart Φ (chart.symm 0) (npt δ) = nlParam δ • StrictC2.ev 0 := by
    show Φ (chart (chart.symm 0)) (chart (npt δ)) = _
    rw [chart_zero_h, npt_chart]
    apply log_half hA
    exact (norm_smul_ev0_le hnlδ_nonneg).trans_lt (by
      have h : nlParam δ < 2 * δ := by rw [nlParam]; nlinarith [hδpos, hδ1]
      have h2 : 2 * δ ≤ 2 * (1 / 8) := by linarith
      have h3 : nlParam δ < ro := hnlδ_lt_ro
      have h4 : nlParam δ < 1 / 2 := by linarith
      exact lt_min h3 h4)
  have heta : Minkowski.eta (nlParam δ • StrictC2.ev 0) (nlParam δ • StrictC2.ev 0)
      = -(nlParam δ) ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have heta_e0 : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) (nlParam δ • StrictC2.ev 0)
      = -(nlParam δ) := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hrel0xy : SH.logRel0 chart chart_mem Φ (chart.symm 0) (npt δ) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0)) (logVec chart Φ (chart.symm 0) (npt δ))
    rw [chart_zero_h, hLz, coneC0]
    refine ⟨?_, ?_⟩
    · rw [metric_half, heta]; nlinarith
    · rw [metric_half, timeField_half, heta_e0]; linarith
  have hQ : SH.logQ chart chart_mem Φ (chart.symm 0) (npt δ) = -(nlParam δ) ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (npt δ)) (logVec chart Φ (chart.symm 0) (npt δ)) = _
    rw [chart_zero_h, hLz, metric_half, heta]
  have hρxy : SH.logRho chart chart_mem Φ (chart.symm 0) (npt δ) = nlParam δ := by
    rw [logRho, hQ, show -(-(nlParam δ) ^ 2) = (nlParam δ) ^ 2 by ring]
    exact Real.sqrt_sq hnlδ_nonneg
  have hPT : SH.properTimeC2 npt 0 δ = nlParam δ := by
    rw [npt_properTime hδpos, nlParam]
  have hchainStart : npt 0 = chart.symm 0 := by
    show chart.symm (nlParam 0 • StrictC2.ev 0) = chart.symm 0
    rw [show nlParam 0 = 0 from by rw [nlParam]; ring, zero_smul]
  refine ⟨δ, ρ, κ, ro, ri, Φ, hδpos, hδlt, hδri, hA, ?_, ?_, ?_, ?_⟩
  · -- `[0,δ]` sits in `R`
    intro t ht
    exact hmemR t ht
  · -- `LengthMaxIn`
    refine ⟨PWC2.piece npt hcc (fun _ _ => rfl), ?_, ?_⟩
    · intro t ht
      exact hmemR t ht
    · intro d u v hd hdR hdu hdv
      have hbound := (hRM (chart.symm 0) hxU (npt δ) hyU hrel0xy)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv])
      rw [hρxy] at hbound
      rw [hPT]
      exact hbound
  · -- positive proportionality with `k = 1`
    refine ⟨1, by norm_num, ?_, rfl⟩
    have hv1 : vel (E := StrictC2.E4) (fun t => npt (t + δ / 2)) 0
        = vel (E := StrictC2.E4) npt (δ / 2) := by
      have h := vel_comp_affine_local (E := StrictC2.E4) (X := HX) npt 1 (δ / 2) 0
      simpa using h
    have hv2 : vel (E := StrictC2.E4) (fun t => npt (δ / 2 + t)) 0
        = vel (E := StrictC2.E4) npt (δ / 2) := by
      have hfun : (fun t : ℝ => npt (δ / 2 + t)) = fun t : ℝ => npt (1 * t + δ / 2) := by
        funext t; congr 1; ring
      rw [hfun]
      have h := vel_comp_affine_local (E := StrictC2.E4) (X := HX) npt 1 (δ / 2) 0
      simpa using h
    rw [hv1, hv2]
    exact (one_smul ℝ _).symm
  · -- no actual geodesic agrees with `npt` on `[0,δ]`
    rintro ⟨Γ, J, hgeo, hsub, heq⟩
    have h0J : (0 : ℝ) ∈ J := hsub ⟨le_refl 0, hδpos.le⟩
    have haff := chart_affine hgeo h0J
    have hΓ0 : chart (Γ 0) = 0 := by
      have h1 : npt 0 = Γ 0 := heq ⟨le_refl 0, hδpos.le⟩
      rw [← h1, hchainStart]
      exact chart_zero_h
    set v : StrictC2.E4 := deriv (fun s => chart (Γ s)) 0 with hv
    have hlin : ∀ t ∈ Icc (0 : ℝ) δ, chart (Γ t) = t • v := by
      intro t ht
      rw [haff t (hsub ht), hΓ0, zero_add]
    have hval : ∀ t ∈ Icc (0 : ℝ) δ, nlParam t • StrictC2.ev 0 = t • v := by
      intro t ht
      have h1 : chart (Γ t) = nlParam t • StrictC2.ev 0 := by
        have h2 : npt t = Γ t := heq ht
        rw [← h2]
        exact npt_chart t
      rw [← h1]
      exact hlin t ht
    have hδ2pos : (0 : ℝ) < δ / 2 := by linarith
    have hδ2mem : δ / 2 ∈ Icc (0 : ℝ) δ := ⟨hδ2pos.le, by linarith⟩
    have hδmem : δ ∈ Icc (0 : ℝ) δ := ⟨hδpos.le, le_refl δ⟩
    have e1 := congrFun (hval (δ / 2) hδ2mem) 0
    have e2 := congrFun (hval δ hδmem) 0
    simp [StrictC2.ev, Pi.smul_apply] at e1 e2
    have hδ2ne : δ / 2 ≠ 0 := by linarith
    have hv0 : v 0 = 1 + δ / 2 := by
      have hnl : nlParam (δ / 2) = δ / 2 + (δ / 2) ^ 2 := by rw [nlParam]
      have h1 : δ / 2 + (δ / 2) ^ 2 = δ / 2 * v 0 := by rw [← hnl]; exact e1
      have h2 : δ / 2 * (1 + δ / 2) = δ / 2 * v 0 := by
        rw [← h1]; ring
      exact (mul_left_cancel₀ hδ2ne h2).symm
    have hv0' : v 0 = 1 + δ := by
      have hnl : nlParam δ = δ + δ ^ 2 := by rw [nlParam]
      have h1 : δ + δ ^ 2 = δ * v 0 := by rw [← hnl]; exact e2
      have h2 : δ * (1 + δ) = δ * v 0 := by rw [← h1]; ring
      exact (mul_left_cancel₀ hδpos.ne' h2).symm
    linarith [hv0, hv0', hδpos]

end HalfNonlin

end SG29Spec

end SingularityLab.Geometry
