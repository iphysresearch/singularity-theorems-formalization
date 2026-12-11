import SingularityLab.Geometry.SG29CtlSpec
import SingularityLab.Geometry.SG28CtlHalf

/-!
# SG-29 §7.1 (a): the same-direction time-axis control, actually consuming §5–§6

On `SH`, `x = chart⁻¹ 0`, `z = chart⁻¹(λ e₀)`, `y = chart⁻¹(3λ e₀)`, the two affine pieces
`tlA λ` (`[0,1]`) and `tlB λ` (`[1,2]`) are actual chart-linear curves of the frozen SG-27 data;
the spliced length is `λ + 2λ = 3λ = ρ_x(y)`, so the frozen radial upper bound proves
`LengthMaxIn` on `C = R` **internally**; §5 then gives `k = 2`, and §6 one common actual maximal
geodesic. The original spliced parametrisation is not differentiable at the join in the preferred
chart (left derivative `λe₀`, right derivative `2λe₀`).

No model maximality or non-differentiability is assumed.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec

section HalfTL

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- (reading) the time axis is the chart-linear curve through `0` with direction `e₀`. -/
theorem gammaH_eq_symm (s : ℝ) : gammaH s = chart.symm (s • StrictC2.ev 0) := by
  rw [chart_symm_apply (show (s • StrictC2.ev 0 : StrictC2.E4) ∈ U by
    rw [mem_U]; simp [StrictC2.ev])]
  rfl

/-- §7.1 **the same-direction time-axis control**. -/
theorem controlSHTLSplice : ControlSHTLSplice := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, hUopen, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  refine ⟨ρ, κ, ro, ri, Φ, min (ri / 16) (min (ro / 16) (min (1 / 32) (ρ / 16))), hA,
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by norm_num) (by linarith))), ?_⟩
  intro lam hlam hlamε
  dsimp only
  have hl1 : lam < ri / 16 := lt_of_lt_of_le hlamε (min_le_left _ _)
  have hl2 : lam < min (ro / 16) (min (1 / 32) (ρ / 16)) :=
    lt_of_lt_of_le hlamε (min_le_right _ _)
  have hl3 : lam < ro / 16 := lt_of_lt_of_le hl2 (min_le_left _ _)
  have hl4 : lam < min (1 / 32) (ρ / 16) := lt_of_lt_of_le hl2 (min_le_right _ _)
  have hl5 : lam < 1 / 32 := lt_of_lt_of_le hl4 (min_le_left _ _)
  have hl6 : lam < ρ / 16 := lt_of_lt_of_le hl4 (min_le_right _ _)
  have hlri : lam < ri := by linarith
  have hlro : lam < ro := by linarith
  have hlρ : lam < ρ := by linarith
  -- the chart-linear forms of the two pieces (the same curves)
  have htlA : tlA lam = fun t => chart.symm ((0 : StrictC2.E4) + t • (lam • StrictC2.ev 0)) := by
    funext t
    show gammaH (lam * t) = chart.symm ((0 : StrictC2.E4) + t • (lam • StrictC2.ev 0))
    rw [gammaH_eq_symm]
    congr 1
    rw [zero_add, smul_smul, mul_comm lam t]
  have htlB : tlB lam =
      fun t => chart.symm ((-lam) • StrictC2.ev 0 + t • ((2 * lam) • StrictC2.ev 0)) := by
    funext t
    show gammaH (lam + 2 * lam * (t - 1)) =
      chart.symm ((-lam) • StrictC2.ev 0 + t • ((2 * lam) • StrictC2.ev 0))
    rw [gammaH_eq_symm]
    congr 1
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  -- the two velocities, as vectors in the chart
  have hetaT : Minkowski.eta (lam • StrictC2.ev 0) (lam • StrictC2.ev 0) = -lam ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaT2 : Minkowski.eta ((2 * lam) • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0)
      = -(2 * lam) ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaT3 : Minkowski.eta ((3 * lam) • StrictC2.ev 0) ((3 * lam) • StrictC2.ev 0)
      = -(3 * lam) ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaE0 : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) (lam • StrictC2.ev 0) = -lam := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hetaE0b : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) ((2 * lam) • StrictC2.ev 0)
      = -(2 * lam) := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hetaE0' : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) ((3 * lam) • StrictC2.ev 0)
      = -(3 * lam) := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hzero1 : ((0 : StrictC2.E4)) 1 = 0 := by simp
  have hlam1 : (lam • StrictC2.ev 0 : StrictC2.E4) 1 = 0 := by simp [StrictC2.ev]
  have h2lam1 : ((2 * lam) • StrictC2.ev 0 : StrictC2.E4) 1 = 0 := by simp [StrictC2.ev]
  -- memberships in the frozen inner/outer balls
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hny : ‖((3 * lam) • StrictC2.ev 0 : StrictC2.E4)‖ ≤ 3 * lam :=
    norm_smul_ev0_le (by linarith)
  have hyU : qTH (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by show ((3 * lam) • StrictC2.ev 0 : StrictC2.E4) 1 < 1; simp [StrictC2.ev])
      (by show ‖(3 * lam) • StrictC2.ev 0‖ < ri; linarith)
  -- the actual radial data from the join to `y` (for the frozen upper bound)
  have hqT : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH (3 * lam)) = -(3 * lam) ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH (3 * lam)))
      (logVec chart Φ (chart.symm 0) (qTH (3 * lam))) = -(3 * lam) ^ 2
    rw [chart_zero_h]
    have hxy : logVec chart Φ (chart.symm 0) (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 := by
      show Φ (chart (chart.symm 0)) (chart (qTH (3 * lam))) = _
      rw [chart_zero_h, show chart (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 from
        chart_symm_chart_h (by simp [StrictC2.ev])]
      exact log_half hA (hny.trans_lt (lt_min (by linarith) (by linarith)))
    rw [hxy, metric_half, hetaT3]
  have hρxy : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH (3 * lam)) = 3 * lam := by
    rw [logRho, hqT, show -(-(3 * lam) ^ 2) = (3 * lam) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hrel0xy : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qTH (3 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH (3 * lam)))
    rw [chart_zero_h]
    have hxy : logVec chart Φ (chart.symm 0) (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 := by
      show Φ (chart (chart.symm 0)) (chart (qTH (3 * lam))) = _
      rw [chart_zero_h, show chart (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 from
        chart_symm_chart_h (by simp [StrictC2.ev])]
      exact log_half hA (hny.trans_lt (lt_min (by linarith) (by linarith)))
    rw [hxy, coneC0]
    exact ⟨by rw [metric_half, hetaT3]; nlinarith,
      by rw [metric_half, timeField_half, hetaE0']; linarith⟩
  -- the pieces are actual future causal `C¹` pieces
  have hccA : SH.CCPiece (tlA lam) 0 1 := by
    rw [htlA]
    exact (line_tlPiece (0 : StrictC2.E4) (lam • StrictC2.ev 0) hzero1 hlam1
      (by rw [hetaT]; nlinarith) (by rw [hetaE0]; linarith) (by norm_num)).cc
  have hccB : SH.CCPiece (tlB lam) 1 2 := by
    rw [htlB]
    exact (line_tlPiece ((-lam) • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0)
      (by simp [StrictC2.ev]) h2lam1
      (by rw [hetaT2]; nlinarith) (by rw [hetaE0b]; linarith) (by norm_num)).cc
  have hAimR : ∀ t ∈ Icc (0 : ℝ) 1, tlA lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    rw [htlA]
    refine mem_ballSet (by simp [StrictC2.ev]) ?_
    have h1 : ((0 : StrictC2.E4) + t • (lam • StrictC2.ev 0))
        = (lam * t) • StrictC2.ev 0 := by
      rw [zero_add, smul_smul, mul_comm lam t]
    rw [h1]
    exact (norm_smul_ev0_le (by nlinarith [ht.1, hlam.le])).trans_lt (by nlinarith [ht.2, hlro])
  have hBimR : ∀ t ∈ Icc (1 : ℝ) 2,
      tlB lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    rw [htlB]
    refine mem_ballSet (by simp [StrictC2.ev]) ?_
    have h1 : ((-lam) • StrictC2.ev 0 + t • ((2 * lam) • StrictC2.ev 0))
        = (2 * lam * t - lam) • StrictC2.ev 0 := by
      rw [smul_smul, ← add_smul]
      congr 1
      ring
    rw [h1]
    exact (norm_smul_ev0_le (by nlinarith [ht.1, hlam.le])).trans_lt (by nlinarith [ht.2, hl3])
  have hjoin : tlA lam 1 = tlB lam 1 := by
    rw [htlA, htlB]
    simp only [one_smul]
    rw [← add_smul]
    congr 1
    ring
  -- velocities at the join
  have hvelA : vel (E := StrictC2.E4) (tlA lam) 1 = lam • StrictC2.ev 0 := by
    have h := (line_data (0 : StrictC2.E4) (lam • StrictC2.ev 0) hzero1 hlam1 1).2.2.2
    simpa [vel, chartAt_eq, htlA] using h
  have hvelB : vel (E := StrictC2.E4) (tlB lam) 1 = (2 * lam) • StrictC2.ev 0 := by
    have h := (line_data ((-lam) • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0)
      (by simp [StrictC2.ev]) h2lam1 1).2.2.2
    simpa [vel, chartAt_eq, htlB, one_smul] using h
  -- the spliced length
  obtain ⟨-, -, hPW, -, -, hsum⟩ :=
    spliceProps SH (tlA lam) (tlB lam) 0 1 2 (by norm_num) (by norm_num) hccA hccB hjoin
  have hPT0 : SH.properTimeC2 (tlA lam) 0 1 = lam := by
    rw [htlA, line_properTime (0 : StrictC2.E4) (lam • StrictC2.ev 0) hzero1 hlam1 0 1, hetaT]
    rw [show -(-lam ^ 2) = lam ^ 2 by ring, Real.sqrt_sq hlam.le]
    ring
  have hPT1 : SH.properTimeC2 (tlB lam) 1 2 = 2 * lam := by
    rw [htlB, line_properTime ((-lam) • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0)
      (by simp [StrictC2.ev]) h2lam1 1 2, hetaT2]
    rw [show -(-(2 * lam) ^ 2) = (2 * lam) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  have hPT : SH.properTimeC2 (tlChain lam) 0 2 = 3 * lam := by
    show SH.properTimeC2 (splice (tlA lam) (tlB lam) 1) 0 2 = 3 * lam
    rw [hsum, hPT0, hPT1]
    ring
  -- endpoints of the chain, as the frozen radial endpoints
  have hchainStart : tlChain lam 0 = chart.symm 0 := by
    show splice (tlA lam) (tlB lam) 1 0 = chart.symm 0
    rw [splice_of_le (by norm_num)]
    show gammaH (lam * 0) = chart.symm 0
    rw [show lam * 0 = 0 by ring, gammaH_eq_symm]
    simp
  have hchainEnd : tlChain lam 2 = qTH (3 * lam) := by
    show splice (tlA lam) (tlB lam) 1 2 = qTH (3 * lam)
    rw [splice_of_gt (by norm_num)]
    show gammaH (lam + 2 * lam * (2 - 1)) = qTH (3 * lam)
    rw [show lam + 2 * lam * (2 - 1) = 3 * lam by ring, gammaH_eq_symm]
    rfl
  -- length maximality in `C = R`, from the frozen radial upper bound
  have hLM : LengthMaxIn SH (chartBallSet chart (chart (chart.symm 0)) ro) (tlChain lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show SH.IsPWFutureCausalC2 (splice (tlA lam) (tlB lam) 1) 0 2
      exact hPW
    · intro t ht
      show splice (tlA lam) (tlB lam) 1 t ∈ chartBallSet chart (chart (chart.symm 0)) ro
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimR t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimR t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hA.2.2.2.2.2.2.2.2 (chart.symm 0) hxU (qTH (3 * lam)) hyU hrel0xy)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hρxy] at hbound
      rw [hPT]
      exact hbound
  -- §5: the join proportionality with `k = 2`
  have hprop : ∃ k : ℝ, 0 < k ∧
      vel (E := StrictC2.E4) (tlB lam) 1 = k • vel (E := StrictC2.E4) (tlA lam) 1 :=
    maxForcesProportionalProps SH _ hRopen (tlA lam) (tlB lam) 0 1 2
      (by norm_num) (by norm_num) hccA hccB hjoin hAimR hBimR hLM
  -- §6: the common actual maximal geodesic
  have hgeoA : SH.IsSpacetimeGeodesic (fun t => gammaH (lam * t)) univ := by
    have h := gammaH_isSpacetimeGeodesic.comp_affine' (l := lam) hlam.ne' 0
    simpa using h
  have hgeoB : SH.IsSpacetimeGeodesic (fun t => gammaH (lam + 2 * lam * (t - 1))) univ := by
    have hfun : (fun t : ℝ => gammaH (lam + 2 * lam * (t - 1)))
        = fun t => gammaH (2 * lam * t + (-lam)) := by
      funext t; congr 1; ring
    rw [hfun]
    have h := gammaH_isSpacetimeGeodesic.comp_affine' (l := 2 * lam) (by linarith) (-lam)
    simpa using h
  have hrig := geodesicSpliceRigidityProps SH _ hRopen (tlA lam) univ
    (tlB lam) univ hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num) (subset_univ _)
    (subset_univ _) hccA hccB hjoin hAimR hBimR hLM
  obtain ⟨k, Γ, J, hkpos, hΓmax, h1J, -, -, -, hI₁J, hEq0, hEq1, hATJ, hΓa, hΓT, hPWΓ, hCinΓ,
    -, -⟩ := hrig
  have hΓ0 : Γ 0 = tlA lam 0 := (hEq0 (mem_univ 0)).symm
  -- the non-differentiability of the original splice at the join
  have hleft : HasDerivWithinAt (fun t => chart (tlChain lam t)) (lam • StrictC2.ev 0) (Iic 1) 1 := by
    have hev : (fun t => chart (tlChain lam t)) =ᶠ[𝓝[≤] (1 : ℝ)]
        (fun t => chart (tlA lam t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      show chart (splice (tlA lam) (tlB lam) 1 t) = chart (tlA lam t)
      rw [splice_of_le ht]
    have hvel' : deriv (fun t => chart (tlA lam t)) 1 = lam • StrictC2.ev 0 := by
      simpa [vel, chartAt_eq] using hvelA
    have hd : HasDerivWithinAt (fun t => chart (tlA lam t)) (lam • StrictC2.ev 0) (Iic 1) 1 := by
      have hc : HasDerivWithinAt (fun t => chart (tlA lam t))
          (deriv (fun t => chart (tlA lam t)) 1) (Iic 1) 1 :=
        ((hccA.2 1 ⟨by norm_num, by norm_num⟩).2.1.differentiableAt
          (by norm_num)).hasDerivAt.hasDerivWithinAt (s := Iic 1)
      rwa [hvel'] at hc
    exact hd.congr_of_eventuallyEq hev (by
      show chart (splice (tlA lam) (tlB lam) 1 1) = chart (tlA lam 1)
      rw [splice_of_le le_rfl])
  have hright : HasDerivWithinAt (fun t => chart (tlChain lam t)) ((2 * lam) • StrictC2.ev 0) (Ici 1) 1 := by
    have hev : (fun t => chart (tlChain lam t)) =ᶠ[𝓝[≥] (1 : ℝ)]
        (fun t => chart (tlB lam t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      show chart (splice (tlA lam) (tlB lam) 1 t) = chart (tlB lam t)
      by_cases h1 : t = 1
      · subst h1; rw [splice_of_le le_rfl, hjoin]
      · rw [splice_of_gt (lt_of_le_of_ne ht (Ne.symm h1))]
    have hvel' : deriv (fun t => chart (tlB lam t)) 1 = (2 * lam) • StrictC2.ev 0 := by
      simpa [vel, chartAt_eq] using hvelB
    have hd : HasDerivWithinAt (fun t => chart (tlB lam t)) ((2 * lam) • StrictC2.ev 0) (Ici 1) 1 := by
      have hc : HasDerivWithinAt (fun t => chart (tlB lam t))
          (deriv (fun t => chart (tlB lam t)) 1) (Ici 1) 1 :=
        ((hccB.2 1 ⟨by norm_num, by norm_num⟩).2.1.differentiableAt
          (by norm_num)).hasDerivAt.hasDerivWithinAt (s := Ici 1)
      rwa [hvel'] at hc
    exact hd.congr_of_eventuallyEq hev (by
      show chart (splice (tlA lam) (tlB lam) 1 1) = chart (tlB lam 1)
      rw [splice_of_le le_rfl, hjoin])
  have hnotdiff : ¬ DifferentiableAt ℝ (fun t => chart (tlChain lam t)) 1 := by
    intro hd
    have h2 := (uniqueDiffWithinAt_Ici 1).eq_deriv (Ici 1) hright
      ((hd.hasDerivAt).hasDerivWithinAt (s := Ici 1))
    have h3 := (uniqueDiffWithinAt_Iic 1).eq_deriv (Iic 1) hleft
      ((hd.hasDerivAt).hasDerivWithinAt (s := Iic 1))
    rw [← h2] at h3
    have h4 := congrFun h3 0
    simp [StrictC2.ev] at h4
    linarith
  exact ⟨hccA, hccB, hjoin, hAimR, hBimR, hvelA, hvelB, hPT, hLM, hprop,
    Γ, J, hΓmax, h1J, hΓ0, hleft, hright, hnotdiff⟩

end HalfTL

end SG29Spec

end SingularityLab.Geometry
