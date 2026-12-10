import SingularityLab.Geometry.SG29P0Spec

/-!
# SG-29 §0 (P0): the actual consumption of §6 `RadialChainProps` by the SH null instance

`shNullRadialChainConsumption` proves the C1 target of `SG29P0Spec` on the frozen SG-28 instance:
the same `SH`, the same internal `ρ, κ, ro, ri, Φ` and the same `λ` family as
`HalfSpace.controlSHNullCorner`, with `x = 0`, `z = λ(e₀+e₂)`, `y = 2λe₀`.  The actual radial
pieces and their shift are fed to the frozen §6 block `RadialChainProps` (obtained from the frozen
SG-27 block `LocalComparisonAt` through the frozen SG-28 root `radialChainProps`), and the strict
comparison, `RelT(x,y)` and the longer actual radial are that block's own returns.  The numbers
`0, 0, 2λ` and the null chain length `0` are proved separately as reading checks in
`shNullChainReadings`; they are not used as the source of the strict comparison.

No SG-28 source or specification is modified; no general corner analysis is redone.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  LorentzSpacetimeC2 SG26Spec SG27Spec SG28Spec

section HalfP0

open HalfSpace

/-- §0 **P0 consumption**: on the SG-28 SH null instance the frozen §6 `RadialChainProps` block is
actually instantiated at `x = 0`, `z = λ(e₀+e₂)`, `y = 2λe₀` on the same comparison data, and its
returns are the conclusion. -/
theorem shNullRadialChainConsumption : SHNullRadialChainConsumption := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  have hPWC : PWCausalCompareProps SH chart chart_mem (chart (chart.symm 0)) ro Φ :=
    hA.2.2.2.2.2.1
  have hRM : RadialMaxProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ :=
    hA.2.2.2.2.2.2.2.2
  have hRC : RadialChainProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ :=
    radialChainProps (S := SH) (e := chart) (he := chart_mem) (p := chart.symm 0) (ρ := ρ)
      (κ := κ) (ro := ro) (ri := ri) (Φ := Φ) hA.1 hPWC hRM
  refine ⟨ρ, κ, ro, ri, Φ, min (ri / 8) (min (ro / 8) (min (1 / 16) (ρ / 8))), hA, hRC,
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by norm_num) (by linarith))), ?_⟩
  intro lam hlam hlamε
  dsimp only
  have hl1 : lam < ri / 8 := lt_of_lt_of_le hlamε (min_le_left _ _)
  have hl2 : lam < min (ro / 8) (min (1 / 16) (ρ / 8)) :=
    lt_of_lt_of_le hlamε (min_le_right _ _)
  have hl3 : lam < ro / 8 := lt_of_lt_of_le hl2 (min_le_left _ _)
  have hl4 : lam < min (1 / 16) (ρ / 8) := lt_of_lt_of_le hl2 (min_le_right _ _)
  have hl5 : lam < 1 / 16 := lt_of_lt_of_le hl4 (min_le_left _ _)
  have hl6 : lam < ρ / 8 := lt_of_lt_of_le hl4 (min_le_right _ _)
  have hlri : lam < ri := by linarith
  have hlro : lam < ro := by linarith
  have hlρ : lam < ρ := by linarith
  set wz : StrictC2.E4 := lam • (StrictC2.ev 0 + StrictC2.ev 2) with hwz
  set wy : StrictC2.E4 := (2 * lam) • StrictC2.ev 0 with hwy
  have hwz1 : wz 1 = 0 := by simp [hwz, StrictC2.ev]
  have hwy1 : wy 1 = 0 := by simp [hwy, StrictC2.ev]
  have hwz0' : wz 0 = lam := by simp [hwz, StrictC2.ev]
  have hwz2' : wz 2 = lam := by simp [hwz, StrictC2.ev]
  have hc1 : chart (qNH lam) = wz := by
    rw [hwz]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hc2 : chart (qTH (2 * lam)) = wy := by
    rw [hwy]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hqN : (qNH lam : HX) = chart.symm wz := by rw [hwz]; rfl
  have hqT : (qTH (2 * lam) : HX) = chart.symm wy := by rw [hwy]; rfl
  have hwzn : ‖wz‖ ≤ lam := by rw [hwz]; exact norm_smul_wz_le hlam.le
  have hwyn : ‖wy‖ ≤ 2 * lam := by rw [hwy]; exact norm_smul_ev0_le (by linarith)
  have hwmn : ‖wy - wz‖ ≤ lam := by
    have h : wy - wz = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
      rw [hwz, hwy]
      module
    rw [h]
    exact norm_smul_wzm_le hlam.le
  have hwzsmall : ‖wz‖ < min ro (1 / 2) := hwzn.trans_lt (lt_min hlro (by linarith))
  have hwysmall : ‖wy‖ < min ro (1 / 2) := hwyn.trans_lt (lt_min (by linarith) (by linarith))
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hzU : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hqN]
    exact mem_ballSet (by rw [hwz1]; norm_num) (hwzn.trans_lt hlri)
  have hyU : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hqT]
    exact mem_ballSet (by rw [hwy1]; norm_num) (hwyn.trans_lt (by linarith))
  have hxz : (chart.symm 0 : HX) ≠ qNH lam := by
    intro h
    have h1 : (0 : StrictC2.E4) = wz := by
      have h1' : chart (chart.symm 0) = chart (qNH lam) := congrArg chart h
      rw [chart_zero_h, hc1] at h1'
      exact h1'
    have h2 := congrFun h1 0
    simp only [Pi.zero_apply] at h2
    rw [hwz0'] at h2
    linarith
  have hzy : qNH lam ≠ qTH (2 * lam) := by
    intro h
    have h1 : wz = wy := by
      have h1' : chart (qNH lam) = chart (qTH (2 * lam)) := congrArg chart h
      rw [hc1, hc2] at h1'
      exact h1'
    have h2 := congrFun h1 0
    rw [hwz0'] at h2
    have h2' : wy 0 = 2 * lam := by simp [hwy, StrictC2.ev]
    rw [h2'] at h2
    linarith
  have hlz : logVec chart Φ (chart.symm 0) (qNH lam) = wz := by
    rw [hqN, logVec_half (Φ := Φ) (y := wz) (by rw [hwz1]; norm_num)]
    exact log_half hA hwzsmall
  have hly : logVec chart Φ (qNH lam) (qTH (2 * lam)) = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    show Φ (chart (qNH lam)) (chart (qTH (2 * lam))) = _
    rw [hc1, hc2, log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have heta_z : Minkowski.eta wz wz = 0 := by
    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_zy : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wz = -lam := by
    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_m : Minkowski.eta (lam • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_e0m : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = -lam := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  have hrel0xz : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH lam) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH lam))
    rw [chart_zero_h, hlz, coneC0]
    exact ⟨by rw [metric_half, heta_z],
      by rw [metric_half, timeField_half, heta_zy]; linarith⟩
  have hrel0zy : SH.logRel0 chart chart_mem Φ (qNH lam) (qTH (2 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (qNH lam))
      (logVec chart Φ (qNH lam) (qTH (2 * lam)))
    rw [hc1, hly, coneC0]
    exact ⟨by rw [metric_half, heta_m],
      by rw [metric_half, timeField_half, heta_e0m]; linarith⟩
  have hw1 : (Φ wz wy) 1 = 0 := by
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    simp [hwy1, hwz1]
  have hvelA : vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 1
      = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    rw [vel_radial_chart (x := chart.symm 0) (y := qNH lam) (p := 0) (q := wz) chart_zero_h hc1
      (by norm_num) hwz1 (by rw [log_half hA hwzsmall]; exact hwz1) ⟨by norm_num, by norm_num⟩]
    exact log_half hA hwzsmall
  have hvelB : vel (E := StrictC2.E4)
      (shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))) 1
      = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    rw [vel_radial_chart (x := qNH lam) (y := qTH (2 * lam)) (p := wz) (q := wy) hc1 hc2
      (by rw [hwz1]; norm_num) hwy1 hw1 ⟨by norm_num, by norm_num⟩]
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have hnotprop : ∀ c : ℝ, 0 < c →
      vel (E := StrictC2.E4) (shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))) 1 ≠
        c • vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 1 := by
    intro c hc h
    rw [hvelB, hvelA] at h
    have h2 := congrFun h 2
    simp [StrictC2.ev] at h2
    nlinarith [mul_pos hc hlam]
  exact ⟨hxU, hzU, hyU, hxz, hzy, hrel0xz, hrel0zy, hnotprop,
    hRC (chart.symm 0) hxU (qNH lam) hzU (qTH (2 * lam)) hyU hrel0xz hrel0zy hxz hzy hnotprop⟩

/-- §0 **P0 reading check**: the numbers of the same instance.  These are computed from the frozen
flat facts, independently of the §6 consumption above. -/
theorem shNullChainReadings : SHNullChainReadings := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  refine ⟨ρ, κ, ro, ri, Φ, min (ri / 8) (min (ro / 8) (min (1 / 16) (ρ / 8))), hA,
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by norm_num) (by linarith))), ?_⟩
  intro lam hlam hlamε
  have hl1 : lam < ri / 8 := lt_of_lt_of_le hlamε (min_le_left _ _)
  have hl2 : lam < min (ro / 8) (min (1 / 16) (ρ / 8)) :=
    lt_of_lt_of_le hlamε (min_le_right _ _)
  have hl3 : lam < ro / 8 := lt_of_lt_of_le hl2 (min_le_left _ _)
  have hl4 : lam < min (1 / 16) (ρ / 8) := lt_of_lt_of_le hl2 (min_le_right _ _)
  have hl5 : lam < 1 / 16 := lt_of_lt_of_le hl4 (min_le_left _ _)
  have hl6 : lam < ρ / 8 := lt_of_lt_of_le hl4 (min_le_right _ _)
  have hlri : lam < ri := by linarith
  have hlro : lam < ro := by linarith
  have hlρ : lam < ρ := by linarith
  set wz : StrictC2.E4 := lam • (StrictC2.ev 0 + StrictC2.ev 2) with hwz
  set wy : StrictC2.E4 := (2 * lam) • StrictC2.ev 0 with hwy
  have hwz1 : wz 1 = 0 := by simp [hwz, StrictC2.ev]
  have hwy1 : wy 1 = 0 := by simp [hwy, StrictC2.ev]
  have hwz0' : wz 0 = lam := by simp [hwz, StrictC2.ev]
  have hc1 : chart (qNH lam) = wz := by
    rw [hwz]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hc2 : chart (qTH (2 * lam)) = wy := by
    rw [hwy]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hqN : (qNH lam : HX) = chart.symm wz := by rw [hwz]; rfl
  have hqT : (qTH (2 * lam) : HX) = chart.symm wy := by rw [hwy]; rfl
  have hwzn : ‖wz‖ ≤ lam := by rw [hwz]; exact norm_smul_wz_le hlam.le
  have hwyn : ‖wy‖ ≤ 2 * lam := by rw [hwy]; exact norm_smul_ev0_le (by linarith)
  have hwmn : ‖wy - wz‖ ≤ lam := by
    have h : wy - wz = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
      rw [hwz, hwy]
      module
    rw [h]
    exact norm_smul_wzm_le hlam.le
  have hwzsmall : ‖wz‖ < min ro (1 / 2) := hwzn.trans_lt (lt_min hlro (by linarith))
  have hwysmall : ‖wy‖ < min ro (1 / 2) := hwyn.trans_lt (lt_min (by linarith) (by linarith))
  have hlz : logVec chart Φ (chart.symm 0) (qNH lam) = wz := by
    rw [hqN, logVec_half (Φ := Φ) (y := wz) (by rw [hwz1]; norm_num)]
    exact log_half hA hwzsmall
  have hly : logVec chart Φ (qNH lam) (qTH (2 * lam)) = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    show Φ (chart (qNH lam)) (chart (qTH (2 * lam))) = _
    rw [hc1, hc2, log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have hlxy : logVec chart Φ (chart.symm 0) (qTH (2 * lam)) = wy := by
    rw [hqT, logVec_half (Φ := Φ) (y := wy) (by rw [hwy1]; norm_num)]
    exact log_half hA hwysmall
  have heta_z : Minkowski.eta wz wz = 0 := by
    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_m : Minkowski.eta (lam • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_y : Minkowski.eta wy wy = -(2 * lam) ^ 2 := by
    rw [hwy, Minkowski.eta_apply]
    simp [StrictC2.ev]
    ring
  have hQxz : SH.logQ chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH lam)) (logVec chart Φ (chart.symm 0) (qNH lam)) = 0
    rw [chart_zero_h, hlz, metric_half, heta_z]
  have hQzy : SH.logQ chart chart_mem Φ (qNH lam) (qTH (2 * lam)) = 0 := by
    show (SH.metric chart chart_mem).g (chart (qNH lam))
      (logVec chart Φ (qNH lam) (qTH (2 * lam))) (logVec chart Φ (qNH lam) (qTH (2 * lam))) = 0
    rw [hc1, hly, metric_half, heta_m]
  have hQxy : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH (2 * lam)) = -(2 * lam) ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH (2 * lam)))
      (logVec chart Φ (chart.symm 0) (qTH (2 * lam))) = -(2 * lam) ^ 2
    rw [chart_zero_h, hlxy, metric_half, heta_y]
  have hρxz : SH.logRho chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 := by
    rw [logRho, hQxz]
    simp
  have hρzy : SH.logRho chart chart_mem Φ (qNH lam) (qTH (2 * lam)) = 0 := by
    rw [logRho, hQzy]
    simp
  have hρxy : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH (2 * lam)) = 2 * lam := by
    rw [logRho, hQxy, show -(-(2 * lam) ^ 2) = (2 * lam) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hxR : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ro :=
    hUR hxU
  have hzR : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro :=
    hUR (by
      rw [hqN]
      exact mem_ballSet (by rw [hwz1]; norm_num) (hwzn.trans_lt hlri))
  have hyR : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro :=
    hUR (by
      rw [hqT]
      exact mem_ballSet (by rw [hwy1]; norm_num) (hwyn.trans_lt (by linarith)))
  have hwz0 : logVec chart Φ (chart.symm 0) (qNH lam) ≠ 0 := by
    rw [hlz]
    intro h
    have h2 := congrFun h 0
    rw [hwz0'] at h2
    exact hlam.ne' h2
  have hwm0 : logVec chart Φ (qNH lam) (qTH (2 * lam)) ≠ 0 := by
    rw [hly]
    intro h
    have h2 := congrFun h 0
    simp [StrictC2.ev] at h2
    linarith
  have heta_zy : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wz = -lam := by
    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_e0m : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = -lam := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  have hrel0xz : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH lam) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH lam))
    rw [chart_zero_h, hlz, coneC0]
    exact ⟨by rw [metric_half, heta_z],
      by rw [metric_half, timeField_half, heta_zy]; linarith⟩
  have hrel0zy : SH.logRel0 chart chart_mem Φ (qNH lam) (qTH (2 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (qNH lam))
      (logVec chart Φ (qNH lam) (qTH (2 * lam)))
    rw [hc1, hly, coneC0]
    exact ⟨by rw [metric_half, heta_m],
      by rw [metric_half, timeField_half, heta_e0m]; linarith⟩
  have hcc1 : SH.CCPiece (nullA Φ lam) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzR ⟨hwz0, hrel0xz⟩
  have hcc2' : SH.CCPiece (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzR hyR ⟨hwm0, hrel0zy⟩
  have hcc2 : SH.CCPiece (nullB Φ lam) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))
      (a := 0) (b := 1) hcc2'
    simpa [nullB, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hjoin : nullA Φ lam 1 = nullB Φ lam 1 := by
    show SH.radialC chart Φ (chart.symm 0) (qNH lam) 1 = _
    simp only [nullB, shift_apply, show (1 : ℝ) - 1 = 0 by norm_num]
    rw [(radial_ends hD hL hxR hzR).2, (radial_ends hD hL hzR hyR).1]
  obtain ⟨-, -, -, -, -, hsum⟩ :=
    spliceProps SH (nullA Φ lam) (nullB Φ lam) 0 1 2 (by norm_num) (by norm_num) hcc1 hcc2 hjoin
  have hPT0 : SH.properTimeC2 (nullChain Φ lam) 0 2 = 0 := by
    show SH.properTimeC2 (splice (nullA Φ lam) (nullB Φ lam) 1) 0 2 = 0
    have ha : SH.properTimeC2 (nullA Φ lam) 0 1
        = SH.properTimeC2 (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 0 1 := rfl
    have hb : SH.properTimeC2 (nullB Φ lam) 1 2
        = SH.properTimeC2 (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 0 1 := by
      have := properTime_shift (S := SH)
        (r := SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) (a := 0) (b := 1)
      simpa [nullB, show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
        using this
    have h1 := radial_properTime (S := SH) (e := chart) (he := chart_mem) hD hκ hL hR hG hxR hzR
    have h2 := radial_properTime (S := SH) (e := chart) (he := chart_mem) hD hκ hL hR hG hzR hyR
    rw [hsum, ha, hb, h1, h2, hρxz, hρzy]
    norm_num
  exact ⟨hρxz, hρzy, hρxy, hPT0⟩

end HalfP0

end SG29Spec

end SingularityLab.Geometry
