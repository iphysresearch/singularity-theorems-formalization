import SingularityLab.Geometry.SG29CtlSpec
import SingularityLab.Geometry.SG29Surgery
import SingularityLab.Geometry.SG28CtlHalf

/-!
# SG-29 §7.1 (c): the true null corner `x → λ(e₀+e₂) → 2λe₀`, fed to the §4 surgery

The frozen SG-28 null corner `nullA Φ λ = radialC(0, λ(e₀+e₂))`, `nullB Φ λ = shift(radialC(λ(e₀+e₂),
2λe₀))` is an actual pair of future causal pieces with a common join in `C = R` whose actual join
velocities `λ(e₀+e₂)` and `λ(e₀−e₂)` are **not** positive multiples.  `cornerSurgeryProps` (the §4
root of this round) then returns, on the **same** `[0,2]`, a three-piece competitor with the same two
outer endpoints, entirely in the same `C = R`, whose actual length is strictly larger than the
spliced length.  Hence `LengthMaxIn` for the null chain is false: the null corner is **not** a
length-maximiser, and its non-proportionality is exactly what §5 detects.

No maximality and no strictness is assumed.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec

section HalfSurgery

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- §7.1 **the true null corner refuted through the §4 surgery**. -/
theorem controlSHNullCornerSurgery : ControlSHNullCornerSurgery := by
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  have hRM : RadialMaxProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ :=
    hA.2.2.2.2.2.2.2.2
  refine ⟨ρ, κ, ro, ri, Φ, min (ri / 8) (min (ro / 8) (min (1 / 16) (ρ / 8))), hA,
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
  -- the frozen null corner data
  set wz : StrictC2.E4 := lam • (StrictC2.ev 0 + StrictC2.ev 2) with hwz
  set wy : StrictC2.E4 := (2 * lam) • StrictC2.ev 0 with hwy
  have hwz1 : wz 1 = 0 := by rw [hwz]; simp [StrictC2.ev]
  have hwy1 : wy 1 = 0 := by rw [hwy]; simp [StrictC2.ev]
  have hc1 : chart (qNH lam) = wz := by
    rw [hwz]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hc2 : chart (qTH (2 * lam)) = wy := by
    rw [hwy]
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hwzn : ‖wz‖ ≤ lam := by rw [hwz]; exact norm_smul_wz_le hlam.le
  have hwyn : ‖wy‖ ≤ 2 * lam := by rw [hwy]; exact norm_smul_ev0_le (by linarith)
  have hwmn : ‖wy - wz‖ ≤ lam := by
    have h : wy - wz = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by rw [hwz, hwy]; module
    rw [h]
    exact norm_smul_wzm_le hlam.le
  -- memberships
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hzU : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by show wz 1 < 1; rw [hwz1]; norm_num) (hwzn.trans_lt hlri)
  have hyU : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by show wy 1 < 1; rw [hwy1]; norm_num) (hwyn.trans_lt (by linarith))
  have hxR : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hxU
  have hzR : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hzU
  have hyR : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hyU
  -- the actual log vectors and cone conditions
  have hwzsmall : ‖wz‖ < min ro (1 / 2) := hwzn.trans_lt (lt_min hlro (by linarith))
  have hwysmall : ‖wy‖ < min ro (1 / 2) := hwyn.trans_lt (lt_min (by linarith) (by linarith))
  have hqN : (qNH lam : HX) = chart.symm wz := by rw [hwz]; rfl
  have hlz : logVec chart Φ (chart.symm 0) (qNH lam) = wz := by
    rw [hqN, logVec_half (Φ := Φ) (y := wz) (by rw [hwz1]; norm_num)]
    exact log_half hA hwzsmall
  have hly : logVec chart Φ (qNH lam) (qTH (2 * lam)) = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    show Φ (chart (qNH lam)) (chart (qTH (2 * lam))) = _
    rw [hc1, hc2, log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have heta_z : Minkowski.eta wz wz = 0 := by
    rw [hwz, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_zy : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wz = -lam := by
    rw [hwz, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_m : Minkowski.eta (lam • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_e0m : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = -lam := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hwz0 : logVec chart Φ (chart.symm 0) (qNH lam) ≠ 0 := by
    rw [hlz]
    intro h
    have h2 := congrFun h 0
    rw [hwz] at h2
    simp [StrictC2.ev] at h2
    linarith
  have hwm0 : logVec chart Φ (qNH lam) (qTH (2 * lam)) ≠ 0 := by
    rw [hly]
    intro h
    have h2 := congrFun h 0
    simp [StrictC2.ev] at h2
    linarith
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
  -- the two pieces and their join
  have hcc1 : SH.CCPiece (SG28Spec.nullA Φ lam) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzR ⟨hwz0, hrel0xz⟩
  have hcc2' : SH.CCPiece (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzR hyR ⟨hwm0, hrel0zy⟩
  have hcc2 : SH.CCPiece (SG28Spec.nullB Φ lam) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))
      (a := 0) (b := 1) hcc2'
    simpa [SG28Spec.nullB, show (0 : ℝ) + 1 = 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hjoin : SG28Spec.nullA Φ lam 1 = SG28Spec.nullB Φ lam 1 := by
    show SH.radialC chart Φ (chart.symm 0) (qNH lam) 1
      = shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 1
    rw [shift_apply, show (1 : ℝ) - 1 = 0 by norm_num,
      (radial_ends (S := SH) hD hL hxR hzR).2,
      (radial_ends (S := SH) hD hL hzR hyR).1]
  -- containment in `R`
  have hAimR : ∀ t ∈ Icc (0 : ℝ) 1,
      SG28Spec.nullA Φ lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    exact (hRM (chart.symm 0) hxU (qNH lam) hzU hrel0xz).2.2.1 t ht
  have hBimR : ∀ t ∈ Icc (1 : ℝ) 2,
      SG28Spec.nullB Φ lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    show shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) t ∈ _
    rw [shift_apply]
    exact (hRM (qNH lam) hzU (qTH (2 * lam)) hyU hrel0zy).2.2.1 (t - 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the join velocities are not positive multiples
  have hvelA : vel (E := StrictC2.E4) (SG28Spec.nullA Φ lam) 1
      = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 1 = _
    have hPhiA : Φ 0 wz = wz := by
      have h : Φ (chart (chart.symm 0)) (chart (qNH lam)) = wz := hlz
      rwa [chart_zero_h, hc1] at h
    rw [vel_radial_chart (x := chart.symm 0) (y := qNH lam) (p := 0) (q := wz) chart_zero_h hc1
      (by norm_num) hwz1 (by rw [hPhiA]; exact hwz1) ⟨by norm_num, by norm_num⟩, hPhiA, hwz]
  have hvelB : vel (E := StrictC2.E4) (SG28Spec.nullB Φ lam) 1
      = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    show vel (E := StrictC2.E4)
      (shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))) 1 = _
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    have hw1 : (Φ wz wy) 1 = 0 := by
      rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
        (hwmn.trans_lt hlρ)]
      simp [hwy1, hwz1]
    rw [vel_radial_chart (x := qNH lam) (y := qTH (2 * lam)) (p := wz) (q := wy) hc1 hc2
      (by rw [hwz1]; norm_num) hwy1 hw1 ⟨by norm_num, by norm_num⟩]
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have hnotprop : ∀ c : ℝ, 0 < c →
      vel (E := StrictC2.E4) (SG28Spec.nullB Φ lam) 1 ≠
        c • vel (E := StrictC2.E4) (SG28Spec.nullA Φ lam) 1 := by
    intro c hc h
    rw [hvelB, hvelA] at h
    have h2 := congrFun h 2
    simp [StrictC2.ev] at h2
    nlinarith [mul_pos hc hlam]
  refine ⟨hcc1, hcc2, hjoin, hAimR, hBimR, ?_⟩
  intro hLM
  -- §4: the actual surgery on the same window, giving a strictly longer competitor in `R`
  obtain ⟨a', b', r, -, ha'm, hmb', -, hTLr, hr0, hr1, hrinC, hsum, hPW3, hC3, hs0, hs2,
    -, -, hPT3, hstrict⟩ :=
    cornerSurgeryProps (S := SH) _ hRopen (SG28Spec.nullA Φ lam) (SG28Spec.nullB Φ lam)
      0 1 2 (by norm_num) (by norm_num) hcc1 hcc2 hjoin hAimR hBimR hnotprop
      (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hchainStart : threeSplice (SG28Spec.nullA Φ lam) r (SG28Spec.nullB Φ lam) a' b' 0
      = SG28Spec.nullChain Φ lam 0 := by
    simp only [SG28Spec.nullChain]
    rw [hs0, splice_of_le (by norm_num)]
  have hchainEnd : threeSplice (SG28Spec.nullA Φ lam) r (SG28Spec.nullB Φ lam) a' b' 2
      = SG28Spec.nullChain Φ lam 2 := by
    simp only [SG28Spec.nullChain]
    rw [hs2, splice_of_gt (by norm_num)]
  have hbound := hLM.2.2 _ 0 2 hPW3 hC3 hchainStart hchainEnd
  have hdef : SH.properTimeC2 (SG28Spec.nullChain Φ lam) 0 2
      = SH.properTimeC2 (splice (SG28Spec.nullA Φ lam) (SG28Spec.nullB Φ lam) 1) 0 2 := rfl
  rw [hdef] at hbound
  linarith

end HalfSurgery

end SG29Spec

end SingularityLab.Geometry
