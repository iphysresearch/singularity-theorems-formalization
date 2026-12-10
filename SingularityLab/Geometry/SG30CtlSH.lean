import SingularityLab.Geometry.SG30Main
import SingularityLab.Geometry.SG30CtlSpec
import SingularityLab.Geometry.SG29RCtl

/-!
# SG-30 §8.3: the SH controls through the SG-30 roots

**Timelike.**  The SG-29R strong timelike control supplies the actual pieces, their join, the actual
`R`-containment, the actual preferred velocities and the internally proved `LengthMaxIn` of the
splice; the two pieces are actual affine geodesics of the time axis; the same-`Γ` root
`spliceNoInteriorConjugate` (which internally calls the SG-29R strong root and the SG-30 exclusion
root) returns `k`, `Γ`, `J`, `[0,T] ⊆ J`, `Γ`'s `CCPiece`/`LengthMaxIn`/length and no strict interior
conjugacy; the returned `k` is read back as `2` from the actual join velocities, so `T = 3`.

**Null.**  The frozen null construction (actual radial pieces of the same block, internal
`LengthMaxIn`) is replayed; the SG-29R strong root returns the same `Γ`, `J`, `k = 2`, `T = 3`; the
SG-30 exclusion root `maximalCausalNoInteriorConjugate` is applied to that same `Γ` on `[0,3]`; the
common geodesic keeps actual length `0`, is null at the join and is not a `TLPiece`.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec SG29RSpec

section HalfCtl30P

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- §8.3 **SH timelike splice** through the same-`Γ` root. -/
theorem controlSHTLNoConj30 : ControlSHTLNoConj30 := by
  obtain ⟨h0, ρ, κ, ro, ri, Φ, ε, hA, hε, H⟩ := controlSHTLStrong
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRopen, -, -, -, -, -⟩ := hA.1
  refine ⟨h0, ρ, κ, ro, ri, Φ, ε, hA, hε, ?_⟩
  intro lam hlam hlamε
  dsimp only
  obtain ⟨hccA, hccB, hjoin, hAimR, hBimR, hvelA, hvelB, hLM, hPT, -⟩ := H lam hlam hlamε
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
  obtain ⟨k, Γ, J, -, hΓmax, -, hvelk, hATJ, -, -, hccΓ, hLMΓ, hPTΓ, -, hnoc⟩ :=
    spliceNoInteriorConjugate SH _ hRopen (tlA lam) univ (tlB lam) univ hgeoA hgeoB
      0 1 2 (by norm_num) (by norm_num) (subset_univ _) (subset_univ _) hccA hccB hjoin
      hAimR hBimR hLM
  have hk2 : k = 2 := by
    have h : (2 * lam) • StrictC2.ev 0 = k • (lam • StrictC2.ev 0) := by
      rw [← hvelB, ← hvelA]
      exact hvelk
    rw [smul_smul] at h
    have h0v := congrFun h 0
    simp only [Pi.smul_apply, smul_eq_mul, StrictC2.ev, Pi.single_eq_same, mul_one] at h0v
    have h1 : k * lam = 2 * lam := h0v.symm
    exact mul_right_cancel₀ hlam.ne' h1
  have hT3 : (1 : ℝ) + k * (2 - 1) = 3 := by rw [hk2]; norm_num
  rw [hT3] at hATJ hccΓ hLMΓ hPTΓ hnoc
  refine ⟨hLM, k, Γ, J, hk2, hΓmax, hATJ, hccΓ, hLMΓ, ?_, hnoc⟩
  rw [hPTΓ]
  exact hPT

/-- §8.3 **SH null splice** through the SG-29R strong root and the SG-30 exclusion root. -/
theorem controlSHNullNoConj30 : ControlSHNullNoConj30 := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  have hRM : RadialMaxProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ :=
    hA.2.2.2.2.2.2.2.2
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
  -- the chart coordinates of the three test points
  set wz : StrictC2.E4 := lam • (StrictC2.ev 0 + StrictC2.ev 2) with hwz
  set wy : StrictC2.E4 := (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) with hwy
  set wm : StrictC2.E4 := (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) with hwm
  have hwz1 : wz 1 = 0 := by rw [hwz]; simp [StrictC2.ev]
  have hwy1 : wy 1 = 0 := by rw [hwy]; simp [StrictC2.ev]
  have hwm1 : wm 1 = 0 := by rw [hwm]; simp [StrictC2.ev]
  have hnlz : (nlAxis lam : HX) = chart.symm wz := by rw [hwz]; rfl
  have hnly : (nlAxis (3 * lam) : HX) = chart.symm wy := by rw [hwy]; rfl
  have hwzn : ‖wz‖ ≤ lam := by rw [hwz]; exact norm_smul_wz_le hlam.le
  have hwyn : ‖wy‖ ≤ 3 * lam := by rw [hwy]; exact norm_smul_wz_le (by linarith)
  have hwmn : ‖wm‖ ≤ 2 * lam := by rw [hwm]; exact norm_smul_wz_le (by linarith)
  have hwsub : wy - wz = wm := by rw [hwy, hwz, hwm]; module
  -- memberships in the frozen inner ball
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hzU : nlAxis lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hnlz]
    exact mem_ballSet (by rw [hwz1]; norm_num) (hwzn.trans_lt hlri)
  have hyU : nlAxis (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hnly]
    exact mem_ballSet (by rw [hwy1]; norm_num) (hwyn.trans_lt (by linarith))
  -- memberships in the frozen outer ball (the ball of the frozen log block)
  have hxR : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hxU
  have hzR : nlAxis lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hzU
  have hyR : nlAxis (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hyU
  -- the actual log vectors
  have hwzsmall : ‖wz‖ < min ro (1 / 2) := hwzn.trans_lt (lt_min hlro (by linarith))
  have hwysmall : ‖wy‖ < min ro (1 / 2) := hwyn.trans_lt (lt_min (by linarith) (by linarith))
  have hlz : logVec chart Φ (chart.symm 0) (nlAxis lam) = wz := by
    rw [hnlz, logVec_half (Φ := Φ) (y := wz) (by rw [hwz1]; norm_num)]
    exact log_half hA hwzsmall
  have hly : logVec chart Φ (nlAxis lam) (nlAxis (3 * lam)) = wm := by
    show Φ (chart (nlAxis lam)) (chart (nlAxis (3 * lam))) = _
    rw [hnlz, hnly, show chart (chart.symm wz) = wz from
      chart_symm_chart_h (by rw [hwz1]; norm_num),
      show chart (chart.symm wy) = wy from chart_symm_chart_h (by rw [hwy1]; norm_num)]
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (by rw [hwsub]; exact hwmn.trans_lt (by linarith))]
    exact hwsub
  -- the null norms and future signs
  have heta_z : Minkowski.eta wz wz = 0 := by
    rw [hwz, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_m : Minkowski.eta wm wm = 0 := by
    rw [hwm, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_y : Minkowski.eta wy wy = 0 := by
    rw [hwy, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_e0z : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wz = -lam := by
    rw [hwz, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_e0m : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wm = -(2 * lam) := by
    rw [hwm, Minkowski.eta_apply]; simp [StrictC2.ev]
  have heta_e0y : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wy = -(3 * lam) := by
    rw [hwy, Minkowski.eta_apply]; simp [StrictC2.ev]
  have hwz0 : wz ≠ 0 := by
    intro h
    have h2 := congrFun h 0
    rw [hwz] at h2
    simp [StrictC2.ev] at h2
    linarith
  have hwm0 : wm ≠ 0 := by
    intro h
    have h2 := congrFun h 0
    rw [hwm] at h2
    simp [StrictC2.ev] at h2
    linarith
  -- the cone conditions of the two actual radials
  have hrel0xz : SH.logRel0 chart chart_mem Φ (chart.symm 0) (nlAxis lam) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (nlAxis lam))
    rw [chart_zero_h, hlz, coneC0]
    exact ⟨by rw [metric_half, heta_z],
      by rw [metric_half, timeField_half, heta_e0z]; linarith⟩
  have hcz' : chart (nlAxis lam) = wz := by
    rw [hnlz]
    exact chart_symm_chart_h (by rw [hwz1]; norm_num)
  have hrel0zy : SH.logRel0 chart chart_mem Φ (nlAxis lam) (nlAxis (3 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (nlAxis lam))
      (logVec chart Φ (nlAxis lam) (nlAxis (3 * lam)))
    rw [hly, hcz', coneC0]
    exact ⟨by rw [metric_half, heta_m],
      by rw [metric_half, timeField_half, heta_e0m]; linarith⟩
  have hrel0xy : SH.logRel0 chart chart_mem Φ (chart.symm 0) (nlAxis (3 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (nlAxis (3 * lam)))
    rw [chart_zero_h]
    have hxy : logVec chart Φ (chart.symm 0) (nlAxis (3 * lam)) = wy := by
      rw [hnly, logVec_half (Φ := Φ) (y := wy) (by rw [hwy1]; norm_num)]
      exact log_half hA hwysmall
    rw [hxy, coneC0]
    exact ⟨by rw [metric_half, heta_y],
      by rw [metric_half, timeField_half, heta_e0y]; linarith⟩
  -- the pieces
  have hccA : SH.CCPiece (nlA Φ lam) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzR ⟨by rw [hlz]; exact hwz0, hrel0xz⟩
  have hccBrad : SH.CCPiece (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzR hyR ⟨by rw [hly]; exact hwm0, hrel0zy⟩
  have hccB : SH.CCPiece (nlB Φ lam) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)))
      (a := 0) (b := 1) hccBrad
    simpa [nlB, show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hjoin : nlA Φ lam 1 = nlB Φ lam 1 := by
    show SH.radialC chart Φ (chart.symm 0) (nlAxis lam) 1
      = shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) 1
    rw [shift_apply, show (1 : ℝ) - 1 = 0 by norm_num,
      (radial_ends (S := SH) hD hL hxR hzR).2,
      (radial_ends (S := SH) hD hL hzR hyR).1]
  -- containment on the two halves, from the frozen radial block
  have hAimR : ∀ t ∈ Icc (0 : ℝ) 1, nlA Φ lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    exact (hRM (chart.symm 0) hxU (nlAxis lam) hzU hrel0xz).2.2.1 t ht
  have hBimR : ∀ t ∈ Icc (1 : ℝ) 2, nlB Φ lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    show shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) t ∈ _
    rw [shift_apply]
    exact (hRM (nlAxis lam) hzU (nlAxis (3 * lam)) hyU hrel0zy).2.2.1 (t - 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the two null lengths
  have hPT0 : SH.properTimeC2 (nlA Φ lam) 0 1 = 0 := by
    show SH.properTimeC2 (SH.radialC chart Φ (chart.symm 0) (nlAxis lam)) 0 1 = 0
    rw [radial_properTime (S := SH) hD hκ hL hR hG hxR hzR, logRho]
    have hQ : SH.logQ chart chart_mem Φ (chart.symm 0) (nlAxis lam) = 0 := by
      show (SH.metric chart chart_mem).g (chart (chart.symm 0))
        (logVec chart Φ (chart.symm 0) (nlAxis lam))
        (logVec chart Φ (chart.symm 0) (nlAxis lam)) = 0
      rw [chart_zero_h, hlz, metric_half, heta_z]
    rw [hQ]
    simp
  have hPT1 : SH.properTimeC2 (nlB Φ lam) 1 2 = 0 := by
    have hbase : SH.properTimeC2 (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) 0 1 = 0 := by
      rw [radial_properTime (S := SH) hD hκ hL hR hG hzR hyR, logRho]
      have hQ : SH.logQ chart chart_mem Φ (nlAxis lam) (nlAxis (3 * lam)) = 0 := by
        show (SH.metric chart chart_mem).g (chart (nlAxis lam))
          (logVec chart Φ (nlAxis lam) (nlAxis (3 * lam)))
          (logVec chart Φ (nlAxis lam) (nlAxis (3 * lam))) = 0
        rw [hly, hcz', metric_half, heta_m]
      rw [hQ]
      simp
    have h := properTime_shift (S := SH) (r := SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)))
      (a := 0) (b := 1)
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h
    show SH.properTimeC2
      (shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)))) 1 2 = 0
    rw [h, hbase]
  have hPT : SH.properTimeC2 (nlChain Φ lam) 0 2 = 0 := by
    show SH.properTimeC2 (splice (nlA Φ lam) (nlB Φ lam) 1) 0 2 = 0
    rw [(spliceProps SH (nlA Φ lam) (nlB Φ lam) 0 1 2 (by norm_num) (by norm_num)
      hccA hccB hjoin).2.2.2.2.2, hPT0, hPT1]
    ring
  -- the frozen radial upper bound gives length maximality on `C = R`
  have hρxy : SH.logRho chart chart_mem Φ (chart.symm 0) (nlAxis (3 * lam)) = 0 := by
    rw [logRho]
    have hQ : SH.logQ chart chart_mem Φ (chart.symm 0) (nlAxis (3 * lam)) = 0 := by
      show (SH.metric chart chart_mem).g (chart (chart.symm 0))
        (logVec chart Φ (chart.symm 0) (nlAxis (3 * lam)))
        (logVec chart Φ (chart.symm 0) (nlAxis (3 * lam))) = 0
      rw [chart_zero_h]
      have hxy : logVec chart Φ (chart.symm 0) (nlAxis (3 * lam)) = wy := by
        rw [hnly, logVec_half (Φ := Φ) (y := wy) (by rw [hwy1]; norm_num)]
        exact log_half hA hwysmall
      rw [hxy, metric_half, heta_y]
    rw [hQ]
    simp
  have hchainStart : nlChain Φ lam 0 = chart.symm 0 := by
    show splice (nlA Φ lam) (nlB Φ lam) 1 0 = chart.symm 0
    rw [splice_of_le (by norm_num)]
    exact (radial_ends (S := SH) hD hL hxR hzR).1
  have hchainEnd : nlChain Φ lam 2 = nlAxis (3 * lam) := by
    show splice (nlA Φ lam) (nlB Φ lam) 1 2 = nlAxis (3 * lam)
    rw [splice_of_gt (by norm_num)]
    show shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) 2 = nlAxis (3 * lam)
    rw [shift_apply, show (2 : ℝ) - 1 = 1 by norm_num]
    exact (radial_ends (S := SH) hD hL hzR hyR).2
  have hLM : LengthMaxIn SH (chartBallSet chart (chart (chart.symm 0)) ro) (nlChain Φ lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show SH.IsPWFutureCausalC2 (splice (nlA Φ lam) (nlB Φ lam) 1) 0 2
      exact (spliceProps SH (nlA Φ lam) (nlB Φ lam) 0 1 2 (by norm_num) (by norm_num)
        hccA hccB hjoin).2.2.1
    · intro t ht
      show splice (nlA Φ lam) (nlB Φ lam) 1 t ∈ chartBallSet chart (chart (chart.symm 0)) ro
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimR t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimR t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hRM (chart.symm 0) hxU (nlAxis (3 * lam)) hyU hrel0xy)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hρxy] at hbound
      rw [hPT]
      exact hbound
  -- §5: positive proportionality with `k = 2`
  have hvelA : vel (E := StrictC2.E4) (nlA Φ lam) 1 = wz := by
    show vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (nlAxis lam)) 1 = wz
    rw [vel_radial_chart (x := chart.symm 0) (y := nlAxis lam) (p := 0) (q := wz) chart_zero_h hcz'
      (by norm_num) hwz1 (by rw [log_half hA hwzsmall]; exact hwz1) ⟨by norm_num, by norm_num⟩]
    exact log_half hA hwzsmall
  have hvelB : vel (E := StrictC2.E4) (nlB Φ lam) 1 = wm := by
    show vel (E := StrictC2.E4) (shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)))) 1 = wm
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    have hny' : chart (nlAxis (3 * lam)) = wy := by
      rw [hnly]
      exact chart_symm_chart_h (by rw [hwy1]; norm_num)
    have hwvy : Φ wz wy = wm := by
      rw [← hcz', ← hny']
      exact hly
    rw [vel_radial_chart (x := nlAxis lam) (y := nlAxis (3 * lam)) (p := wz) (q := wy) hcz' hny'
      (by rw [hwz1]; norm_num) hwy1 (by rw [hwvy]; exact hwm1) ⟨by norm_num, by norm_num⟩]
    exact hwvy
  have hprop : ∃ k : ℝ, 0 < k ∧
      vel (E := StrictC2.E4) (nlB Φ lam) 1 = k • vel (E := StrictC2.E4) (nlA Φ lam) 1 := by
    refine ⟨2, by norm_num, ?_⟩
    rw [hvelB, hvelA]
    show wm = 2 • wz
    rw [hwm, hwz, smul_smul]
  -- §6: one common actual maximal geodesic
  have hI₀ : Icc (0 : ℝ) 1 ⊆ Ioo (-κ) (1 + κ) := by
    intro t ht
    exact ⟨by linarith [ht.1, hκ], by linarith [ht.2]⟩
  have hgeoA : SH.IsSpacetimeGeodesic (SH.radialC chart Φ (chart.symm 0) (nlAxis lam))
      (Ioo (-κ) (1 + κ)) :=
    (hD.2.1 (chart (chart.symm 0)) (ball_r_sub hL hxR.2)
      (logVec chart Φ (chart.symm 0) (nlAxis lam)) (log_mem hL hxR.2 hzR.2)).2.1
  have hgeoB : SH.IsSpacetimeGeodesic (nlB Φ lam)
      ((fun t : ℝ => 1 * t + (-1)) ⁻¹' Ioo (-κ) (1 + κ)) := by
    have hbase : SH.IsSpacetimeGeodesic
        (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam))) (Ioo (-κ) (1 + κ)) :=
      (hD.2.1 (chart (nlAxis lam)) (ball_r_sub hL hzR.2)
        (logVec chart Φ (nlAxis lam) (nlAxis (3 * lam))) (log_mem hL hzR.2 hyR.2)).2.1
    have h := hbase.comp_affine' (l := 1) one_ne_zero (-1)
    have hfun : nlB Φ lam
        = fun s => SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)) (1 * s + (-1)) := by
      funext s
      show SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)) (s - 1) = _
      rw [show s - 1 = 1 * s + (-1) by ring]
    rw [hfun]
    exact h
  have hI₁ : Icc (1 : ℝ) 2 ⊆ (fun t : ℝ => 1 * t + (-1)) ⁻¹' Ioo (-κ) (1 + κ) := by
    intro t ht
    show 1 * t + (-1) ∈ Ioo (-κ) (1 + κ)
    constructor <;> linarith [ht.1, ht.2, hκ]
  have hrig := rigidityStrongProps SH (chartBallSet chart (chart (chart.symm 0)) ro) hRopen
    (SH.radialC chart Φ (chart.symm 0) (nlAxis lam)) (Ioo (-κ) (1 + κ))
    (nlB Φ lam) ((fun t : ℝ => 1 * t + (-1)) ⁻¹' Ioo (-κ) (1 + κ))
    hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num) hI₀ hI₁ hccA hccB hjoin
    hAimR hBimR hLM
  obtain ⟨k, Γ, J, hkpos, hΓmax, h1J, hΓm, hΓvel, hvelk, hI₀J, hI₁J, hEq₀, hEq₁, hATJ,
    hΓa, hΓT, hccΓ, hPWΓ, hCinΓ, hPTΓ, hLMΓ, hcontΓ, hmonoΓ, hgraph⟩ := hrig
  -- the same witness's `k`, read back from the actual null velocities
  have hk2 : k = 2 := by
    have h : wm = k • wz := by
      rw [← hvelB, ← hvelA]
      exact hvelk
    rw [hwm, hwz, smul_smul] at h
    have h0v : 2 * lam = k * lam := by
      simpa [StrictC2.ev] using congrFun h 0
    nlinarith [h0v, hlam]
  have hT3 : (1 : ℝ) + k * (2 - 1) = 3 := by rw [hk2]; norm_num
  have hPT3 : SH.properTimeC2 Γ 0 3 = 0 := by
    have h := hPTΓ
    rw [hT3] at h
    rw [h]
    exact hPT
  -- the actual velocity norm of the common geodesic at the join is `0`
  have hgA0 : SH.gA Γ (vel Γ) (vel Γ) 1 = 0 := by
    have hpt : Γ 1 = chart.symm wz := by
      rw [hΓm]
      show SH.radialC chart Φ (chart.symm 0) (nlAxis lam) 1 = _
      rw [(radial_ends (S := SH) hD hL hxR hzR).2]
      exact hnlz
    have hv : vel (E := StrictC2.E4) Γ 1 = wz := hΓvel.trans hvelA
    show (SH.met (Γ 1)).g (chartAt E4 (Γ 1) (Γ 1)) (vel (E := StrictC2.E4) Γ 1)
      (vel (E := StrictC2.E4) Γ 1) = 0
    rw [hpt, hv]
    show Minkowski.eta wz wz = 0
    exact heta_z
  have hnotTL : ¬ SH.TLPiece Γ 0 3 := by
    intro hTL
    have h1J' : (1 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    have hneg := (hTL.2 1 h1J').2.2.1
    rw [hgA0] at hneg
    exact lt_irrefl 0 hneg
  have hATJ3 : Icc (0 : ℝ) 3 ⊆ J := by rw [← hT3]; exact hATJ
  have hcc3 : SH.CCPiece Γ 0 3 := by rw [← hT3]; exact hccΓ
  have hLM3 : LengthMaxIn SH (chartBallSet chart (chart (chart.symm 0)) ro) Γ 0 3 := by
    rw [← hT3]; exact hLMΓ
  refine ⟨hLM, hPT, k, Γ, J, hk2, hΓmax, hATJ3, hcc3, hLM3, hPT3, hgA0, hnotTL, ?_⟩
  intro r s hr hrs hs3
  exact maximalCausalNoInteriorConjugate SH _ hRopen Γ J 0 3 hΓmax.1 hATJ3 hcc3 hLM3 r s hr hrs hs3

end HalfCtl30P

end SG30Spec

end SingularityLab.Geometry
