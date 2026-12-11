import SingularityLab.Geometry.SG29RCtlSpec
import SingularityLab.Geometry.SG29RStrong
import SingularityLab.Geometry.SG29CtlTL
import SingularityLab.Geometry.SG29CtlNull
import SingularityLab.Geometry.SG29CtlNonlin
import SingularityLab.Geometry.SG29CtlTwo

/-!
# SG-29R §2.1–2.2 (a): the nonlinear split and the SH timelike control, consuming the strong roots

The nonlinear control feeds the **actual** two closed pieces `[0, δ/2]`, `[δ/2, δ]` of the same
`npt` into `MaxForcesProportionalProps` and reads the returned `k` back as `1` from the actual
nonzero join velocity.  The timelike control feeds the frozen two pieces into `RigidityStrongProps`
and reads the same witness's `k` back as `2`, with `T = 3` and the common geodesic's actual length
`3λ`.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29RSpec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec

section HalfCtlR

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- the nonlinear time axis is an actual `C¹` future causal piece on any nonnegative interval. -/
theorem npt_ccPiece {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : SH.CCPiece npt a b := by
  refine ⟨hab, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := le_trans ha ht.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (chart.continuousAt_symm (by
      rw [chart_target]
      show (nlParam t • StrictC2.ev 0 : StrictC2.E4) 1 < 1
      simp [StrictC2.ev])).comp (f := fun s => nlParam s • StrictC2.ev 0)
      ((nlParam_continuous.continuousAt).smul_const _)
  · have hfun : (fun r => chartAt E4 (npt t) (npt r)) = fun r => nlParam r • StrictC2.ev 0 := by
      funext r
      rw [chartAt_eq]
      exact npt_chart r
    rw [hfun]
    exact (nlParam_contDiffAt t).smul_const _
  · rw [npt_vel t]
    intro h
    have h2 := congrFun h 0
    simp [StrictC2.ev] at h2
    linarith
  · rw [npt_gA t]
    nlinarith
  · show (SH.met (npt t)).g (chartAt E4 (npt t) (npt t)) (SH.timeVecC2 (npt t))
      (vel (E := StrictC2.E4) npt t) < 0
    have hmet : SH.met (npt t) = SH.metric chart chart_mem := rfl
    rw [hmet]
    show Minkowski.eta (StrictC2.ev 0) (vel (E := StrictC2.E4) npt t) < 0
    rw [npt_vel, Minkowski.eta_apply]
    simp [StrictC2.ev]
    nlinarith

/-- §2.1 **nonlinear SH: the actual split consumed by §5, `k = 1` read back**. -/
theorem controlSHNonlinStrong : ControlSHNonlinStrong := by
  obtain ⟨δ, ρ, κ, ro, ri, Φ, hδ0, hδ14, hδri, hA, hmem, hLM, -, hneg⟩ :=
    controlSHNonlinearParam
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, -, -, hUR, -, -⟩ := hA.1
  set m : ℝ := δ / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hmδ : m < δ := by rw [hm]; linarith
  set R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro with hR
  have hcc0 : SH.CCPiece npt 0 m := npt_ccPiece le_rfl hm0
  have hcc1 : SH.CCPiece npt m δ := npt_ccPiece hm0.le hmδ
  have hcont0 : ∀ t ∈ Icc (0 : ℝ) m, npt t ∈ R := fun t ht =>
    hmem t ⟨ht.1, le_trans ht.2 hmδ.le⟩
  have hcont1 : ∀ t ∈ Icc m δ, npt t ∈ R := fun t ht =>
    hmem t ⟨le_trans hm0.le ht.1, ht.2⟩
  have hsplice : splice npt npt m = npt := by
    funext t
    show (if t ≤ m then npt t else npt t) = npt t
    by_cases htm : t ≤ m
    · rw [if_pos htm]
    · rw [if_neg htm]
  have hLM' : LengthMaxIn SH R (splice npt npt m) 0 δ := by
    rw [hsplice]
    exact hLM
  -- the actual §5 root on the actual split
  obtain ⟨k, hkpos, hkvel⟩ :=
    maxForcesProportionalProps SH R hRopen npt npt 0 m δ hm0 hmδ hcc0 hcc1 rfl
      hcont0 hcont1 hLM'
  -- the returned `k` read back as `1` from the actual nonzero join velocity
  have hkpos' : 0 < 1 + 2 * m := by linarith
  have hk1 : k = 1 := by
    have hvelm : vel (E := StrictC2.E4) npt m = (1 + 2 * m) • StrictC2.ev 0 := npt_vel m
    rw [hvelm, smul_smul] at hkvel
    have h0 := congrFun hkvel 0
    simp only [Pi.smul_apply, smul_eq_mul, StrictC2.ev, Pi.single_eq_same] at h0
    nlinarith [h0, hkpos']
  refine ⟨δ, ρ, κ, ro, ri, Φ, hδ0, hδ14, hδri, hA, ?_⟩
  dsimp only
  refine ⟨hcc0, hcc1, rfl, hLM, hLM', ?_, hneg⟩
  refine ⟨k, hkpos, ?_, hk1⟩
  have hv1 : vel (E := StrictC2.E4) (fun t => npt (m + t)) 0
      = vel (E := StrictC2.E4) npt m := by
    have hfun : (fun t : ℝ => npt (m + t)) = fun t : ℝ => npt (1 * t + m) := by
      funext t; congr 1; ring
    rw [hfun, vel_comp_affine_local (E := StrictC2.E4) (X := HX) npt 1 m 0]
    simp
  have hv2 : vel (E := StrictC2.E4) (fun t => npt (t + m)) 0
      = vel (E := StrictC2.E4) npt m := by
    have hfun : (fun t : ℝ => npt (t + m)) = fun t : ℝ => npt (1 * t + m) := by
      funext t; congr 1; ring
    rw [hfun, vel_comp_affine_local (E := StrictC2.E4) (X := HX) npt 1 m 0]
    simp
  rw [hv1, hv2]
  exact hkvel

/-- §2.2 **SH timelike: the strong root's `k` read back as `2`, `T = 3`, common length `3λ`**. -/
theorem controlSHTLStrong : ControlSHTLStrong := by
  obtain ⟨h0, ρ, κ, ro, ri, Φ, ε, hA, hε, H⟩ := controlSHTLSplice
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, -, -, hUR, -, -⟩ := hA.1
  refine ⟨h0, ρ, κ, ro, ri, Φ, ε, hA, hε, ?_⟩
  intro lam hlam hlamε
  dsimp only
  obtain ⟨hccA, hccB, hjoin, hAimR, hBimR, hvelA, hvelB, hPT, hLM, -, Γ₀, J₀, -, -, -, -, -, -⟩ :=
    H lam hlam hlamε
  -- the two frozen geodesic pieces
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
  obtain ⟨k, Γ, J, hkpos, hΓmax, hmJ, hΓm, hΓvel, hvelk, hI₀J, hI₁J, hEq₀, hEq₁, hATJ,
    hΓa, hΓT, hccΓ, hPWΓ, hCinΓ, hPT', hLMΓ, hcont, hmono, hgraph⟩ :=
    rigidityStrongProps SH _ hRopen (tlA lam) univ (tlB lam) univ hgeoA hgeoB
      0 1 2 (by norm_num) (by norm_num) (subset_univ _) (subset_univ _) hccA hccB hjoin
      hAimR hBimR hLM
  -- the same witness's `k`, read back from the actual preferred velocities
  have hk2 : k = 2 := by
    have h : (2 * lam) • StrictC2.ev 0 = k • (lam • StrictC2.ev 0) := by
      rw [← hvelB, ← hvelA]
      exact hvelk
    rw [smul_smul] at h
    have h0v := congrFun h 0
    simp only [Pi.smul_apply, smul_eq_mul, StrictC2.ev, Pi.single_eq_same,
      mul_one] at h0v
    have h1 : k * lam = 2 * lam := h0v.symm
    exact mul_right_cancel₀ hlam.ne' h1
  have hT3 : (1 : ℝ) + k * (2 - 1) = 3 := by rw [hk2]; norm_num
  have hPT3 : SH.properTimeC2 Γ 0 3 = 3 * lam := by
    have h := hPT'
    rw [hT3] at h
    rw [h]
    exact hPT
  exact ⟨hccA, hccB, hjoin, hAimR, hBimR, hvelA, hvelB, hLM, hPT, k, Γ, J, hkpos, hk2,
    hΓmax, hmJ, hΓm, hvelk, hccΓ, hLMΓ, hPT3⟩

/-- §2.2 **SH null: the same root, `k = 2`, `T = 3`, actual length `0`, still not a `TLPiece`**. -/
theorem controlSHNullStrong : ControlSHNullStrong := by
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
  exact ⟨hccA, hccB, hjoin, hAimR, hBimR, hvelA, hvelB, hLM, hPT, k, Γ, J, hkpos, hk2,
    hΓmax, hvelk, hccΓ, hLMΓ, hPT3, hgA0, hnotTL⟩



end HalfCtlR

section TwoCtlR

open TwoChart
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- §2.3 **strict-`C²` two-chart: `Rm` and `Rp` each consume the strong root**, each reading `k = 2`,
`T = 3` and the common geodesic's actual length `3λ`, with the frozen preferred velocities. -/
theorem controlTwoChartStrong : ControlTwoChartStrong := by
  have hC3 : ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 := controlTwoChartExp.1
  obtain ⟨ρm', κm', rm', ρp', κp', rp', ε', Φm', Φp', -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hε', hS⟩ := controlTwoChartExp.2.2.2.2.2.2
  obtain ⟨ρm, κm, rom, rim, Φm, hAm⟩ := localComparisonAt_exists S eMinus eMinus_mem
    (p := H.symm 0) (by show (H (H.symm 0)) 0 < 1; rw [H.apply_symm_apply]; simp)
  obtain ⟨ρp, κp, rop, rip, Φp, hAp⟩ := localComparisonAt_exists S ePlus ePlus_mem
    (p := H.symm 0) (by show -1 < (H (H.symm 0)) 0; rw [H.apply_symm_apply]; simp)
  have hrim : 0 < rim := hAm.1.2.2.1
  have hrip : 0 < rip := hAp.1.2.2.1
  have hrimo : rim ≤ rom := hAm.1.2.2.2.1
  have hripo : rip ≤ rop := hAp.1.2.2.2.1
  set ε := min (min (min (rim / 4) (rip / 4)) (min (rom / 4) (rop / 8)))
    (min (ε' / 4) (1 / 8)) with hε_def
  have hε : 0 < ε := by
    refine lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by norm_num))
  refine ⟨hC3, ρm, κm, rom, rim, Φm, ρp, κp, rop, rip, Φp, ε, hAm, hAp, hε, ?_⟩
  intro lam hlam hlamε
  dsimp only
  -- the smallness consequences, one step at a time
  have hA : lam < min (min (rim / 4) (rip / 4)) (min (rom / 4) (rop / 8)) :=
    lt_of_lt_of_le hlamε (min_le_left _ _)
  have hB : lam < min (ε' / 4) (1 / 8) := lt_of_lt_of_le hlamε (min_le_right _ _)
  have hA1 : lam < min (rim / 4) (rip / 4) := lt_of_lt_of_le hA (min_le_left _ _)
  have hA2 : lam < min (rom / 4) (rop / 8) := lt_of_lt_of_le hA (min_le_right _ _)
  have hlrim : lam < rim / 4 := lt_of_lt_of_le hA1 (min_le_left _ _)
  have hlrip : lam < rip / 4 := lt_of_lt_of_le hA1 (min_le_right _ _)
  have hlrom : lam < rom / 4 := lt_of_lt_of_le hA2 (min_le_left _ _)
  have hlrop : lam < rop / 8 := lt_of_lt_of_le hA2 (min_le_right _ _)
  have hlε' : lam < ε' / 4 := lt_of_lt_of_le hB (min_le_left _ _)
  have hl8 : lam < 1 / 8 := lt_of_lt_of_le hB (min_le_right _ _)
  have hb1 : 3 * lam < rim := by linarith
  have hb2 : 3 * lam < rip := by linarith
  have hb3 : 3 * lam < rom := by linarith
  have hb4 : lam < rop / 8 := hlrop
  have hb5 : 3 * lam < ε' := by linarith
  have hb6 : 3 * lam < 1 := by linarith
  -- the frozen radial readings at the far endpoint `γ(3λ)`
  obtain ⟨hyU_m, -, hrelT_m, hrhoM⟩ := rootM (ε' := ε') hAm
    (fun c hc => (hS c hc).2.2.2.2.2.2.1) (by linarith) hb1 hb5 (by linarith)
  obtain ⟨hyU_p, -, -, hrelT_p, hrhoP⟩ := rootP (ε' := ε') hAp
    (fun c hc => (hS c hc).2.2.2.2.2.2.2.1) (by linarith) hb2 hb5 (by linarith)
  have hrel_m : S.logRel0 eMinus eMinus_mem Φm (H.symm 0) (gamma (3 * lam)) := hrelT_m.c0
  have hrel_p : S.logRel0 ePlus ePlus_mem Φp (H.symm 0) (gamma (3 * lam)) := hrelT_p.c0
  -- the two affine pieces as actual `CCPiece`s
  have hTL0 : S.TLPiece gamma 0 lam :=
    tc_gamma_tlPiece (lam := lam) (a := 0) (b := lam) hb6 hlam
      (by intro s hs; exact ⟨hs.1, by linarith [hs.2]⟩)
  have hTL1 : S.TLPiece gamma lam (3 * lam) :=
    tc_gamma_tlPiece (lam := lam) (a := lam) (b := 3 * lam) hb6 (by linarith)
      (fun s hs => ⟨le_trans hlam.le hs.1, hs.2⟩)
  have hccA : S.CCPiece (tcA lam) 0 1 := by
    have h := hTL0.cc.comp_affine (S := S) (l := lam) (m := 0) hlam
    have e1 : ((0 : ℝ) - 0) / lam = 0 := by simp
    have e2 : (lam - 0) / lam = 1 := by rw [sub_zero, div_self hlam.ne']
    rw [e1, e2] at h
    have hfun : (fun s : ℝ => gamma (lam * s + 0)) = tcA lam := by
      funext s; rw [add_zero]; rfl
    rwa [hfun] at h
  have hccB : S.CCPiece (tcB lam) 1 2 := by
    have h := hTL1.cc.comp_affine (S := S) (l := 2 * lam) (m := -lam) (by linarith)
    have e1 : ((lam : ℝ) - -lam) / (2 * lam) = 1 := by field_simp; ring
    have e2 : (3 * lam - -lam) / (2 * lam) = 2 := by field_simp; ring
    rw [e1, e2] at h
    have hfun : (fun s : ℝ => gamma (2 * lam * s + -lam)) = tcB lam := by
      funext s
      show gamma (2 * lam * s + -lam) = gamma (lam + 2 * lam * (s - 1))
      congr 1
      ring
    rwa [hfun] at h
  have hjoin : tcA lam 1 = tcB lam 1 := by
    show gamma (lam * 1) = gamma (lam + 2 * lam * (1 - 1))
    rw [show lam * 1 = lam by ring, show lam + 2 * lam * (1 - 1) = lam by ring]
  -- the spliced actual length
  obtain ⟨-, -, hPW, -, -, hsum⟩ :=
    spliceProps S (tcA lam) (tcB lam) 0 1 2 (by norm_num) (by norm_num) hccA hccB hjoin
  have hPTA : S.properTimeC2 (tcA lam) 0 1 = lam := by
    have hfun : tcA lam = fun s => gamma (lam * s + 0) := by
      funext s; rw [add_zero]; rfl
    rw [hfun]
    have h := properTimeC2_comp_affine (S := S) gamma hlam 0 0 lam
    have e1 : ((0 : ℝ) - 0) / lam = 0 := by simp
    have e2 : (lam - 0) / lam = 1 := by rw [sub_zero, div_self hlam.ne']
    rw [e1, e2] at h
    rw [h, properTimeC2_geodesic (S := S) (γ := gamma) (a := 0) (b := lam) hlam.le
      (fun t _ => gA_gamma t)]
    ring
  have hPTB : S.properTimeC2 (tcB lam) 1 2 = 2 * lam := by
    have hfun : tcB lam = fun s => gamma (2 * lam * s + -lam) := by
      funext s
      show gamma (lam + 2 * lam * (s - 1)) = gamma (2 * lam * s + -lam)
      congr 1; ring
    rw [hfun]
    have h := properTimeC2_comp_affine (S := S) gamma (by linarith : (0:ℝ) < 2 * lam) (-lam)
      lam (3 * lam)
    have e1 : ((lam : ℝ) - -lam) / (2 * lam) = 1 := by field_simp; ring
    have e2 : (3 * lam - -lam) / (2 * lam) = 2 := by field_simp; ring
    rw [e1, e2] at h
    rw [h, properTimeC2_geodesic (S := S) (γ := gamma) (a := lam) (b := 3 * lam) (by linarith)
      (fun t _ => gA_gamma t)]
    ring
  have hPT : S.properTimeC2 (tcChain lam) 0 2 = 3 * lam := by
    show S.properTimeC2 (splice (tcA lam) (tcB lam) 1) 0 2 = 3 * lam
    rw [hsum, hPTA, hPTB]; ring
  -- the preferred chart at the join and the actual preferred velocities
  have hchart : chartAt E4 (tcA lam 1) = ePlus := by
    rw [chartAt_eq]
    show (if (H (gamma (lam * 1))) 0 < 0 then eMinus else ePlus) = ePlus
    rw [H_gamma_zero]
    exact if_neg (by linarith)
  have hvelA := tc_vel_A hlam
  have hvelB := tc_vel_B hlam
  have hvelne : vel (E := StrictC2.E4) (tcA lam) 1 ≠ lam • StrictC2.ev 0 := by
    intro h
    rw [hvelA] at h
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1
    simp [StrictC2.ev] at h1
    nlinarith [h1, hlam, sq_pos_of_pos hlam]
  -- the endpoints
  have hpU_m : H.symm 0 ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    have h := mem_ballM (a := 0) (b := 0) (r := rim) (by norm_num) (by simpa using hrim)
    simpa using h
  have hpU_p : H.symm 0 ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    have h := mem_ballP (a := 0) (b := 0) (r := rip) (by norm_num) (by simpa using hrip)
    simpa using h
  -- containment of the geodesic segment in the two outer balls
  have hseg_m : ∀ s ∈ Icc (0 : ℝ) (3 * lam),
      gamma s ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro s hs
    have hs1 : s < 1 := by linarith [hs.2]
    have hnorm : ‖(s • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1 : E4)‖ < rom := by
      have hs0 : 0 ≤ s := hs.1
      have hsmall : s < rom := by linarith [hs.2]
      have hle : ‖s • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1‖ ≤ s :=
        norm_comb01_le hs0 (by rw [abs_of_nonneg hs0]) (by simp [hs0])
      linarith
    have hp := mem_ballM (a := s) (b := 0) (r := rom) hs1 hnorm
    simpa [gamma] using hp
  have hseg_p : ∀ s ∈ Icc (0 : ℝ) (3 * lam),
      gamma s ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro s hs
    have hs1 : -1 < s := by linarith [hs.1]
    have hs0 : 0 ≤ s := hs.1
    have hsle1 : s ≤ 1 := by linarith [hs.2]
    have hsq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hsle1), sq_nonneg s]
    have hnorm : ‖(s • StrictC2.ev 0 + (0 + s ^ 2) • StrictC2.ev 1 : E4)‖ < rop := by
      have hzero : (0 : ℝ) + s ^ 2 = s ^ 2 := by ring
      rw [hzero]
      have hBnonneg : (0 : ℝ) ≤ s + s ^ 2 := by nlinarith [hs0, sq_nonneg s]
      have ha : |s| ≤ s + s ^ 2 := by rw [abs_of_nonneg hs0]; nlinarith [sq_nonneg s]
      have hb : |s ^ 2| ≤ s + s ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [hs0]
      have hle : ‖s • StrictC2.ev 0 + s ^ 2 • StrictC2.ev 1‖ ≤ s + s ^ 2 :=
        norm_comb01_le hBnonneg ha hb
      have hup : s + s ^ 2 < rop := by nlinarith [hsq, hs.2, hlrop]
      linarith
    have hp := mem_ballP (a := s) (b := 0) (r := rop) hs1 hnorm
    simpa [gamma] using hp
  have hAimR : ∀ t ∈ Icc (0 : ℝ) 1,
      tcA lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    exact hseg_m (lam * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2, hlam]⟩
  have hBimR : ∀ t ∈ Icc (1 : ℝ) 2,
      tcB lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    exact hseg_m (lam + 2 * lam * (t - 1))
      ⟨by nlinarith [ht.1, hlam], by nlinarith [ht.2, hlam]⟩
  have hAimP : ∀ t ∈ Icc (0 : ℝ) 1,
      tcA lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    exact hseg_p (lam * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2, hlam]⟩
  have hBimP : ∀ t ∈ Icc (1 : ℝ) 2,
      tcB lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    exact hseg_p (lam + 2 * lam * (t - 1))
      ⟨by nlinarith [ht.1, hlam], by nlinarith [ht.2, hlam]⟩
  -- the endpoints of the chain
  have hchainStart : tcChain lam 0 = H.symm 0 := by
    show splice (tcA lam) (tcB lam) 1 0 = H.symm 0
    rw [splice_of_le (by norm_num)]
    show gamma (lam * 0) = H.symm 0
    rw [show lam * 0 = 0 by ring]
    simp [gamma]
  have hchainEnd : tcChain lam 2 = gamma (3 * lam) := by
    show splice (tcA lam) (tcB lam) 1 2 = gamma (3 * lam)
    rw [splice_of_gt (by norm_num)]
    show gamma (lam + 2 * lam * (2 - 1)) = gamma (3 * lam)
    rw [show lam + 2 * lam * (2 - 1) = 3 * lam by ring]
  -- length maximality in each chart, from the frozen radial upper bound
  have hLMm : LengthMaxIn S (chartBallSet eMinus (eMinus (H.symm 0)) rom) (tcChain lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show S.IsPWFutureCausalC2 (splice (tcA lam) (tcB lam) 1) 0 2
      exact hPW
    · intro t ht
      show splice (tcA lam) (tcB lam) 1 t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimR t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimR t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hAm.2.2.2.2.2.2.2.2 (H.symm 0) hpU_m (gamma (3 * lam)) hyU_m hrel_m)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hrhoM] at hbound
      rw [hPT]
      exact hbound
  have hLMp : LengthMaxIn S (chartBallSet ePlus (ePlus (H.symm 0)) rop) (tcChain lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show S.IsPWFutureCausalC2 (splice (tcA lam) (tcB lam) 1) 0 2
      exact hPW
    · intro t ht
      show splice (tcA lam) (tcB lam) 1 t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimP t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimP t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hAp.2.2.2.2.2.2.2.2 (H.symm 0) hpU_p (gamma (3 * lam)) hyU_p hrel_p)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hrhoP] at hbound
      rw [hPT]
      exact hbound
  -- §5: proportionality with `k = 2`
  have hprop : ∃ k : ℝ, 0 < k ∧
      vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1 := by
    refine ⟨2, by norm_num, ?_⟩
    rw [hvelA, hvelB, smul_add, smul_smul, smul_smul]
    congr 1
    ring
  -- §6: the common actual maximal geodesic
  have hgeoA : S.IsSpacetimeGeodesic (tcA lam) univ := by
    have hfun : tcA lam = fun s : ℝ => gamma (lam * s + 0) := by
      funext s; rw [add_zero]; rfl
    rw [hfun]
    have h := gamma_isSpacetimeGeodesic.comp_affine' (l := lam) hlam.ne' 0
    simpa using h
  have hgeoB : S.IsSpacetimeGeodesic (tcB lam) univ := by
    have hfun : tcB lam = fun s : ℝ => gamma (2 * lam * s + -lam) := by
      funext s
      show gamma (lam + 2 * lam * (s - 1)) = gamma (2 * lam * s + -lam)
      congr 1; ring
    rw [hfun]
    have h := gamma_isSpacetimeGeodesic.comp_affine' (l := 2 * lam) (by linarith) (-lam)
    simpa using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRopen_m, -, -, -, -, -⟩ := hAm.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRopen_p, -, -, -, -, -⟩ := hAp.1
  -- the strong root in `Rm`
  obtain ⟨k, Γm, Jm, hkpos, hΓmax, h1J, hΓm, hΓvel, hvelk, -, -, hEq₀m, hEq₁m, hATJ,
    hΓa, hΓT, hccΓ, hPWΓ, hCinΓ, hPTΓ, hLMΓ, -, -, -⟩ :=
    rigidityStrongProps S (chartBallSet eMinus (eMinus (H.symm 0)) rom) hRopen_m
      (tcA lam) univ (tcB lam) univ
      hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num) (subset_univ _) (subset_univ _)
      hccA hccB hjoin hAimR hBimR hLMm
  have hk2 : k = 2 := by
    have h : (2 * lam) • StrictC2.ev 0 + (4 * lam ^ 2) • StrictC2.ev 1
        = k • (lam • StrictC2.ev 0 + (2 * lam ^ 2) • StrictC2.ev 1) := by
      rw [← hvelB, ← hvelA]
      exact hvelk
    rw [smul_add, smul_smul, smul_smul] at h
    have h0 : 2 * lam = k * lam := by
      simpa [StrictC2.ev] using congrFun h 0
    nlinarith [h0, hlam]
  have hT3m : (1 : ℝ) + k * (2 - 1) = 3 := by rw [hk2]; norm_num
  have hPT3m : S.properTimeC2 Γm 0 3 = 3 * lam := by
    have h := hPTΓ
    rw [hT3m] at h
    rw [h]
    exact hPT
  -- the strong root in `Rp`
  obtain ⟨k', Γp, Jp, hkpos', hΓmax', h1J', hΓm', hΓvel', hvelk', -, -, hEq₀p, hEq₁p, hATJ',
    hΓa', hΓT', hccΓ', hPWΓ', hCinΓ', hPTΓ', hLMΓ', -, -, -⟩ :=
    rigidityStrongProps S (chartBallSet ePlus (ePlus (H.symm 0)) rop) hRopen_p
      (tcA lam) univ (tcB lam) univ
      hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num) (subset_univ _) (subset_univ _)
      hccA hccB hjoin hAimP hBimP hLMp
  have hk2' : k' = 2 := by
    have h : (2 * lam) • StrictC2.ev 0 + (4 * lam ^ 2) • StrictC2.ev 1
        = k' • (lam • StrictC2.ev 0 + (2 * lam ^ 2) • StrictC2.ev 1) := by
      rw [← hvelB, ← hvelA]
      exact hvelk'
    rw [smul_add, smul_smul, smul_smul] at h
    have h0 : 2 * lam = k' * lam := by
      simpa [StrictC2.ev] using congrFun h 0
    nlinarith [h0, hlam]
  have hT3p : (1 : ℝ) + k' * (2 - 1) = 3 := by rw [hk2']; norm_num
  have hPT3p : S.properTimeC2 Γp 0 3 = 3 * lam := by
    have h := hPTΓ'
    rw [hT3p] at h
    rw [h]
    exact hPT
  exact ⟨hccA, hccB, hjoin, hvelA, hvelB, hAimR, hBimR, hAimP, hBimP, hLMm, hLMp,
    ⟨k, Γm, Jm, hkpos, hk2, hΓmax, hvelk, hccΓ, hLMΓ, hPT3m⟩,
    ⟨k', Γp, Jp, hkpos', hk2', hΓmax', hvelk', hccΓ', hLMΓ', hPT3p⟩⟩

end TwoCtlR


end SG29RSpec

end SingularityLab.Geometry
