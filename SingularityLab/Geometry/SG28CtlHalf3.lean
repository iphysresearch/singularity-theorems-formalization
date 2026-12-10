import SingularityLab.Geometry.SG28CtlHalf2

/-!
# SG-28 §7.2: the SH proportional-equality negative control

On the same frozen SG-27 data with `x = chart⁻¹0`:

* timelike (positive-ray) version: `z = chart⁻¹(λe₀)`, `y = chart⁻¹(3λe₀)`.  The actual join
  velocities are `λe₀` and `2λe₀`: different but positively proportional, and the spliced length
  `λ + 2λ = 3λ = rho_x(y)`.  So "unequal velocities" is a wrong strictness condition; the right one
  is that the two lie on different positive rays.
* same-direction null version: `e₀ ↦ e₀+e₂` gives join velocities `λ(e₀+e₂)` and `2λ(e₀+e₂)`,
  spliced length `0 = rho_x(y)`, `Rel0(x,y)` holds and `RelT(x,y)` does not.  Nothing here claims
  that every null splice becomes timelike.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  LorentzSpacetimeC2 SG26Spec SG27Spec SG28Spec

theorem controlSHProportionalEquality : SG28Spec.ControlSHProportionalEquality := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  refine ⟨ρ, κ, ro, ri, Φ,
    min (ri / 16) (min (ro / 16) (min (1 / 32) (ρ / 16))), hA,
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
  have hlhalf : lam < 1 / 2 := by linarith
  -- shorthand points
  have hcx : chart (chart.symm 0 : HX) = 0 := chart_zero_h
  have hczT : chart (qTH lam) = lam • StrictC2.ev 0 := by
    show chart (chart.symm (lam • StrictC2.ev 0)) = _
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hcyT : chart (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 := by
    show chart (chart.symm ((3 * lam) • StrictC2.ev 0)) = _
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hczN : chart (qNH lam) = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show chart (chart.symm (lam • (StrictC2.ev 0 + StrictC2.ev 2))) = _
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hcyN : chart (qNH (3 * lam)) = (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show chart (chart.symm ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))) = _
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  -- norm bounds
  have hsum1 : lam + (2 * lam) = 3 * lam := by ring
  have hnz : ‖(lam • StrictC2.ev 0 : StrictC2.E4)‖ ≤ lam := norm_smul_ev0_le hlam.le
  have hny : ‖((3 * lam) • StrictC2.ev 0 : StrictC2.E4)‖ ≤ 3 * lam :=
    norm_smul_ev0_le (by linarith)
  have hnd : ‖((3 * lam) • StrictC2.ev 0 : StrictC2.E4) - lam • StrictC2.ev 0‖ ≤ 2 * lam := by
    have h : ((3 * lam) • StrictC2.ev 0 : StrictC2.E4) - lam • StrictC2.ev 0
        = (2 * lam) • StrictC2.ev 0 := by module
    rw [h]
    exact norm_smul_ev0_le (by linarith)
  have hnzN : ‖(lam • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4)‖ ≤ lam :=
    norm_smul_wz_le hlam.le
  have hnyN : ‖((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4)‖ ≤ 3 * lam :=
    norm_smul_wz_le (by linarith)
  have hndN : ‖((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4)
      - lam • (StrictC2.ev 0 + StrictC2.ev 2)‖ ≤ 2 * lam := by
    have h : ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4)
        - lam • (StrictC2.ev 0 + StrictC2.ev 2) = (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) := by
      module
    rw [h]
    exact norm_smul_wz_le (by linarith)
  -- log vectors, timelike version
  have hl1T : logVec chart Φ (chart.symm 0) (qTH lam) = lam • StrictC2.ev 0 := by
    show Φ (chart (chart.symm 0)) (chart (qTH lam)) = _
    rw [hcx, hczT]
    exact log_half hA (hnz.trans_lt (lt_min hlro hlhalf))
  have hl2T : logVec chart Φ (qTH lam) (qTH (3 * lam)) = (2 * lam) • StrictC2.ev 0 := by
    show Φ (chart (qTH lam)) (chart (qTH (3 * lam))) = _
    rw [hczT, hcyT,
      log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev])
        (hnz.trans_lt hlro) (hny.trans_lt (by linarith))
        (hnd.trans_lt (by linarith : 2 * lam < ρ))]
    module

  -- log vectors, null version
  have hl1N : logVec chart Φ (chart.symm 0) (qNH lam)
      = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show Φ (chart (chart.symm 0)) (chart (qNH lam)) = _
    rw [hcx, hczN]
    exact log_half hA (hnzN.trans_lt (lt_min hlro hlhalf))
  have hl2N : logVec chart Φ (qNH lam) (qNH (3 * lam))
      = (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show Φ (chart (qNH lam)) (chart (qNH (3 * lam))) = _
    rw [hczN, hcyN,
      log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev])
        (hnzN.trans_lt hlro) (hnyN.trans_lt (by linarith))
        (hndN.trans_lt (by linarith : 2 * lam < ρ))]
    module

  -- cone conditions for the four radial pieces
  have hetaT : Minkowski.eta (lam • StrictC2.ev 0) (lam • StrictC2.ev 0) = -lam ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaT2 : Minkowski.eta ((2 * lam) • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0) = -(2 * lam) ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaY : Minkowski.eta ((3 * lam) • StrictC2.ev 0) ((3 * lam) • StrictC2.ev 0) = -(3 * lam) ^ 2 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hetaN : Minkowski.eta (lam • (StrictC2.ev 0 + StrictC2.ev 2))
      (lam • (StrictC2.ev 0 + StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hetaN2 : Minkowski.eta ((2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))
      ((2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]
  have hetaYN : Minkowski.eta ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))
      ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]; simp [StrictC2.ev]

  have hcone_xzT : SH.coneC chart chart_mem (chart (chart.symm 0)) (logVec chart Φ (chart.symm 0) (qTH lam)) := by
    rw [hcx, hl1T]
    refine ⟨by intro h; have h2 := congrFun h 0; simp [StrictC2.ev] at h2; linarith, ?_⟩
    show (SH.metric chart chart_mem).g (0 : StrictC2.E4) (lam • StrictC2.ev 0)
        (lam • StrictC2.ev 0) ≤ 0 ∧
      (SH.metric chart chart_mem).g (0 : StrictC2.E4)
        (SH.timeField chart chart_mem (0 : StrictC2.E4)) (lam • StrictC2.ev 0) ≤ 0
    rw [metric_half, timeField_half, hetaT, Minkowski.eta_apply]
    refine ⟨by nlinarith [sq_nonneg lam], by simp [StrictC2.ev]; linarith⟩
  have hcone_zyT : SH.coneC chart chart_mem (chart (qTH lam))

      (logVec chart Φ (qTH lam) (qTH (3 * lam))) := by
    rw [hczT, hl2T]
    refine ⟨by intro h; have h2 := congrFun h 0; simp [StrictC2.ev] at h2; linarith, ?_⟩
    show (SH.metric chart chart_mem).g (lam • StrictC2.ev 0) ((2 * lam) • StrictC2.ev 0)
        ((2 * lam) • StrictC2.ev 0) ≤ 0 ∧
      (SH.metric chart chart_mem).g (lam • StrictC2.ev 0)
        (SH.timeField chart chart_mem (lam • StrictC2.ev 0)) ((2 * lam) • StrictC2.ev 0) ≤ 0
    rw [metric_half, timeField_half, hetaT2, Minkowski.eta_apply]
    refine ⟨by nlinarith [sq_nonneg (2 * lam)], by simp [StrictC2.ev]; linarith⟩

  have hcone_xzN : SH.coneC chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH lam)) := by
    rw [hcx, hl1N]
    refine ⟨by intro h; have h2 := congrFun h 0; simp [StrictC2.ev] at h2; linarith, ?_⟩
    show (SH.metric chart chart_mem).g (0 : StrictC2.E4)
        (lam • (StrictC2.ev 0 + StrictC2.ev 2)) (lam • (StrictC2.ev 0 + StrictC2.ev 2)) ≤ 0 ∧
      (SH.metric chart chart_mem).g (0 : StrictC2.E4)
        (SH.timeField chart chart_mem (0 : StrictC2.E4))
        (lam • (StrictC2.ev 0 + StrictC2.ev 2)) ≤ 0
    rw [metric_half, timeField_half, hetaN, Minkowski.eta_apply]
    refine ⟨by linarith, by simp [StrictC2.ev]; linarith⟩
  have hcone_zyN : SH.coneC chart chart_mem (chart (qNH lam))
      (logVec chart Φ (qNH lam) (qNH (3 * lam))) := by
    rw [hczN, hl2N]
    refine ⟨by intro h; have h2 := congrFun h 0; simp [StrictC2.ev] at h2; linarith, ?_⟩
    show (SH.metric chart chart_mem).g (lam • (StrictC2.ev 0 + StrictC2.ev 2))
        ((2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))
        ((2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2)) ≤ 0 ∧
      (SH.metric chart chart_mem).g (lam • (StrictC2.ev 0 + StrictC2.ev 2))
        (SH.timeField chart chart_mem (lam • (StrictC2.ev 0 + StrictC2.ev 2)))
        ((2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2)) ≤ 0
    rw [metric_half, timeField_half, hetaN2, Minkowski.eta_apply]
    refine ⟨by linarith, by simp [StrictC2.ev]; linarith⟩

  -- ball memberships
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hzTU : qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    show chart.symm (lam • StrictC2.ev 0) ∈ _
    exact mem_ballSet (by simp [StrictC2.ev]) (hnz.trans_lt hlri)
  have hyTU : qTH (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    show chart.symm ((3 * lam) • StrictC2.ev 0) ∈ _
    exact mem_ballSet (by simp [StrictC2.ev]) (hny.trans_lt (by linarith))
  have hzNU : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    show chart.symm (lam • (StrictC2.ev 0 + StrictC2.ev 2)) ∈ _
    exact mem_ballSet (by simp [StrictC2.ev]) (hnzN.trans_lt hlri)
  have hyNU : qNH (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    show chart.symm ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2)) ∈ _
    exact mem_ballSet (by simp [StrictC2.ev]) (hnyN.trans_lt (by linarith))
  have hxR : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hxU
  have hzTR : qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hzTU
  have hyTR : qTH (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hyTU
  have hzNR : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hzNU
  have hyNR : qNH (3 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hyNU
  -- the four radial pieces
  have hpc1 : SH.CCPiece (SH.radialC chart Φ (chart.symm 0) (qTH lam)) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzTR hcone_xzT
  have hpc2 : SH.CCPiece (SH.radialC chart Φ (qTH lam) (qTH (3 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzTR hyTR hcone_zyT
  have hpc3 : SH.CCPiece (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzNR hcone_xzN
  have hpc4 : SH.CCPiece (SH.radialC chart Φ (qNH lam) (qNH (3 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzNR hyNR hcone_zyN
  have hpc2' : SH.CCPiece (shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))
      (a := 0) (b := 1) hpc2
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hpc4' : SH.CCPiece (shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))
      (a := 0) (b := 1) hpc4
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h

  -- joins
  have hend1T : SH.radialC chart Φ (chart.symm 0) (qTH lam) 1 = qTH lam :=
    (radial_ends hD hL hxR hzTR).2
  have hend2T0 : SH.radialC chart Φ (qTH lam) (qTH (3 * lam)) 0 = qTH lam :=
    (radial_ends hD hL hzTR hyTR).1
  have hend2T1 : SH.radialC chart Φ (qTH lam) (qTH (3 * lam)) 1 = qTH (3 * lam) :=
    (radial_ends hD hL hzTR hyTR).2
  have hjoinT : SH.radialC chart Φ (chart.symm 0) (qTH lam) 1
      = shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam))) 1 := by
    rw [hend1T, shift_apply, show (1 : ℝ) - 1 = 0 by norm_num, hend2T0]
  have hend1N : SH.radialC chart Φ (chart.symm 0) (qNH lam) 1 = qNH lam :=
    (radial_ends hD hL hxR hzNR).2
  have hend2N0 : SH.radialC chart Φ (qNH lam) (qNH (3 * lam)) 0 = qNH lam :=
    (radial_ends hD hL hzNR hyNR).1
  have hjoinN : SH.radialC chart Φ (chart.symm 0) (qNH lam) 1
      = shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam))) 1 := by
    rw [hend1N, shift_apply, show (1 : ℝ) - 1 = 0 by norm_num, hend2N0]
  -- Q and rho values
  have hQ1T : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH lam) = -lam ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH lam)) (logVec chart Φ (chart.symm 0) (qTH lam)) = _
    rw [hcx, metric_half, hl1T, hetaT]
  have hQ2T : SH.logQ chart chart_mem Φ (qTH lam) (qTH (3 * lam)) = -(2 * lam) ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (qTH lam))
      (logVec chart Φ (qTH lam) (qTH (3 * lam))) (logVec chart Φ (qTH lam) (qTH (3 * lam))) = _
    rw [hczT, metric_half, hl2T, hetaT2]
  have hQyT : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH (3 * lam)) = -(3 * lam) ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH (3 * lam)))
      (logVec chart Φ (chart.symm 0) (qTH (3 * lam))) = _
    rw [hcx, metric_half,
      show logVec chart Φ (chart.symm 0) (qTH (3 * lam)) = (3 * lam) • StrictC2.ev 0 from by
        show Φ (chart (chart.symm 0)) (chart (qTH (3 * lam))) = _
        rw [hcx, hcyT]
        exact log_half hA (hny.trans_lt (lt_min (by linarith) (by linarith))),
      hetaY]
  have hQyN : SH.logQ chart chart_mem Φ (chart.symm 0) (qNH (3 * lam)) = 0 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH (3 * lam)))
      (logVec chart Φ (chart.symm 0) (qNH (3 * lam))) = 0
    rw [hcx, metric_half,
      show logVec chart Φ (chart.symm 0) (qNH (3 * lam))
        = (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) from by
        show Φ (chart (chart.symm 0)) (chart (qNH (3 * lam))) = _
        rw [hcx, hcyN]
        exact log_half hA (hnyN.trans_lt (lt_min (by linarith) (by linarith))),
      hetaYN]
  have hρ1T : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH lam) = lam := by
    rw [logRho, hQ1T, show -(-lam ^ 2) = lam ^ 2 by ring]; exact Real.sqrt_sq hlam.le
  have hρ2T : SH.logRho chart chart_mem Φ (qTH lam) (qTH (3 * lam)) = 2 * lam := by
    rw [logRho, hQ2T, show -(-(2 * lam) ^ 2) = (2 * lam) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hρyT : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH (3 * lam)) = 3 * lam := by
    rw [logRho, hQyT, show -(-(3 * lam) ^ 2) = (3 * lam) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hρyN : SH.logRho chart chart_mem Φ (chart.symm 0) (qNH (3 * lam)) = 0 := by
    rw [logRho, hQyN]; simp
  -- proper times
  obtain ⟨-, -, -, -, -, hsumT⟩ :=
    spliceProps SH (SH.radialC chart Φ (chart.symm 0) (qTH lam))
      (shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))) 0 1 2 (by norm_num) (by norm_num)
      hpc1 hpc2' hjoinT
  obtain ⟨-, -, -, -, -, hsumN⟩ :=
    spliceProps SH (SH.radialC chart Φ (chart.symm 0) (qNH lam))
      (shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))) 0 1 2 (by norm_num) (by norm_num)
      hpc3 hpc4' hjoinN
  have hptT : SH.properTimeC2
      (splice (SH.radialC chart Φ (chart.symm 0) (qTH lam))
        (shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))) 1) 0 2 = 3 * lam := by
    rw [hsumT]
    have hb : SH.properTimeC2 (shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))) 1 2
        = SH.properTimeC2 (SH.radialC chart Φ (qTH lam) (qTH (3 * lam))) 0 1 := by
      have := properTime_shift (S := SH) (r := SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))
        (a := 0) (b := 1)
      simpa [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using this

    rw [hb, radial_properTime hD hκ hL hR hG hxR hzTR,
      radial_properTime hD hκ hL hR hG hzTR hyTR, hρ1T, hρ2T]
    ring
  have hptN : SH.properTimeC2
      (splice (SH.radialC chart Φ (chart.symm 0) (qNH lam))
        (shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))) 1) 0 2 = 0 := by
    rw [hsumN]
    have hb : SH.properTimeC2 (shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))) 1 2
        = SH.properTimeC2 (SH.radialC chart Φ (qNH lam) (qNH (3 * lam))) 0 1 := by
      have := properTime_shift (S := SH) (r := SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))
        (a := 0) (b := 1)
      simpa [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using this

    have hQ1N : SH.logQ chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 := by
      show (SH.metric chart chart_mem).g (chart (chart.symm 0))
        (logVec chart Φ (chart.symm 0) (qNH lam)) (logVec chart Φ (chart.symm 0) (qNH lam)) = 0
      rw [hcx, metric_half, hl1N, hetaN]
    have hQ2N : SH.logQ chart chart_mem Φ (qNH lam) (qNH (3 * lam)) = 0 := by
      show (SH.metric chart chart_mem).g (chart (qNH lam))
        (logVec chart Φ (qNH lam) (qNH (3 * lam))) (logVec chart Φ (qNH lam) (qNH (3 * lam))) = 0
      rw [hczN, metric_half, hl2N, hetaN2]
    have hρ1N : SH.logRho chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 := by
      rw [logRho, hQ1N]; simp
    have hρ2N : SH.logRho chart chart_mem Φ (qNH lam) (qNH (3 * lam)) = 0 := by
      rw [logRho, hQ2N]; simp
    rw [hb, radial_properTime hD hκ hL hR hG hxR hzNR,
      radial_properTime hD hκ hL hR hG hzNR hyNR, hρ1N, hρ2N]
    ring
  -- the log vector of x → yN is future null
  have hRel0 : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH (3 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qNH (3 * lam)))
    rw [hcx,
      show logVec chart Φ (chart.symm 0) (qNH (3 * lam))
        = (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) from by
        show Φ (chart (chart.symm 0)) (chart (qNH (3 * lam))) = _
        rw [hcx, hcyN]
        exact log_half hA (hnyN.trans_lt (lt_min (by linarith) (by linarith))),
      coneC0]
    refine ⟨by rw [metric_half, hetaYN],
      by rw [metric_half, timeField_half, Minkowski.eta_apply]; simp [StrictC2.ev]; linarith⟩
  have hNotRelT : ¬ SH.logRelT chart chart_mem Φ (chart.symm 0) (qNH (3 * lam)) := by
    intro h
    have h1 := h.1
    rw [hcx,
      show logVec chart Φ (chart.symm 0) (qNH (3 * lam))
        = (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) from by
        show Φ (chart (chart.symm 0)) (chart (qNH (3 * lam))) = _
        rw [hcx, hcyN]
        exact log_half hA (hnyN.trans_lt (lt_min (by linarith) (by linarith))),
      metric_half, hetaYN] at h1
    linarith
  -- the log readings needed for the velocity lemmas
  have hPhi0T : (Φ (0 : StrictC2.E4) (lam • StrictC2.ev 0)) 1 = 0 := by
    rw [log_half hA (hnz.trans_lt (lt_min hlro hlhalf))]
    simp [StrictC2.ev]
  have hPhi0N : (Φ (0 : StrictC2.E4) (lam • (StrictC2.ev 0 + StrictC2.ev 2))) 1 = 0 := by
    rw [log_half hA (hnzN.trans_lt (lt_min hlro hlhalf))]
    simp [StrictC2.ev]
  have hPhiT : (Φ (lam • StrictC2.ev 0) ((3 * lam) • StrictC2.ev 0)) 1 = 0 := by
    rw [log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev]) (hnz.trans_lt hlro)
      (hny.trans_lt (by linarith)) (hnd.trans_lt (by linarith : 2 * lam < ρ))]
    simp [StrictC2.ev]
  have hPhiN : (Φ (lam • (StrictC2.ev 0 + StrictC2.ev 2))
      ((3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))) 1 = 0 := by
    rw [log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev]) (hnzN.trans_lt hlro)
      (hnyN.trans_lt (by linarith)) (hndN.trans_lt (by linarith : 2 * lam < ρ))]
    simp [StrictC2.ev]
  -- velocities
  have hvelT1 : vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qTH lam)) 1
      = lam • StrictC2.ev 0 := by
    rw [vel_radial_chart (x := chart.symm 0) (y := qTH lam) (p := 0) (q := lam • StrictC2.ev 0)
      (t := 1) chart_zero_h hczT (by norm_num) (by simp [StrictC2.ev]) hPhi0T
      ⟨by norm_num, by norm_num⟩]
    exact log_half hA (hnz.trans_lt (lt_min hlro hlhalf))
  have hvelT2 : vel (E := StrictC2.E4) (shift (SH.radialC chart Φ (qTH lam) (qTH (3 * lam)))) 1
      = (2 * lam) • StrictC2.ev 0 := by
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    rw [vel_radial_chart (x := qTH lam) (y := qTH (3 * lam)) (p := lam • StrictC2.ev 0)
      (q := (3 * lam) • StrictC2.ev 0) hczT hcyT (by simp [StrictC2.ev]) (by simp [StrictC2.ev])
      hPhiT ⟨by norm_num, by norm_num⟩]
    rw [log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev]) (hnz.trans_lt hlro)
      (hny.trans_lt (by linarith)) (hnd.trans_lt (by linarith : 2 * lam < ρ))]
    module
  have hvelN1 : vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 1
      = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    rw [vel_radial_chart (x := chart.symm 0) (y := qNH lam) (p := 0)
      (q := lam • (StrictC2.ev 0 + StrictC2.ev 2)) chart_zero_h hczN (by norm_num)
      (by simp [StrictC2.ev]) hPhi0N ⟨by norm_num, by norm_num⟩]
    exact log_half hA (hnzN.trans_lt (lt_min hlro hlhalf))
  have hvelN2 : vel (E := StrictC2.E4) (shift (SH.radialC chart Φ (qNH lam) (qNH (3 * lam)))) 1
      = (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) := by
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    rw [vel_radial_chart (x := qNH lam) (y := qNH (3 * lam))
      (p := lam • (StrictC2.ev 0 + StrictC2.ev 2)) (q := (3 * lam) • (StrictC2.ev 0 + StrictC2.ev 2))
      hczN hcyN (by simp [StrictC2.ev]) (by simp [StrictC2.ev]) hPhiN
      ⟨by norm_num, by norm_num⟩]
    rw [log_flat hA (by simp [StrictC2.ev]) (by simp [StrictC2.ev]) (hnzN.trans_lt hlro)
      (hnyN.trans_lt (by linarith)) (hndN.trans_lt (by linarith : 2 * lam < ρ))]
    module


  exact ⟨hl1T, hl2T, hvelT2, hvelT1, by rw [hvelT2, hvelT1, smul_smul],
    hρ1T, hρ2T, hρyT, by rw [hptT, hρyT],
    hl1N, hl2N, by rw [hvelN2, hvelN1, smul_smul],
    hQyN, hρyN, hptN, hRel0, hNotRelT⟩

end HalfSpace

end SingularityLab.Geometry
