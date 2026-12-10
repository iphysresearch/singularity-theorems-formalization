import SingularityLab.Geometry.SG28CtlHalf
import SingularityLab.Geometry.C2RadialCtlHalf

/-!
# SG-28 §7.1: the SH timelike corner positive control, consuming the §4 root

The frozen SG-27 corner pieces `σ₀(t) = t(e₀+e₂/2)` on `[0,λ/2]` and
`σ₁(t) = te₀ + ((λ−t)/2)e₂` on `[λ/2,λ]` meet at the same point with the actual velocities
`e₀+e₂/2` and `e₀−e₂/2`, which are not positive multiples.  The §4 root `CornerStrictProps` on the
frozen SG-27 data gives the actual spliced length strictly below `rho_x(y) = λ`, `RelT(x,y)` and
the actual radial as a strictly longer future timelike competitor.  The old numerical values
`√3·λ/2` and `λ` are read off the same data as checks.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  LorentzSpacetimeC2 SG26Spec SG27Spec SG28Spec

/-- The corner reading of the first piece. -/
theorem chart_sigH0 (t : ℝ) :
    chart (sigH0 t) = t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2) := by
  show chart (chart.symm (t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2))) = _
  exact chart_symm_chart_h (by simp [StrictC2.ev])

/-- The corner reading of the second piece. -/
theorem chart_sigH1 (lam t : ℝ) :
    chart (sigH1 lam t) = t • StrictC2.ev 0 + ((lam - t) / 2) • StrictC2.ev 2 := by
  show chart (chart.symm (t • StrictC2.ev 0 + ((lam - t) / 2) • StrictC2.ev 2)) = _
  exact chart_symm_chart_h (by simp [StrictC2.ev])

theorem controlSHTimelikeCorner : SG28Spec.ControlSHTimelikeCorner := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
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
  have hlhalf : lam < 1 / 2 := by linarith
  set w0 : StrictC2.E4 := StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2 with hw0
  set w1 : StrictC2.E4 := StrictC2.ev 0 - (1 / 2 : ℝ) • StrictC2.ev 2 with hw1
  set c1 : StrictC2.E4 := (lam / 2) • StrictC2.ev 2 with hc1
  have hw0_1 : w0 1 = 0 := by simp [hw0, StrictC2.ev]
  have hw1_1 : w1 1 = 0 := by simp [hw1, StrictC2.ev]
  have hc1_1 : c1 1 = 0 := by simp [hc1, StrictC2.ev]
  have h00 : (0 : StrictC2.E4) 1 = 0 := rfl
  have hP0 : SH.TLPiece sigH0 0 (lam / 2) := by
    rw [sigH0_eq]
    exact line_tlPiece 0 w0 h00 hw0_1 (by rw [eta_w0]; norm_num)
      (by rw [Minkowski.eta_apply]; simp [w0, StrictC2.ev]) (by linarith)
  have hP1 : SH.TLPiece (sigH1 lam) (lam / 2) lam := by
    rw [sigH1_eq]
    exact line_tlPiece c1 w1 hc1_1 hw1_1 (by rw [eta_w1]; norm_num)
      (by rw [Minkowski.eta_apply]; simp [w1, StrictC2.ev]) (by linarith)
  have hjunc : sigH0 (lam / 2) = sigH1 lam (lam / 2) := by
    simp only [sigH0, sigH1]; congr 1; module
  have hs0 : sigH0 0 = chart.symm 0 := by
    simp only [sigH0, zero_smul]
  have hs1 : sigH1 lam lam = qTH lam := by
    simp only [sigH1, qTH, sub_self, zero_div, zero_smul, add_zero]

  -- membership
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hyn : ‖(lam • StrictC2.ev 0 : StrictC2.E4)‖ ≤ lam := norm_smul_ev0_le hlam.le
  have hyU : qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    show chart.symm (lam • StrictC2.ev 0) ∈ chartBallSet chart (chart (chart.symm 0)) ri
    exact mem_ballSet (by simp [StrictC2.ev]) (hyn.trans_lt hlri)
  have hR0 : ∀ t ∈ Icc (0 : ℝ) (lam / 2),
      sigH0 t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    have hsig : sigH0 t = chart.symm (t • StrictC2.ev 0 + (t / 2) • StrictC2.ev 2) := by
      show chart.symm (t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2)) = _
      congr 1
      module
    rw [hsig]
    refine mem_ballSet_comb (by linarith) ?_ ?_ hlro
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hR1 : ∀ t ∈ Icc (lam / 2) lam,
      sigH1 lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    rw [show sigH1 lam t
        = chart.symm (t • StrictC2.ev 0 + ((lam - t) / 2) • StrictC2.ev 2) from rfl]
    refine mem_ballSet_comb hlam.le ?_ ?_ hlro
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  -- distinctness of the ends from the join
  have hxne : sigH0 0 ≠ sigH0 (lam / 2) := by
    intro h
    have h1 : chart (sigH0 0) = chart (sigH0 (lam / 2)) := congrArg chart h
    rw [chart_sigH0, chart_sigH0] at h1
    have h2 := congrFun h1 2
    simp [StrictC2.ev] at h2
    linarith
  have hyne : sigH1 lam (lam / 2) ≠ sigH1 lam lam := by
    intro h
    have h1 : chart (sigH1 lam (lam / 2)) = chart (sigH1 lam lam) := congrArg chart h
    rw [chart_sigH1, chart_sigH1] at h1
    have h2 := congrFun h1 0
    simp [StrictC2.ev] at h2
    linarith



  -- velocities at the join
  have hvel0 : vel (E := StrictC2.E4) sigH0 (lam / 2) = w0 := by
    have h := vel_of_chart (σ := sigH0) (c := fun r : ℝ => r • w0)
      (fun r => by rw [chart_sigH0, hw0]) (t := lam / 2)
      ((hasDerivAt_id (lam / 2)).smul_const w0)
    simpa using h
  have hvel1 : vel (E := StrictC2.E4) (sigH1 lam) (lam / 2) = w1 := by
    have h := vel_of_chart (σ := sigH1 lam) (c := fun r : ℝ => c1 + r • w1)
      (fun r => by
        rw [chart_sigH1, hc1, hw1]
        module)
      (t := lam / 2) (((hasDerivAt_id (lam / 2)).smul_const w1).const_add c1)
    simpa using h


  have hnotprop : ∀ c : ℝ, 0 < c →
      vel (E := StrictC2.E4) (sigH1 lam) (lam / 2) ≠
        c • vel (E := StrictC2.E4) sigH0 (lam / 2) := by
    intro c hc h
    rw [hvel1, hvel0] at h
    have h2 := congrFun h 2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp [hw0, hw1, StrictC2.ev] at h2
    linarith
  -- the §4 root
  have hstrict := cornerStrictProps (S := SH) (e := chart) (he := chart_mem) (p := chart.symm 0)
    (ρ := ρ) (κ := κ) (ro := ro) (ri := ri) (Φ := Φ) hA.1 hA.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2 sigH0 (sigH1 lam) 0 (lam / 2) lam (by linarith) (by linarith)
    hP0.cc hP1.cc hjunc hR0 hR1 (by rw [hs0]; exact hxU) (by rw [hs1]; exact hyU)
    hxne hyne hnotprop

  rw [hs0, hs1] at hstrict
  -- the actual radial values
  have hcQ : chart (qTH lam) = lam • StrictC2.ev 0 := by
    show chart (chart.symm (lam • StrictC2.ev 0)) = _
    exact chart_symm_chart_h (by simp [StrictC2.ev])
  have hyw : logVec chart Φ (chart.symm 0) (qTH lam) = lam • StrictC2.ev 0 := by
    show Φ (chart (chart.symm 0)) (chart (qTH lam)) = _
    rw [chart_zero_h, hcQ]
    exact log_half hA (hyn.trans_lt (lt_min hlro hlhalf))
  have heta : Minkowski.eta (lam • StrictC2.ev 0) (lam • StrictC2.ev 0) = -lam ^ 2 := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
    ring
  have hQ : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH lam) = -lam ^ 2 := by
    show (SH.metric chart chart_mem).g (chart (chart.symm 0))
      (logVec chart Φ (chart.symm 0) (qTH lam)) (logVec chart Φ (chart.symm 0) (qTH lam)) = _
    rw [chart_zero_h, metric_half, hyw, heta]
  have hρ : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH lam) = lam := by
    rw [logRho, hQ, show -(-lam ^ 2) = lam ^ 2 by ring]
    exact Real.sqrt_sq hlam.le
  have hpt0 : SH.properTimeC2 sigH0 0 (lam / 2) = (lam / 2) * (Real.sqrt 3 / 2) := by
    rw [sigH0_eq, line_properTime 0 w0 h00 hw0_1, eta_w0]
    rw [show -(-3 / 4 : ℝ) = 3 / 4 by norm_num, sqrt_three_quarters]; ring
  have hpt1 : SH.properTimeC2 (sigH1 lam) (lam / 2) lam = (lam / 2) * (Real.sqrt 3 / 2) := by
    rw [sigH1_eq, line_properTime c1 w1 hc1_1 hw1_1, eta_w1]
    rw [show -(-3 / 4 : ℝ) = 3 / 4 by norm_num, sqrt_three_quarters]; ring
  have hCH : cornerH lam = splice sigH0 (sigH1 lam) (lam / 2) := rfl
  refine ⟨hxU, hyU, hP0.cc, hP1.cc, hjunc, hR0, hR1, hxne, hyne, hnotprop, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hCH]; exact hstrict.1
  · rw [hCH]; exact hstrict.2.1
  · rw [hCH, hstrict.2.1, hpt0, hpt1]; ring
  · rw [hCH]; exact hstrict.2.2.1
  · exact hstrict.2.2.2.1
  · exact hstrict.2.2.2.2.1
  · rw [hstrict.2.2.2.2.2.1, hρ]

end HalfSpace

end SingularityLab.Geometry
