import SingularityLab.Geometry.C2CausalMain
import SingularityLab.Geometry.SG27CtlSpec
import SingularityLab.Geometry.C2ExpCtlHalf

/-!
# SG-27 M2a: controls in the actual flat half-space `SH` (contract §7.1–§7.2)

The general main block is invoked on `SH`, `chart`, `p = chart.symm 0` (`localComparisonAt_exists`);
every control below is read off the same returned data `ρ, κ, ro, ri, Φ`.  The only model facts
used are the frozen SG-26 control `controlHalfExp` (`expRead chart 0 v = v` for small `v`), the flat
metric `η` and the time field `e₀`.

* `tlPiece_of_chart` (general): an actual future timelike piece from `C¹` and the actual timelike
  cone in any atlas chart (chart dictionary).
* `controlHalfCorner`: two-piece corner competitor, `L = (√3/2) λ < λ = rho`, the bound being the
  general radial upper bound.
* `controlHalfBoundary`: null / spacelike / past points and the non-differentiability of `rho`
  at the null boundary (`rho² = 2λs + s²` for small `s ≥ 0`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- An actual future timelike piece from `C¹` and the actual timelike cone in one atlas chart. -/
theorem tlPiece_of_chart {σ : ℝ → X} {a b : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hab : a < b)
    (h : ∀ t ∈ Icc a b, σ t ∈ e.source ∧ ContinuousAt σ t ∧
      ContDiffAt ℝ 1 (fun r => e (σ r)) t ∧
      S.coneT e he (e (σ t)) (deriv (fun r => e (σ r)) t)) : S.TLPiece σ a b := by
  refine ⟨hab, fun t ht => ?_⟩
  obtain ⟨hsrc, hc, hcd, hT⟩ := h t ht
  have hd := curveDiffAt_of_c1 he hsrc hc hcd
  have hg := S.gA_vel_chart hd he hsrc
  have hgA : S.gA σ (vel σ) (vel σ) t < 0 := by rw [hg]; exact hT.1
  have hv0 : vel (E := E) σ t ≠ 0 := fun h0 => by simp [gA, h0] at hgA
  refine ⟨hc, contDiffAt_pref_of_chart hc he hsrc hcd, hgA, ?_⟩
  refine (S.isFutureVecC2_iff_chart hgA.le hv0 he hsrc).2 ?_
  have hder := deriv_chart hd he hsrc
  have h2 := hT.2
  rw [hder] at h2
  exact h2

end LorentzSpacetimeC2

namespace HalfSpace

open LorentzSpacetimeC2

theorem chart_symm_chart_h {y : StrictC2.E4} (hy : y 1 < 1) : chart (chart.symm y) = y :=
  chart.right_inv (by rw [chart_target]; exact hy)

theorem chart_zero_h : chart (chart.symm 0) = 0 := chart_symm_chart_h (by simp)

theorem norm_E4_lt {v : StrictC2.E4} {r : ℝ} (hr : 0 < r) (h0 : |v 0| < r) (h1 : |v 1| < r)
    (h2 : |v 2| < r) (h3 : |v 3| < r) : ‖v‖ < r := by
  rw [pi_norm_lt_iff hr]; intro i; rw [Real.norm_eq_abs]
  fin_cases i
  exacts [h0, h1, h2, h3]

theorem expRead_small {v : StrictC2.E4} (hv : ‖v‖ < 1 / 2) : SH.expRead chart 0 v = v := by
  have h := (controlHalfExp.1 0 v (-1) 2 (by norm_num) (by norm_num) (fun t ht => by
    show (0 + t • v) 1 < 1
    have h1 : |v 1| ≤ ‖v‖ := by have := norm_le_pi_norm v 1; rwa [Real.norm_eq_abs] at this
    have ht2 : |t| < 2 := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
    simp only [zero_add, Pi.smul_apply, smul_eq_mul]
    calc t * v 1 ≤ |t * v 1| := le_abs_self _
      _ = |t| * |v 1| := abs_mul _ _
      _ ≤ |t| * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < 1 := by linarith)).2.2
  simpa using h

theorem mem_ballSet {y : StrictC2.E4} {r : ℝ} (hy1 : y 1 < 1) (hy : ‖y‖ < r) :
    chart.symm y ∈ chartBallSet chart (chart (chart.symm 0)) r := by
  refine ⟨by rw [chart_source]; trivial, ?_⟩
  show chart (chart.symm y) ∈ Metric.ball (chart (chart.symm 0)) r
  rw [chart_symm_chart_h hy1, chart_zero_h, mem_ball_zero_iff]; exact hy

theorem logVec_half {Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4} {y : StrictC2.E4}
    (hy1 : y 1 < 1) : logVec chart Φ (chart.symm 0) (chart.symm y) = Φ 0 y := by
  show Φ (chart (chart.symm 0)) (chart (chart.symm y)) = Φ 0 y
  rw [chart_zero_h, chart_symm_chart_h hy1]

theorem log_half {ρ κ ro ri : ℝ} {Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4}
    (hA : LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ) {y : StrictC2.E4}
    (hy : ‖y‖ < min ro (1 / 2)) : Φ 0 y = y := by
  obtain ⟨hρ, -, hri, hriro, hroρ, -, -, hL, -⟩ := hA.1
  rw [chart_zero_h] at hL
  have hy0 : ‖y‖ < ro := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : ‖y‖ < 1 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hro : 0 < ro := hri.trans_le hriro
  have := hL.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hro) y
    (mem_ball_zero_iff.2 (hy0.trans_le hroρ)) (by rw [expRead_small hy2, mem_ball_zero_iff]; exact hy0)
  rwa [expRead_small hy2] at this

theorem metric_half (y : StrictC2.E4) : (SH.metric chart chart_mem).g y = Minkowski.eta := rfl

theorem timeField_half (y : StrictC2.E4) : SH.timeField chart chart_mem y = StrictC2.ev 0 := rfl

/-! ### Affine lines in `SH` -/

theorem line_chart (c w : StrictC2.E4) (hc : c 1 = 0) (hw : w 1 = 0) (s : ℝ) :
    chart (chart.symm (c + s • w)) = c + s • w :=
  chart_symm_chart_h (by simp [hc, hw])

theorem line_data (c w : StrictC2.E4) (hc : c 1 = 0) (hw : w 1 = 0) (t : ℝ) :
    chart.symm (c + t • w) ∈ chart.source ∧ ContinuousAt (fun s => chart.symm (c + s • w)) t ∧
      ContDiffAt ℝ 1 (fun r => chart (chart.symm (c + r • w))) t ∧
      deriv (fun r => chart (chart.symm (c + r • w))) t = w := by
  have hfun : (fun r => chart (chart.symm (c + r • w))) = fun r => c + r • w :=
    funext (line_chart c w hc hw)
  refine ⟨by rw [chart_source]; trivial, ?_, ?_, ?_⟩
  · exact (chart.continuousAt_symm (by rw [chart_target]; show (c + t • w) 1 < 1; simp [hc, hw])).comp
      (f := fun s => c + s • w) (by fun_prop)
  · rw [hfun]; exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  · rw [hfun]; simpa using (((hasDerivAt_id t).smul_const w).const_add c).deriv

theorem line_tlPiece (c w : StrictC2.E4) (hc : c 1 = 0) (hw : w 1 = 0)
    (hww : Minkowski.eta w w < 0) (hTw : Minkowski.eta (StrictC2.ev 0) w < 0) {a b : ℝ}
    (hab : a < b) : SH.TLPiece (fun s => chart.symm (c + s • w)) a b := by
  refine tlPiece_of_chart chart_mem hab fun t _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := line_data c w hc hw t
  exact ⟨h1, h2, h3, by rw [h4]; exact ⟨hww, hTw⟩⟩

theorem line_gA (c w : StrictC2.E4) (hc : c 1 = 0) (hw : w 1 = 0) (t : ℝ) :
    SH.gA (fun s => chart.symm (c + s • w)) (vel (fun s => chart.symm (c + s • w)))
      (vel (fun s => chart.symm (c + s • w))) t = Minkowski.eta w w := by
  obtain ⟨h1, h2, h3, h4⟩ := line_data c w hc hw t
  rw [SH.gA_vel_chart (curveDiffAt_of_c1 chart_mem h1 h2 h3) chart_mem h1, h4]
  rfl

theorem line_properTime (c w : StrictC2.E4) (hc : c 1 = 0) (hw : w 1 = 0) (a b : ℝ) :
    SH.properTimeC2 (fun s => chart.symm (c + s • w)) a b =
      (b - a) * Real.sqrt (-(Minkowski.eta w w)) := by
  unfold properTimeC2
  rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (-(Minkowski.eta w w)))
    (fun t _ => by simp only; rw [line_gA c w hc hw t])]
  simp

/-! ### The control objects -/

theorem sigH0_eq : sigH0 = fun t => chart.symm (0 + t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2)) := by
  funext t; simp [sigH0]

theorem sigH1_eq (lam : ℝ) : sigH1 lam = fun t => chart.symm ((lam / 2) • StrictC2.ev 2 +
    t • (StrictC2.ev 0 - (1 / 2 : ℝ) • StrictC2.ev 2)) := by
  funext t; simp only [sigH1]; congr 1; ext i; fin_cases i <;> simp [StrictC2.ev]
  ring

theorem eta_w0 : Minkowski.eta (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2)
    (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2) = -3 / 4 := by
  rw [Minkowski.eta_apply]; simp [StrictC2.ev]; norm_num

theorem eta_w1 : Minkowski.eta (StrictC2.ev 0 - (1 / 2 : ℝ) • StrictC2.ev 2)
    (StrictC2.ev 0 - (1 / 2 : ℝ) • StrictC2.ev 2) = -3 / 4 := by
  rw [Minkowski.eta_apply]; simp [StrictC2.ev]; norm_num

theorem sqrt_three_quarters : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem sqrt_three_lt : Real.sqrt 3 < 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem norm_comb_le {a b B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖a • StrictC2.ev 0 + b • StrictC2.ev 2‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg hB]; intro i; rw [Real.norm_eq_abs]
  fin_cases i <;> simp [StrictC2.ev] <;> assumption

theorem comb_one (a b : ℝ) : (a • StrictC2.ev 0 + b • StrictC2.ev 2 : StrictC2.E4) 1 = 0 := by
  simp [StrictC2.ev]

theorem mem_ballSet_comb {a b B r : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hBr : B < r) :
    chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2) ∈ chartBallSet chart (chart (chart.symm 0)) r :=
  mem_ballSet (by rw [comb_one]; norm_num) ((norm_comb_le hB ha hb).trans_lt hBr)

/-- **§7.1** corner competitor on the same general data. -/
theorem controlHalfCorner : ControlHalfCorner := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  set ε := min (ri / 2) (1 / 4) with hε_def
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  refine ⟨ρ, κ, ro, ri, Φ, ε, hA, hε, fun lam hlam hlamε => ?_⟩
  have hl1 : lam < ri / 2 := lt_of_lt_of_le hlamε (min_le_left _ _)
  have hl2 : lam < 1 / 4 := lt_of_lt_of_le hlamε (min_le_right _ _)
  have hlro : lam < ro := by linarith
  set w0 : StrictC2.E4 := StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2 with hw0_def
  set w1 : StrictC2.E4 := StrictC2.ev 0 - (1 / 2 : ℝ) • StrictC2.ev 2 with hw1_def
  set c1 : StrictC2.E4 := (lam / 2) • StrictC2.ev 2 with hc1_def
  have hw0_1 : w0 1 = 0 := by simp [w0, StrictC2.ev]
  have hw1_1 : w1 1 = 0 := by simp [w1, StrictC2.ev]
  have hc1_1 : c1 1 = 0 := by simp [c1, StrictC2.ev]
  have h00 : (0 : StrictC2.E4) 1 = 0 := rfl
  have hqv1 : (lam • StrictC2.ev 0 : StrictC2.E4) 1 < 1 := by simp [StrictC2.ev]
  have hqv : (lam • StrictC2.ev 0 : StrictC2.E4) = lam • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 2 := by
    simp
  have hqn' : ‖(lam • StrictC2.ev 0 : StrictC2.E4)‖ ≤ lam := by
    rw [hqv]; exact norm_comb_le hlam.le (by rw [abs_of_pos hlam]) (by simp [hlam.le])
  have hqn : ‖(lam • StrictC2.ev 0 : StrictC2.E4)‖ < min ri (1 / 2) :=
    hqn'.trans_lt (lt_min (by linarith) (by linarith))
  have hqU : qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet hqv1 (lt_of_lt_of_le hqn (min_le_left _ _))
  have hpU : chart.symm 0 ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by simp) (by simpa using hri)
  have hlog : logVec chart Φ (chart.symm 0) (qTH lam) = lam • StrictC2.ev 0 := by
    rw [qTH, logVec_half hqv1]
    exact log_half hA (lt_of_lt_of_le hqn (min_le_min hriro le_rfl))
  have hRelT : SH.logRelT chart chart_mem Φ (chart.symm 0) (qTH lam) := by
    show SH.coneT chart chart_mem (chart (chart.symm 0)) (logVec chart Φ (chart.symm 0) (qTH lam))
    rw [hlog]
    refine ⟨?_, ?_⟩ <;> simp only [metric_half, timeField_half] <;> rw [Minkowski.eta_apply] <;>
      simp [StrictC2.ev] <;> nlinarith
  have hQ : SH.logQ chart chart_mem Φ (chart.symm 0) (qTH lam) = -lam ^ 2 := by
    show (SH.metric chart chart_mem).g _ (logVec chart Φ (chart.symm 0) (qTH lam))
      (logVec chart Φ (chart.symm 0) (qTH lam)) = _
    rw [hlog, metric_half, Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hrho : SH.logRho chart chart_mem Φ (chart.symm 0) (qTH lam) = lam := by
    rw [logRho, hQ, neg_neg, Real.sqrt_sq hlam.le]
  have hRM := hA.2.2.2.2.2.2.2.2 _ hpU _ hqU hRelT.c0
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
  have heq0 : EqOn (cornerH lam) sigH0 (Icc 0 (lam / 2)) := fun t ht => by
    simp [cornerH, ht.2]
  have heq1 : EqOn (cornerH lam) (sigH1 lam) (Icc (lam / 2) lam) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [cornerH, hjunc]
    · simp [cornerH, not_le.2 h]
  have hPW : SH.IsPWFutureTimelikeC2 (cornerH lam) 0 lam :=
    PWC2.trans (PWC2.piece _ hP0 heq0) (PWC2.piece _ hP1 heq1)
  have hc0 : cornerH lam 0 = chart.symm 0 := by
    simp [cornerH, show (0 : ℝ) ≤ lam / 2 by linarith, sigH0]
  have hcl : cornerH lam lam = qTH lam := by
    have : ¬ lam ≤ lam / 2 := by linarith
    simp only [cornerH, this, if_false, sigH1, qTH, sub_self, zero_div, zero_smul, add_zero]
  have hcR : ∀ t ∈ Icc 0 lam, cornerH lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro := by
    intro t ht
    by_cases htl : t ≤ lam / 2
    · rw [show cornerH lam t = sigH0 t by simp [cornerH, htl], sigH0,
        show t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2) =
          t • StrictC2.ev 0 + (t / 2) • StrictC2.ev 2 by module]
      exact mem_ballSet_comb hlam.le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) hlro
    · rw [show cornerH lam t = sigH1 lam t by simp [cornerH, htl], sigH1]
      exact mem_ballSet_comb hlam.le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) hlro
  have hpt0 : SH.properTimeC2 sigH0 0 (lam / 2) = (lam / 2) * (Real.sqrt 3 / 2) := by
    rw [sigH0_eq, line_properTime 0 w0 h00 hw0_1, eta_w0]
    rw [show -(-3 / 4 : ℝ) = 3 / 4 by norm_num, sqrt_three_quarters]; ring
  have hpt1 : SH.properTimeC2 (sigH1 lam) (lam / 2) lam = (lam / 2) * (Real.sqrt 3 / 2) := by
    rw [sigH1_eq, line_properTime c1 w1 hc1_1 hw1_1, eta_w1]
    rw [show -(-3 / 4 : ℝ) = 3 / 4 by norm_num, sqrt_three_quarters]; ring
  have hptc : SH.properTimeC2 (cornerH lam) 0 lam = Real.sqrt 3 / 2 * lam := by
    rw [pw_properTime_add (b := lam / 2) (PWC2.piece _ hP0.cc heq0) (PWC2.piece _ hP1.cc heq1),
      properTime_congr_piece (by linarith) heq0, properTime_congr_piece (by linarith) heq1,
      hpt0, hpt1]; ring
  have hbound := hRM.2.2.2.2.2.2.2 (cornerH lam) 0 lam (pw_timelike_causal hPW) hcR hc0 hcl
  refine ⟨hqU, hlog, hRelT, hrho, hRM.2.2.2.2.2.1 hRelT, by rw [hRM.2.2.2.1, hrho], hP0, hP1,
    hjunc, heq0, heq1, hPW, hc0, hcl, hcR, ?_, fun t _ => ?_, fun t _ => ?_, hptc, hbound, ?_⟩
  · intro s hs hcon
    have hqR : qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hqU
    have hpR : chart.symm 0 ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hpU
    obtain ⟨-, -, -, hread, -⟩ := radial_basic hD hκ hL hR hpR hqR hs
    rw [hcon, hlog, chart_zero_h] at hread
    have hsv : s • (lam • StrictC2.ev 0 : StrictC2.E4) =
        (s * lam) • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 2 := by
      rw [smul_smul]; simp
    have hsm : ‖s • (lam • StrictC2.ev 0 : StrictC2.E4)‖ < 1 / 2 := by
      rw [hsv]
      refine (norm_comb_le hlam.le ?_ (by simp [hlam.le])).trans_lt (by linarith)
      rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
    rw [expRead_small hsm, show cornerH lam (lam / 2) = sigH0 (lam / 2) by simp [cornerH],
      sigH0, chart_symm_chart_h (by simp [StrictC2.ev])] at hread
    have := congrFun hread 2
    simp [StrictC2.ev] at this
    linarith
  · rw [sigH0_eq, line_gA 0 w0 h00 hw0_1, eta_w0]
  · rw [sigH1_eq, line_gA c1 w1 hc1_1 hw1_1, eta_w1]
  · have := sqrt_three_lt; nlinarith

/-- **§7.2** null, spacelike and past boundaries and the non-differentiability of `rho` at the
null boundary, on the same general data. -/
theorem controlHalfBoundary : ControlHalfBoundary := by
  refine ⟨chart_zero_h, ?_⟩
  obtain ⟨ρ, κ, ro, ri, Φ, hA⟩ := localComparisonAt_exists SH chart chart_mem
    (p := chart.symm 0) (by rw [chart_source]; trivial)
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, -, -⟩ := hA.1
  have hro : 0 < ro := hri.trans_le hriro
  set ε := min (ri / 2) (1 / 4) with hε_def
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  refine ⟨ρ, κ, ro, ri, Φ, ε, hA, hε, fun lam hlam hlamε => ?_⟩
  have hl1 : lam < ri / 2 := lt_of_lt_of_le hlamε (min_le_left _ _)
  have hl2 : lam < 1 / 4 := lt_of_lt_of_le hlamε (min_le_right _ _)
  have hpU : chart.symm 0 ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by simp) (by simpa using hri)
  have hcomb : ∀ a b : ℝ, |a| ≤ 2 * lam → |b| ≤ 2 * lam →
      chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2) ∈
        chartBallSet chart (chart (chart.symm 0)) ri ∧
      logVec chart Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2)) =
        a • StrictC2.ev 0 + b • StrictC2.ev 2 := by
    intro a b ha hb
    have hn := norm_comb_le (by linarith) ha hb
    refine ⟨mem_ballSet_comb (by linarith) ha hb (by linarith), ?_⟩
    rw [logVec_half (by rw [comb_one]; norm_num)]
    exact log_half hA (hn.trans_lt (lt_min (by linarith [hriro]) (by linarith)))
  have hQc : ∀ a b : ℝ, |a| ≤ 2 * lam → |b| ≤ 2 * lam →
      SH.logQ chart chart_mem Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2)) =
        -a ^ 2 + b ^ 2 := by
    intro a b ha hb
    show (SH.metric chart chart_mem).g _
      (logVec chart Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2)))
      (logVec chart Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2))) = _
    rw [(hcomb a b ha hb).2, metric_half, Minkowski.eta_apply]; simp [StrictC2.ev]; ring
  have hrel : ∀ a b : ℝ, |a| ≤ 2 * lam → |b| ≤ 2 * lam →
      (SH.logRel0 chart chart_mem Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2)) ↔
        (-a ^ 2 + b ^ 2 ≤ 0 ∧ -a ≤ 0)) ∧
      (SH.logRelT chart chart_mem Φ (chart.symm 0) (chart.symm (a • StrictC2.ev 0 + b • StrictC2.ev 2)) ↔
        (-a ^ 2 + b ^ 2 < 0 ∧ -a < 0)) := by
    intro a b ha hb
    have hv := (hcomb a b ha hb).2
    have e1 : Minkowski.eta (a • StrictC2.ev 0 + b • StrictC2.ev 2)
        (a • StrictC2.ev 0 + b • StrictC2.ev 2) = -a ^ 2 + b ^ 2 := by
      rw [Minkowski.eta_apply]; simp [StrictC2.ev]; ring
    have e2 : Minkowski.eta (StrictC2.ev 0) (a • StrictC2.ev 0 + b • StrictC2.ev 2) = -a := by
      rw [Minkowski.eta_apply]; simp [StrictC2.ev]
    simp only [logRel0, logRelT, coneC0, coneT, hv, metric_half, timeField_half, e1, e2]
    exact ⟨trivial, trivial⟩
  have hconn := hA.2.2.2.2.2.2.2.1
  have hRMall := hA.2.2.2.2.2.2.2.2
  have hlam2 : |lam| ≤ 2 * lam := by rw [abs_of_pos hlam]; linarith
  have h02 : |(0 : ℝ)| ≤ 2 * lam := by simp; linarith
  have hmlam2 : |-lam| ≤ 2 * lam := by rw [abs_neg, abs_of_pos hlam]; linarith
  -- null point
  have hqN : qNH lam = chart.symm (lam • StrictC2.ev 0 + lam • StrictC2.ev 2) := by
    simp only [qNH, smul_add]
  have hNU := (hcomb lam lam hlam2 hlam2).1
  have hNv := (hcomb lam lam hlam2 hlam2).2
  have hNQ := hQc lam lam hlam2 hlam2
  have hN0 : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH lam) := by
    rw [hqN]; exact ((hrel lam lam hlam2 hlam2).1).2 ⟨by nlinarith, by linarith⟩
  have hNT : ¬ SH.logRelT chart chart_mem Φ (chart.symm 0) (qNH lam) := by
    rw [hqN]; intro h; have := (((hrel lam lam hlam2 hlam2).2).1 h).1; nlinarith
  have hNw0 : logVec chart Φ (chart.symm 0) (qNH lam) ≠ 0 := by
    rw [hqN, hNv]; intro h; have := congrFun h 0; simp [StrictC2.ev] at this; linarith
  rw [← hqN] at hNU hNv hNQ
  have hRMN := hRMall _ hpU _ hNU hN0
  have hNrho : SH.logRho chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 := by
    rw [logRho, hNQ]; norm_num
  -- spacelike point
  have hqS : qSH lam = chart.symm ((0 : ℝ) • StrictC2.ev 0 + lam • StrictC2.ev 2) := by
    simp [qSH]
  have hSU := (hcomb 0 lam h02 hlam2).1
  have hSQ := hQc 0 lam h02 hlam2
  have hS0 : ¬ SH.logRel0 chart chart_mem Φ (chart.symm 0) (qSH lam) := by
    rw [hqS]; intro h; have := (((hrel 0 lam h02 hlam2).1).1 h).1; nlinarith
  rw [← hqS] at hSU hSQ
  -- past point
  have hqP : qPH lam = chart.symm ((-lam) • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 2) := by
    simp [qPH]
  have hPU := (hcomb (-lam) 0 hmlam2 h02).1
  have hPQ := hQc (-lam) 0 hmlam2 h02
  have hP0 : ¬ SH.logRel0 chart chart_mem Φ (chart.symm 0) (qPH lam) := by
    rw [hqP]; intro h; have := (((hrel (-lam) 0 hmlam2 h02).1).1 h).2; linarith
  rw [← hqP] at hPU hPQ
  refine ⟨hNU, ?_, hNw0, by rw [hNQ]; ring, hN0, hNT, hRMN.2.2.2.2.1 hNw0, fun s hs => ?_,
    by rw [hRMN.2.2.2.1, hNrho], (hconn _ hpU _ hNU).2.1 hN0,
    fun h => hNT ((hconn _ hpU _ hNU).1.2 h), hSU, by rw [hSQ]; nlinarith, ?_, hS0,
    fun h => hS0 ((hconn _ hpU _ hSU).2.2 h), hPU, by rw [hPQ]; nlinarith, ?_, hP0,
    fun h => hP0 ((hconn _ hpU _ hPU).2.2 h), ?_, ?_, ?_, ?_⟩
  · rw [hNv, smul_add]
  · rw [radial_gA hD hκ hL hR hG (hUR hpU) (hUR hNU) hs, hNQ]; ring
  · rw [logRho, hSQ]; exact Real.sqrt_eq_zero'.2 (by nlinarith)
  · rw [logRho, hPQ, show -(-(-lam) ^ 2 + (0 : ℝ) ^ 2) = lam ^ 2 by ring, Real.sqrt_sq hlam.le]
  · refine ⟨lam, hlam, fun s hs => hUR ?_⟩
    exact (hcomb (lam + s) lam (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) hlam2).1
  · simp only [qBH, qNH, add_zero, smul_add]
  · show SH.logRho chart chart_mem Φ (chart.symm 0)
      (chart.symm ((lam + 0) • StrictC2.ev 0 + lam • StrictC2.ev 2)) = 0
    rw [logRho, hQc (lam + 0) lam (by rw [add_zero]; exact hlam2) hlam2]; norm_num
  · intro hdiff
    have hQs : ∀ s : ℝ, -lam < s → s < lam →
        SH.logQ chart chart_mem Φ (chart.symm 0) (qBH lam s) = -(lam + s) ^ 2 + lam ^ 2 := fun s h1 h2 =>
      hQc (lam + s) lam (by rw [abs_le]; constructor <;> linarith) hlam2
    have hf0 : SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam 0) = 0 := by
      rw [logRho, hQs 0 (by linarith) hlam]; norm_num
    have hg : HasDerivAt (fun s => SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam s) *
        SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam s)) 0 0 := by
      have h := hdiff.hasDerivAt.mul hdiff.hasDerivAt
      refine h.congr_deriv ?_
      simp [hf0]
    have hev : (fun s => s * (2 * lam + s)) =ᶠ[𝓝[Ici 0] 0]
        (fun s => SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam s) *
          SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam s)) := by
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Ioo_mem_nhds (by linarith : -lam < 0) hlam),
        self_mem_nhdsWithin] with s hs hs0
      rw [logRho, hQs s hs.2.1 hs.2.2, Real.mul_self_sqrt (by nlinarith [hs0.out])]; ring
    have h1 : HasDerivWithinAt (fun s => s * (2 * lam + s)) 0 (Ici 0) 0 :=
      hg.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [hf0])
    have h2 : HasDerivWithinAt (fun s => s * (2 * lam + s)) (2 * lam) (Ici 0) 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).const_add (2 * lam))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      ring
    have := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffOn_Ici 0 0 self_mem_Ici) h1 h2
    linarith

end HalfSpace

end SingularityLab.Geometry
