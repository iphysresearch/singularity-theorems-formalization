import SingularityLab.Geometry.C2CausalCtlHalf
import SingularityLab.Geometry.C2ExpCtlTwo

/-!
# SG-27 M2b: strict `C²` two-chart control (contract §7.3)

The general main block is invoked twice on the actual strict-`C²` space-time `TwoChart.S` at
`p = H.symm 0`, in `eMinus` and in `ePlus` (`localComparisonAt_exists`).  The frozen SG-26 control
`controlTwoChartExp` supplies the actual endpoint readings `expRead eMinus 0 (c e₀) = c e₀`,
`expRead ePlus 0 (c e₀) = c e₀ + c² e₁` (same physical radial geodesic `gamma`); the logs of the
two roots read back `λ e₀` by their local uniqueness.  The competitor is the two-piece `Carrier`
curve `H⁻¹(t e₀ + (t/4) e₁)`, `H⁻¹(t e₀ + ((λ - t)/4) e₁)` with actual energy `-1 + a(t)²/16`
(`a(t) = 1 + |t|³`, not `C³`), and its proper time is bounded by the general radial upper bound in
both charts.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  LorentzSpacetimeC2

theorem norm_comb01_le {a b B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖a • StrictC2.ev 0 + b • StrictC2.ev 1‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg hB]; intro i; rw [Real.norm_eq_abs]
  fin_cases i <;> simp [StrictC2.ev] <;> assumption

theorem comb01_zero (a b : ℝ) : (a • StrictC2.ev 0 + b • StrictC2.ev 1 : E4) 0 = a := by
  simp [StrictC2.ev]

theorem P_comb (a b : ℝ) :
    P (a • StrictC2.ev 0 + b • StrictC2.ev 1) = a • StrictC2.ev 0 + (b + a ^ 2) • StrictC2.ev 1 := by
  simp only [P, comb01_zero]; module

theorem P_zero_t : P 0 = 0 := by simp [P]

theorem eMinus_H0 : eMinus (H.symm 0) = 0 := H.apply_symm_apply 0

theorem ePlus_H0 : ePlus (H.symm 0) = 0 := by
  rw [ePlus_apply, H.apply_symm_apply, P_zero_t]

theorem mem_ballM {a b r : ℝ} (ha1 : a < 1) (hn : ‖a • StrictC2.ev 0 + b • StrictC2.ev 1‖ < r) :
    H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1) ∈ chartBallSet eMinus (eMinus (H.symm 0)) r := by
  refine ⟨?_, ?_⟩
  · show (H (H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1))) 0 < 1
    rw [H.apply_symm_apply, comb01_zero]; exact ha1
  · show eMinus (H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1)) ∈ Metric.ball (eMinus (H.symm 0)) r
    rw [eMinus_H0, eMinus_apply, H.apply_symm_apply, mem_ball_zero_iff]; exact hn

theorem mem_ballP {a b r : ℝ} (ha1 : -1 < a)
    (hn : ‖a • StrictC2.ev 0 + (b + a ^ 2) • StrictC2.ev 1‖ < r) :
    H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1) ∈ chartBallSet ePlus (ePlus (H.symm 0)) r := by
  refine ⟨?_, ?_⟩
  · show -1 < (H (H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1))) 0
    rw [H.apply_symm_apply, comb01_zero]; exact ha1
  · show ePlus (H.symm (a • StrictC2.ev 0 + b • StrictC2.ev 1)) ∈ Metric.ball (ePlus (H.symm 0)) r
    rw [ePlus_H0, ePlus_apply, H.apply_symm_apply, P_comb, mem_ball_zero_iff]; exact hn

theorem lineT_data (c w : E4) (t : ℝ) (ht : (c + t • w) 0 < 1) :
    H.symm (c + t • w) ∈ eMinus.source ∧ ContinuousAt (fun s => H.symm (c + s • w)) t ∧
      ContDiffAt ℝ 1 (fun r => eMinus (H.symm (c + r • w))) t ∧
      deriv (fun r => eMinus (H.symm (c + r • w))) t = w := by
  have hfun : (fun r : ℝ => eMinus (H.symm (c + r • w))) = fun r : ℝ => c + r • w :=
    funext fun r => H.apply_symm_apply _
  refine ⟨by show (H (H.symm (c + t • w))) 0 < 1; rw [H.apply_symm_apply]; exact ht,
    (H.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => c + s • w)).continuousAt, ?_, ?_⟩
  · rw [hfun]; exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  · rw [hfun]; simpa using (((hasDerivAt_id t).smul_const w).const_add c).deriv

theorem g_lineT (y : E4) (s : ℝ) :
    (S.metric eMinus eMinus_mem).g y (StrictC2.ev 0 + s • StrictC2.ev 1)
      (StrictC2.ev 0 + s • StrictC2.ev 1) = -1 + StrictC2.a (y 0) ^ 2 * s ^ 2 := by
  have hv0 : (StrictC2.ev 0 + s • StrictC2.ev 1 : E4) 0 = 1 := by simp [StrictC2.ev]
  have hv1 : (StrictC2.ev 0 + s • StrictC2.ev 1 : E4) 1 = s := by simp [StrictC2.ev]
  have hv2 : (StrictC2.ev 0 + s • StrictC2.ev 1 : E4) 2 = 0 := by simp [StrictC2.ev]
  have hv3 : (StrictC2.ev 0 + s • StrictC2.ev 1 : E4) 3 = 0 := by simp [StrictC2.ev]
  rw [metric_eMinus_g, StrictC2.g_apply, hv0, hv1, hv2, hv3]; ring

theorem g_time_lineT (y : E4) (s : ℝ) :
    (S.metric eMinus eMinus_mem).g y (S.timeField eMinus eMinus_mem y)
      (StrictC2.ev 0 + s • StrictC2.ev 1) = -1 := by
  rw [timeField_eq, timeF_eMinus, metric_eMinus_g, StrictC2.g_apply]; simp [StrictC2.ev]

theorem a_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 ≤ StrictC2.a t ∧ StrictC2.a t ≤ 2 := by
  have h3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) (by rw [abs_of_nonneg h0]; exact h1)
  have h4 : 0 ≤ |t| ^ 3 := by positivity
  simp only [StrictC2.a]; constructor <;> linarith

/-- An actual future timelike `Carrier` line piece read in `eMinus`. -/
theorem lineT_tlPiece (c : E4) (s : ℝ) (hs : |s| ≤ 1 / 4) {a b : ℝ} (hab : a < b)
    (hc0 : c 0 = 0) (h0 : 0 ≤ a) (h1 : b ≤ 1 / 2) :
    S.TLPiece (fun r => H.symm (c + r • (StrictC2.ev 0 + s • StrictC2.ev 1))) a b := by
  refine tlPiece_of_chart eMinus_mem hab fun t ht => ?_
  have hy0 : (c + t • (StrictC2.ev 0 + s • StrictC2.ev 1)) 0 = t := by simp [hc0, StrictC2.ev]
  obtain ⟨h1', h2, h3, h4⟩ := lineT_data c (StrictC2.ev 0 + s • StrictC2.ev 1) t
    (by rw [hy0]; linarith [ht.2])
  refine ⟨h1', h2, h3, ?_⟩
  rw [h4]
  have hread : eMinus (H.symm (c + t • (StrictC2.ev 0 + s • StrictC2.ev 1))) =
      c + t • (StrictC2.ev 0 + s • StrictC2.ev 1) := H.apply_symm_apply _
  rw [hread]
  refine ⟨?_, by rw [g_time_lineT]; norm_num⟩
  rw [g_lineT, hy0]
  obtain ⟨-, ha2⟩ := a_bounds (t := t) (by linarith [ht.1]) (by linarith [ht.2])
  have hs2 : s ^ 2 ≤ 1 / 16 := by
    have := sq_abs s; nlinarith [abs_nonneg s]
  have ha0 : 0 ≤ StrictC2.a t := by
    obtain ⟨ha1, -⟩ := a_bounds (t := t) (by linarith [ht.1]) (by linarith [ht.2]); linarith
  nlinarith [sq_nonneg (StrictC2.a t), sq_nonneg s]

theorem lineT_gA (c : E4) (s : ℝ) (t : ℝ) (ht : (c + t • (StrictC2.ev 0 + s • StrictC2.ev 1)) 0 < 1) :
    S.gA (fun r => H.symm (c + r • (StrictC2.ev 0 + s • StrictC2.ev 1)))
      (vel (fun r => H.symm (c + r • (StrictC2.ev 0 + s • StrictC2.ev 1))))
      (vel (fun r => H.symm (c + r • (StrictC2.ev 0 + s • StrictC2.ev 1)))) t =
      -1 + StrictC2.a ((c + t • (StrictC2.ev 0 + s • StrictC2.ev 1)) 0) ^ 2 * s ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := lineT_data c (StrictC2.ev 0 + s • StrictC2.ev 1) t ht
  rw [S.gA_vel_chart (curveDiffAt_of_c1 eMinus_mem h1 h2 h3) eMinus_mem h1, h4,
    show eMinus (H.symm (c + t • (StrictC2.ev 0 + s • StrictC2.ev 1))) =
      c + t • (StrictC2.ev 0 + s • StrictC2.ev 1) from H.apply_symm_apply _, g_lineT]

theorem sigT0_eq : sigT0 = fun r => H.symm (0 + r • (StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1)) := by
  funext r; simp only [sigT0]; congr 1; module

theorem sigT1_eq (lam : ℝ) : sigT1 lam = fun r =>
    H.symm ((lam / 4) • StrictC2.ev 1 + r • (StrictC2.ev 0 + (-1 / 4 : ℝ) • StrictC2.ev 1)) := by
  funext r; simp only [sigT1]; congr 1; module

theorem sqrt_fifteen_sixteenths : Real.sqrt (15 / 16) = Real.sqrt 15 / 4 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 15),
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem sqrt_fifteen_lt : Real.sqrt 15 < 4 := by
  rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem pt_le {σ : ℝ → Carrier} {a b : ℝ} (hσ : S.CCPiece σ a b) {M : ℝ}
    (hb : ∀ t ∈ Icc a b, -(S.gA σ (vel σ) (vel σ) t) ≤ M) :
    S.properTimeC2 σ a b ≤ (b - a) * Real.sqrt M := by
  unfold properTimeC2
  have h1 := (CCPiece.continuousOn_speed hσ).intervalIntegrable_of_Icc (μ := volume) hσ.1.le
  calc ∫ t in a..b, Real.sqrt (-(S.gA σ (vel σ) (vel σ) t)) ≤ ∫ _ in a..b, Real.sqrt M :=
        intervalIntegral.integral_mono_on hσ.1.le h1 (intervalIntegrable_const (μ := volume))
          (fun t ht => Real.sqrt_le_sqrt (hb t ht))
    _ = (b - a) * Real.sqrt M := by simp

theorem gM (y u v : E4) : (S.metric eMinus eMinus_mem).g y u v =
    -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * (u 1 * v 1) + u 2 * v 2 + u 3 * v 3 := by
  rw [metric_eMinus_g, StrictC2.g_apply]

theorem cornerT_in {lam : ℝ} (hlam : 0 < lam) (hl2 : lam < 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 lam)
    {rom rop : ℝ} (hm : lam < rom) (hp : lam < rop) :
    cornerT lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom ∧
      cornerT lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
  have hA : |t| ≤ lam := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hq : 0 ≤ t * (1 / 2 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  by_cases htl : t ≤ lam / 2
  · have hEq : cornerT lam t = H.symm (t • StrictC2.ev 0 + (t / 4) • StrictC2.ev 1) := by
      simp only [cornerT, htl, if_true, sigT0]
    have hB : |t / 4| ≤ lam := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hC : |t / 4 + t ^ 2| ≤ lam := by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
    rw [hEq]
    exact ⟨mem_ballM (a := t) (b := t / 4) (by linarith [ht.2])
        ((norm_comb01_le hlam.le hA hB).trans_lt hm),
      mem_ballP (a := t) (b := t / 4) (by linarith [ht.1])
        ((norm_comb01_le hlam.le hA hC).trans_lt hp)⟩
  · have hEq : cornerT lam t = H.symm (t • StrictC2.ev 0 + ((lam - t) / 4) • StrictC2.ev 1) := by
      simp only [cornerT, htl, if_false, sigT1]
    have hB : |(lam - t) / 4| ≤ lam := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hC : |(lam - t) / 4 + t ^ 2| ≤ lam := by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
    rw [hEq]
    exact ⟨mem_ballM (a := t) (b := (lam - t) / 4) (by linarith [ht.2])
        ((norm_comb01_le hlam.le hA hB).trans_lt hm),
      mem_ballP (a := t) (b := (lam - t) / 4) (by linarith [ht.1])
        ((norm_comb01_le hlam.le hA hC).trans_lt hp)⟩

theorem cornerT_pieces {lam : ℝ} (hlam : 0 < lam) (hl2 : lam < 1 / 2) :
    S.TLPiece sigT0 0 (lam / 2) ∧ S.TLPiece (sigT1 lam) (lam / 2) lam ∧
      sigT0 (lam / 2) = sigT1 lam (lam / 2) ∧ EqOn (cornerT lam) sigT0 (Icc 0 (lam / 2)) ∧
      EqOn (cornerT lam) (sigT1 lam) (Icc (lam / 2) lam) ∧
      S.IsPWFutureTimelikeC2 (cornerT lam) 0 lam ∧ cornerT lam 0 = H.symm 0 ∧
      cornerT lam lam = gamma lam := by
  have hz0 : (0 : E4) 0 = 0 := rfl
  have hP0 : S.TLPiece sigT0 0 (lam / 2) := by
    rw [sigT0_eq]
    exact lineT_tlPiece 0 (1 / 4) (by rw [abs_of_pos (by norm_num)]) (by linarith) hz0 le_rfl
      (by linarith)
  have hP1 : S.TLPiece (sigT1 lam) (lam / 2) lam := by
    rw [sigT1_eq]
    exact lineT_tlPiece ((lam / 4) • StrictC2.ev 1) (-1 / 4) (by norm_num [abs_of_neg])
      (by linarith) (by simp [StrictC2.ev]) (by linarith) hl2.le
  have hjunc : sigT0 (lam / 2) = sigT1 lam (lam / 2) := by
    simp only [sigT0, sigT1]; congr 1; module
  have heq0 : EqOn (cornerT lam) sigT0 (Icc 0 (lam / 2)) := fun t ht => by
    simp [cornerT, ht.2]
  have heq1 : EqOn (cornerT lam) (sigT1 lam) (Icc (lam / 2) lam) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [cornerT, hjunc]
    · simp [cornerT, not_le.2 h]
  refine ⟨hP0, hP1, hjunc, heq0, heq1, PWC2.trans (PWC2.piece _ hP0 heq0) (PWC2.piece _ hP1 heq1),
    by simp [cornerT, show (0 : ℝ) ≤ lam / 2 by linarith, sigT0], ?_⟩
  have : ¬ lam ≤ lam / 2 := by linarith
  simp [cornerT, this, sigT1, gamma]

theorem cornerT_gA {lam : ℝ} (hlam : 0 < lam) (hl2 : lam < 1 / 2) :
    (∀ t ∈ Icc 0 (lam / 2),
      S.gA sigT0 (vel sigT0) (vel sigT0) t = -1 + StrictC2.a t ^ 2 / 16) ∧
    (∀ t ∈ Icc (lam / 2) lam,
      S.gA (sigT1 lam) (vel (sigT1 lam)) (vel (sigT1 lam)) t = -1 + StrictC2.a t ^ 2 / 16) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [sigT0_eq, lineT_gA 0 (1 / 4) t (by simp [StrictC2.ev]; linarith [ht.2])]
    simp [StrictC2.ev]; ring
  · rw [sigT1_eq, lineT_gA ((lam / 4) • StrictC2.ev 1) (-1 / 4) t
      (by simp [StrictC2.ev]; linarith [ht.2])]
    simp [StrictC2.ev]; ring

theorem cornerT_properTime {lam : ℝ} (hlam : 0 < lam) (hl2 : lam < 1 / 2) :
    S.properTimeC2 (cornerT lam) 0 lam ≤ Real.sqrt 15 / 4 * lam := by
  obtain ⟨hP0, hP1, -, heq0, heq1, -, -, -⟩ := cornerT_pieces (lam := lam) hlam hl2
  obtain ⟨hgA0, hgA1⟩ := cornerT_gA (lam := lam) hlam hl2
  have hb0 : ∀ t ∈ Icc 0 (lam / 2), -(S.gA sigT0 (vel sigT0) (vel sigT0) t) ≤ 15 / 16 := by
    intro t ht
    rw [hgA0 t ht]
    have := (a_bounds (t := t) ht.1 (by linarith [ht.2])).1
    nlinarith
  have hb1 : ∀ t ∈ Icc (lam / 2) lam,
      -(S.gA (sigT1 lam) (vel (sigT1 lam)) (vel (sigT1 lam)) t) ≤ 15 / 16 := by
    intro t ht
    rw [hgA1 t ht]
    have := (a_bounds (t := t) (by linarith [ht.1]) (by linarith [ht.2])).1
    nlinarith
  rw [pw_properTime_add (b := lam / 2) (PWC2.piece _ hP0.cc heq0) (PWC2.piece _ hP1.cc heq1),
    properTime_congr_piece (by linarith) heq0, properTime_congr_piece (by linarith) heq1]
  have h0 := pt_le hP0.cc hb0
  have h1 := pt_le hP1.cc hb1
  rw [sqrt_fifteen_sixteenths] at h0 h1
  linarith

/-- The general root data at `H.symm 0` in `eMinus`: actual log `λ e₀`, timelike, `rho = λ`. -/
theorem rootM {ρ κ ro ri ε' : ℝ} {Φ : E4 → E4 → E4}
    (hA : LocalComparisonAt S eMinus eMinus_mem (H.symm 0) ρ κ ro ri Φ)
    (hS : ∀ c : ℝ, |c| < ε' → S.expRead eMinus 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0)
    {lam : ℝ} (hlam : 0 < lam) (hl : lam < ri) (hle : lam < ε') (hl1 : lam < 1) :
    gamma lam ∈ chartBallSet eMinus (eMinus (H.symm 0)) ri ∧
      logVec eMinus Φ (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 ∧
      S.logRelT eMinus eMinus_mem Φ (H.symm 0) (gamma lam) ∧
      S.logRho eMinus eMinus_mem Φ (H.symm 0) (gamma lam) = lam := by
  obtain ⟨-, -, hri, hriro, hroρ, -, -, hL, -⟩ := hA.1
  rw [eMinus_H0] at hL
  have hread := hS lam (by rw [abs_of_pos hlam]; exact hle)
  have hlamB : |lam| ≤ lam := by rw [abs_of_pos hlam]
  have h0B : |(0 : ℝ)| ≤ lam := by simp [hlam.le]
  have hn1 : ‖(lam • StrictC2.ev 0 : E4)‖ ≤ lam := by
    have := norm_comb01_le hlam.le hlamB h0B; simpa using this
  have hgam : gamma lam = H.symm (lam • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1) := by simp [gamma]
  have hrM : eMinus (gamma lam) = lam • StrictC2.ev 0 := H.apply_symm_apply _
  have hlog : logVec eMinus Φ (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 := by
    show Φ (eMinus (H.symm 0)) (eMinus (gamma lam)) = _
    rw [eMinus_H0, hrM]
    have := hL.2.2.2.2.2.2.1 0 (Metric.mem_ball_self (hri.trans_le hriro)) (lam • StrictC2.ev 0)
      (mem_ball_zero_iff.2 (hn1.trans_lt (by linarith))) (by
        rw [hread, mem_ball_zero_iff]; exact hn1.trans_lt (by linarith))
    rwa [hread] at this
  have hQ : S.logQ eMinus eMinus_mem Φ (H.symm 0) (gamma lam) = -lam ^ 2 := by
    show (S.metric eMinus eMinus_mem).g (eMinus (H.symm 0)) (logVec eMinus Φ (H.symm 0) (gamma lam))
      (logVec eMinus Φ (H.symm 0) (gamma lam)) = _
    rw [hlog, gM]; simp [StrictC2.ev]; ring
  have hmem : gamma lam ∈ chartBallSet eMinus (eMinus (H.symm 0)) ri := by
    rw [hgam]
    exact mem_ballM (by linarith) ((norm_comb01_le hlam.le hlamB h0B).trans_lt hl)
  refine ⟨hmem, hlog, ⟨?_, ?_⟩, ?_⟩
  · show (S.metric eMinus eMinus_mem).g (eMinus (H.symm 0)) (logVec eMinus Φ (H.symm 0) (gamma lam))
      (logVec eMinus Φ (H.symm 0) (gamma lam)) < 0
    rw [show (S.metric eMinus eMinus_mem).g (eMinus (H.symm 0))
      (logVec eMinus Φ (H.symm 0) (gamma lam)) (logVec eMinus Φ (H.symm 0) (gamma lam)) =
        S.logQ eMinus eMinus_mem Φ (H.symm 0) (gamma lam) from rfl, hQ]; nlinarith
  · rw [hlog, eMinus_H0, timeField_eq, timeF_eMinus, gM]; simp [StrictC2.ev]; linarith
  · rw [logRho, hQ, neg_neg, Real.sqrt_sq hlam.le]

/-- The general root data at `H.symm 0` in `ePlus`: actual log `λ e₀`, timelike, `rho = λ`. -/
theorem rootP {ρ κ ro ri ε' : ℝ} {Φ : E4 → E4 → E4}
    (hA : LocalComparisonAt S ePlus ePlus_mem (H.symm 0) ρ κ ro ri Φ)
    (hS : ∀ c : ℝ, |c| < ε' →
      S.expRead ePlus 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1)
    {lam : ℝ} (hlam : 0 < lam) (hl : lam < ri) (hle : lam < ε') (hl1 : lam < 1) :
    gamma lam ∈ chartBallSet ePlus (ePlus (H.symm 0)) ri ∧
      ePlus (gamma lam) = lam • StrictC2.ev 0 + lam ^ 2 • StrictC2.ev 1 ∧
      logVec ePlus Φ (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 ∧
      S.logRelT ePlus ePlus_mem Φ (H.symm 0) (gamma lam) ∧
      S.logRho ePlus ePlus_mem Φ (H.symm 0) (gamma lam) = lam := by
  obtain ⟨-, -, hri, hriro, hroρ, -, -, hL, -⟩ := hA.1
  rw [ePlus_H0] at hL
  have hread := hS lam (by rw [abs_of_pos hlam]; exact hle)
  have hlamB : |lam| ≤ lam := by rw [abs_of_pos hlam]
  have h0B : |(0 : ℝ)| ≤ lam := by simp [hlam.le]
  have hsqB : |lam ^ 2| ≤ lam := by rw [abs_of_nonneg (sq_nonneg lam)]; nlinarith
  have hn1 : ‖(lam • StrictC2.ev 0 : E4)‖ ≤ lam := by
    have := norm_comb01_le hlam.le hlamB h0B; simpa using this
  have hn2 : ‖lam • StrictC2.ev 0 + lam ^ 2 • StrictC2.ev 1‖ ≤ lam :=
    norm_comb01_le hlam.le hlamB hsqB
  have hgam : gamma lam = H.symm (lam • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1) := by simp [gamma]
  have hrP : ePlus (gamma lam) = lam • StrictC2.ev 0 + lam ^ 2 • StrictC2.ev 1 := by
    rw [ePlus_apply, show H (gamma lam) = lam • StrictC2.ev 0 from H.apply_symm_apply _]
    have := P_comb lam 0; rw [zero_add] at this; simpa using this
  have hlog : logVec ePlus Φ (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 := by
    show Φ (ePlus (H.symm 0)) (ePlus (gamma lam)) = _
    rw [ePlus_H0, hrP]
    have := hL.2.2.2.2.2.2.1 0 (Metric.mem_ball_self (hri.trans_le hriro)) (lam • StrictC2.ev 0)
      (mem_ball_zero_iff.2 (hn1.trans_lt (by linarith))) (by
        rw [hread, mem_ball_zero_iff]; exact hn2.trans_lt (by linarith))
    rwa [hread] at this
  have hQ : S.logQ ePlus ePlus_mem Φ (H.symm 0) (gamma lam) = -lam ^ 2 := by
    show (S.metric ePlus ePlus_mem).g (ePlus (H.symm 0)) (logVec ePlus Φ (H.symm 0) (gamma lam))
      (logVec ePlus Φ (H.symm 0) (gamma lam)) = _
    rw [hlog, ePlus_H0, metric_ePlus_g]; simp [StrictC2.ev]; ring
  refine ⟨by rw [hgam]; exact mem_ballP (by linarith) (by rw [zero_add]; exact hn2.trans_lt hl),
    hrP, hlog, ⟨?_, ?_⟩, ?_⟩
  · show (S.metric ePlus ePlus_mem).g (ePlus (H.symm 0)) (logVec ePlus Φ (H.symm 0) (gamma lam))
      (logVec ePlus Φ (H.symm 0) (gamma lam)) < 0
    rw [show (S.metric ePlus ePlus_mem).g (ePlus (H.symm 0))
      (logVec ePlus Φ (H.symm 0) (gamma lam)) (logVec ePlus Φ (H.symm 0) (gamma lam)) =
        S.logQ ePlus ePlus_mem Φ (H.symm 0) (gamma lam) from rfl, hQ]; nlinarith
  · rw [hlog, ePlus_H0, timeField_eq, timeF_ePlus, metric_ePlus_g]; simp [StrictC2.ev]; linarith
  · rw [logRho, hQ, neg_neg, Real.sqrt_sq hlam.le]

/-- **§7.3** strict `C²` two-chart comparison on the same general data in both charts. -/
theorem controlTwoChartCompare : ControlTwoChartCompare := by
  obtain ⟨hC3, -, -, -, -, -, ρm', κm', rm', ρp', κp', rp', ε', Φm', Φp', -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hε', hS⟩ := controlTwoChartExp
  obtain ⟨ρm, κm, rom, rim, Φm, hAm⟩ := localComparisonAt_exists S eMinus eMinus_mem
    (p := H.symm 0) (by show (H (H.symm 0)) 0 < 1; rw [H.apply_symm_apply]; simp)
  obtain ⟨ρp, κp, rop, rip, Φp, hAp⟩ := localComparisonAt_exists S ePlus ePlus_mem
    (p := H.symm 0) (by show -1 < (H (H.symm 0)) 0; rw [H.apply_symm_apply]; simp)
  have hrim : 0 < rim := hAm.1.2.2.1
  have hrip : 0 < rip := hAp.1.2.2.1
  have hrimo : rim ≤ rom := hAm.1.2.2.2.1
  have hripo : rip ≤ rop := hAp.1.2.2.2.1
  have hURm := hAm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hURp := hAp.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  set ε := min (min rim rip) (min ε' (1 / 2)) with hε_def
  have hε : 0 < ε := lt_min (lt_min hrim hrip) (lt_min hε' (by norm_num))
  refine ⟨hC3, eMinus_H0, ePlus_H0, ρm, κm, rom, rim, Φm, ρp, κp, rop, rip, Φp, ε, hAm, hAp, hε,
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), fun lam hlam hlamε => ?_⟩
  have hlm : lam < rim := lt_of_lt_of_le hlamε ((min_le_left _ _).trans (min_le_left _ _))
  have hlp : lam < rip := lt_of_lt_of_le hlamε ((min_le_left _ _).trans (min_le_right _ _))
  have hle' : lam < ε' := lt_of_lt_of_le hlamε ((min_le_right _ _).trans (min_le_left _ _))
  have hl2 : lam < 1 / 2 := lt_of_lt_of_le hlamε ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hgU_m, hlogM, hTm, hrhoM⟩ := rootM hAm (fun c hc => (hS c hc).2.2.2.2.2.2.1) hlam hlm
    hle' (by linarith)
  obtain ⟨hgU_p, hrP, hlogP, hTp, hrhoP⟩ := rootP hAp (fun c hc => (hS c hc).2.2.2.2.2.2.2.1)
    hlam hlp hle' (by linarith)
  have hpU_m : H.symm 0 ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    have := mem_ballM (a := 0) (b := 0) (r := rim) (by norm_num) (by simpa using hrim)
    simpa using this
  have hpU_p : H.symm 0 ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    have := mem_ballP (a := 0) (b := 0) (r := rip) (by norm_num) (by simpa using hrip)
    simpa using this
  have hRMm := hAm.2.2.2.2.2.2.2.2 _ hpU_m _ hgU_m hTm.c0
  have hRMp := hAp.2.2.2.2.2.2.2.2 _ hpU_p _ hgU_p hTp.c0
  obtain ⟨hP0, hP1, hjunc, heq0, heq1, hPW, hct0, hctl⟩ := cornerT_pieces (lam := lam) hlam hl2
  have hcR := fun t (ht : t ∈ Icc 0 lam) =>
    cornerT_in hlam hl2 ht (lt_of_lt_of_le hlm hrimo) (lt_of_lt_of_le hlp hripo)
  have hrM : eMinus (gamma lam) = lam • StrictC2.ev 0 := H.apply_symm_apply _
  refine ⟨hgU_m, hgU_p, hrM, hrP, ?_, hlogM, hlogP, hTm, hTp, hrhoM, hrhoP,
    by rw [hRMm.2.2.2.1, hrhoM], by rw [hRMp.2.2.2.1, hrhoP], hP0, hP1, hjunc, heq0, heq1, hPW,
    hct0, hctl, fun t ht => (hcR t ht).1, fun t ht => (hcR t ht).2,
    (cornerT_gA (lam := lam) hlam hl2).1, (cornerT_gA (lam := lam) hlam hl2).2,
    fun t ht => a_bounds ht.1 (by linarith [ht.2]), cornerT_properTime hlam hl2,
    by have := sqrt_fifteen_lt; nlinarith,
    hRMm.2.2.2.2.2.2.2 (cornerT lam) 0 lam (pw_timelike_causal hPW) (fun t ht => (hcR t ht).1)
      hct0 hctl,
    hRMp.2.2.2.2.2.2.2 (cornerT lam) 0 lam (pw_timelike_causal hPW) (fun t ht => (hcR t ht).2)
      hct0 hctl⟩
  show (eMinus.symm.trans ePlus) (lam • StrictC2.ev 0) = _
  rw [coe_trans_mp]
  have := P_comb lam 0; rw [zero_add] at this; simpa using this

end TwoChart

end SingularityLab.Geometry
