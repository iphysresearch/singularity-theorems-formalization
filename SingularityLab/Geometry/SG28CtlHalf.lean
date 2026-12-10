import SingularityLab.Geometry.SG28CtlSpec
import SingularityLab.Geometry.C2CausalCtlHalf
import SingularityLab.Geometry.C2ExpCtlHalf

/-!
# SG-28 §7.1: the SH null corner positive control, actually consuming the §6a root

The frozen SG-27 general block `localComparisonAt_exists` is invoked on `SH`, `chart`,
`p = chart.symm 0`.  On that data, for small `λ > 0`:

* `x = chart⁻¹0`, `z = chart⁻¹(λ(e₀+e₂))`, `y = chart⁻¹(2λ e₀)` all lie in the inner ball;
* the actual log vectors are `w_x(z) = λ(e₀+e₂)` and `w_z(y) = λ(e₀−e₂)`, both nonzero and future
  null (`Q = 0`), with `ρ_x(z) = ρ_z(y) = 0` and `ρ_x(y) = 2λ > 0`;
* the actual radial join velocities `λ(e₀+e₂)` and `λ(e₀−e₂)` are **not** positive multiples;
* the spliced chain is an actual finite piecewise causal curve of actual length `0 + 0 = 0 < 2λ`,
  and the actual radial `x → y` is an actual future timelike piece of length `2λ`;
* the same two null pieces are fed to `CornerShrinkProps` on the window
  `0 < 1/2 < 1 < 3/2 < 2`, so the §6a shortening root is actually invoked, not merely defined.

The only model facts used are the frozen SG-26/SG-27 flat facts (`controlHalfExp`, `log_half`,
`mem_ballSet`, the flat metric `η` and the time field `e₀`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  LorentzSpacetimeC2 SG26Spec SG27Spec SG28Spec

/-! ### Flat reading, log and velocity lemmas (general base point) -/

/-- The flat exponential reading at a general base point: the coordinate line stays in the
half-space when the direction has vanishing `1`-coordinate. -/
theorem expRead_flat_gen {x v : StrictC2.E4} (hx1 : x 1 < 1) (hv1 : v 1 = 0) :
    SH.expRead chart x v = x + v := by
  have hline : ∀ t ∈ Ioo (-1 : ℝ) 2, x + t • v ∈ U := fun t _ => by
    rw [mem_U]
    have h : (x + t • v : StrictC2.E4) 1 = x 1 := by simp [hv1]
    rw [h]
    exact hx1
  exact (controlHalfExp.1 x v (-1) 2 (by norm_num) (by norm_num) hline).2.2

/-- The flat exponential curve readings at a general base point. -/
theorem chart_expCurve_flat {x v : StrictC2.E4} (hx1 : x 1 < 1) (hv1 : v 1 = 0) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 2) : chart (SH.expCurve chart x v t) = x + t • v := by
  have hline : ∀ s ∈ Ioo (-1 : ℝ) 2, x + s • v ∈ U := fun s _ => by
    rw [mem_U]
    have h : (x + s • v : StrictC2.E4) 1 = x 1 := by simp [hv1]
    rw [h]
    exact hx1
  exact (controlHalfExp.1 x v (-1) 2 (by norm_num) (by norm_num) hline).2.1 t ht

/-- The flat log at a general base point: `Φ x y = y − x` in the flat half-space. -/
theorem log_flat {ρ κ ro ri : ℝ} {Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4}
    (hA : LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ)
    {p q : StrictC2.E4} (hp1 : p 1 = 0) (hq1 : q 1 = 0)
    (hp : ‖p‖ < ro) (hq : ‖q‖ < ro) (hqp : ‖q - p‖ < ρ) : Φ p q = q - p := by
  obtain ⟨-, -, -, -, hroρ, -, -, hL, -⟩ := hA.1

  have hL' : ExpLogProps SH chart (0 : StrictC2.E4) ρ ro Φ := by
    rw [chart_zero_h] at hL
    exact hL
  have hpρ : p ∈ Metric.ball (0 : StrictC2.E4) ρ := mem_ball_zero_iff.2 (hp.trans_le hroρ)
  have hqρ : q ∈ Metric.ball (0 : StrictC2.E4) ρ := mem_ball_zero_iff.2 (hq.trans_le hroρ)
  have hqpρ : q - p ∈ Metric.ball (0 : StrictC2.E4) ρ := mem_ball_zero_iff.2 hqp
  have hqp1 : (q - p) 1 = 0 := by simp [hp1, hq1]
  have hexp : SH.expRead chart p (q - p) = q := by
    rw [expRead_flat_gen (by rw [hp1]; norm_num) hqp1]
    abel
  have hpro : p ∈ Metric.ball (0 : StrictC2.E4) ro := mem_ball_zero_iff.2 hp
  have hqro : q ∈ Metric.ball (0 : StrictC2.E4) ro := mem_ball_zero_iff.2 hq
  have hlog : SH.expRead chart p (Φ p q) = q := log_exp hL' hpro hqro
  have hmem : Φ p q ∈ Metric.ball (0 : StrictC2.E4) ρ := log_mem hL' hpro hqro

  exact (hL'.2.2.1 p hpρ).1 hmem hqpρ (by rw [hlog, hexp])

/-- The actual velocity of a flat radial curve is its log vector. -/
theorem vel_radial_chart {Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4} {x y : HX}
    {p q : StrictC2.E4} (hxp : chart x = p) (hyq : chart y = q) (hp1 : p 1 < 1)
    (_hq1 : q 1 = 0) (hw1 : (Φ p q) 1 = 0) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :

    vel (E := StrictC2.E4) (SH.radialC chart Φ x y) t = Φ p q := by
  have hcongr : (fun s => chart (SH.radialC chart Φ x y s)) =ᶠ[𝓝 t]
      (fun s => p + s • Φ p q) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    show chart (SH.expCurve chart (chart x) (logVec chart Φ x y) s) = p + s • Φ p q
    rw [hxp, show logVec chart Φ x y = Φ p q from by
      show Φ (chart x) (chart y) = Φ p q
      rw [hxp, hyq]]
    exact chart_expCurve_flat hp1 hw1 hs
  have h2 : HasDerivAt (fun s : ℝ => p + s • Φ p q) (Φ p q) t := by
    simpa using ((hasDerivAt_id t).smul_const (Φ p q)).const_add p
  have h1 : HasDerivAt (fun s => chart (SH.radialC chart Φ x y s)) (Φ p q) t :=
    h2.congr_of_eventuallyEq hcongr
  rw [vel]
  exact h1.deriv

/-! ### Norm bounds for the control vectors -/

theorem norm_smul_wz_le {a : ℝ} (ha : 0 ≤ a) :
    ‖(a • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4)‖ ≤ a := by
  have h : (a • (StrictC2.ev 0 + StrictC2.ev 2) : StrictC2.E4) =
      a • StrictC2.ev 0 + a • StrictC2.ev 2 := smul_add a _ _
  rw [h]
  exact norm_comb_le ha (by rw [abs_of_nonneg ha]) (by rw [abs_of_nonneg ha])

theorem norm_smul_ev0_le {a : ℝ} (ha : 0 ≤ a) :
    ‖(a • StrictC2.ev 0 : StrictC2.E4)‖ ≤ a := by
  have h : (a • StrictC2.ev 0 : StrictC2.E4) = a • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 2 := by
    simp
  rw [h]
  exact norm_comb_le ha (by rw [abs_of_nonneg ha]) (by simpa using ha)

theorem norm_smul_wzm_le {a : ℝ} (ha : 0 ≤ a) :
    ‖(a • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4)‖ ≤ a := by
  have h : (a • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4) =
      a • StrictC2.ev 0 + (-a) • StrictC2.ev 2 := by module
  rw [h]
  exact norm_comb_le ha (by rw [abs_of_nonneg ha]) (by rw [abs_neg, abs_of_nonneg ha])

/-! ### The null corner positive control -/

theorem controlSHNullCorner : ControlSHNullCorner := by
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
  -- membership
  have hxU : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ri :=
    mem_ballSet (by norm_num) (by simpa using hri)
  have hzU : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hqN]
    exact mem_ballSet (by rw [hwz1]; norm_num) (hwzn.trans_lt hlri)
  have hyU : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ri := by
    rw [hqT]
    exact mem_ballSet (by rw [hwy1]; norm_num) (hwyn.trans_lt (by linarith))
  -- distinctness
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

  -- log vectors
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
  -- eta values
  have heta_z : Minkowski.eta wz wz = 0 := by
    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_zy : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wz = -lam := by

    rw [hwz, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_y : Minkowski.eta wy wy = -(2 * lam) ^ 2 := by
    rw [hwy, Minkowski.eta_apply]
    simp [StrictC2.ev]
    ring

  have heta_e0y : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4) wy = -(2 * lam) := by
    rw [hwy, Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_m : Minkowski.eta (lam • (StrictC2.ev 0 - StrictC2.ev 2) : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = 0 := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  have heta_e0m : Minkowski.eta (StrictC2.ev 0 : StrictC2.E4)
      (lam • (StrictC2.ev 0 - StrictC2.ev 2)) = -lam := by
    rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
  -- nonzero log vectors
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
  -- cone conditions
  have hrel0xz : SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH lam) := by
    show SH.coneC0 chart chart_mem (chart (chart.symm 0)) (logVec chart Φ (chart.symm 0) (qNH lam))
    rw [chart_zero_h, hlz, coneC0]
    exact ⟨by rw [metric_half, heta_z],
      by rw [metric_half, timeField_half, heta_zy]; linarith⟩
  have hrel0zy : SH.logRel0 chart chart_mem Φ (qNH lam) (qTH (2 * lam)) := by
    show SH.coneC0 chart chart_mem (chart (qNH lam)) (logVec chart Φ (qNH lam) (qTH (2 * lam)))
    rw [hc1, hly, coneC0]
    exact ⟨by rw [metric_half, heta_m],
      by rw [metric_half, timeField_half, heta_e0m]; linarith⟩
  have hrelTxy : SH.logRelT chart chart_mem Φ (chart.symm 0) (qTH (2 * lam)) := by
    show SH.coneT chart chart_mem (chart (chart.symm 0)) (logVec chart Φ (chart.symm 0) (qTH (2 * lam)))
    rw [chart_zero_h, hlxy, coneT]
    exact ⟨by rw [metric_half, heta_y]; nlinarith,
      by rw [metric_half, timeField_half, heta_e0y]; linarith⟩
  -- Q and rho values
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
  -- pieces
  have hxR : (chart.symm 0 : HX) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hxU
  have hzR : qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hzU
  have hyR : qTH (2 * lam) ∈ chartBallSet chart (chart (chart.symm 0)) ro := hUR hyU
  have hcc1 : SH.CCPiece (nullA Φ lam) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hxR hzR ⟨hwz0, hrel0xz⟩
  have hcc2' : SH.CCPiece (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 0 1 :=
    radial_ccPiece hD hκ hL hR hG hzR hyR ⟨hwm0, hrel0zy⟩
  have hcc2 : SH.CCPiece (nullB Φ lam) 1 2 := by
    have h := ccPiece_shift (S := SH) (r := SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))
      (a := 0) (b := 1) hcc2'
    simpa [nullB, show (1 : ℝ) + 1 = 2 by norm_num] using h
  -- velocities
  have hw1 : (Φ wz wy) 1 = 0 := by
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    simp [hwy1, hwz1]
  have hvelA : vel (E := StrictC2.E4) (nullA Φ lam) 1
      = lam • (StrictC2.ev 0 + StrictC2.ev 2) := by
    show vel (E := StrictC2.E4) (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 1 = _
    rw [vel_radial_chart (x := chart.symm 0) (y := qNH lam) (p := 0) (q := wz) chart_zero_h hc1
      (by norm_num) hwz1 (by rw [log_half hA hwzsmall]; exact hwz1) ⟨by norm_num, by norm_num⟩]
    exact log_half hA hwzsmall
  have hvelB : vel (E := StrictC2.E4) (nullB Φ lam) 1
      = lam • (StrictC2.ev 0 - StrictC2.ev 2) := by
    show vel (E := StrictC2.E4)
      (shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))) 1 = _
    rw [vel_shift, show (1 : ℝ) - 1 = 0 by norm_num]
    rw [vel_radial_chart (x := qNH lam) (y := qTH (2 * lam)) (p := wz) (q := wy) hc1 hc2
      (by rw [hwz1]; norm_num) hwy1 hw1 ⟨by norm_num, by norm_num⟩]
    rw [log_flat hA hwz1 hwy1 (hwzn.trans_lt hlro) (hwyn.trans_lt (by linarith))
      (hwmn.trans_lt hlρ)]
    module
  have hnotprop : ∀ c : ℝ, 0 < c →
      vel (E := StrictC2.E4) (nullB Φ lam) 1 ≠ c • vel (E := StrictC2.E4) (nullA Φ lam) 1 := by
    intro c hc h
    rw [hvelB, hvelA] at h
    have h2 := congrFun h 2
    simp [StrictC2.ev] at h2
    nlinarith [mul_pos hc hlam]
  -- endpoints
  have hendA0 : nullA Φ lam 0 = chart.symm 0 := by
    show SH.radialC chart Φ (chart.symm 0) (qNH lam) 0 = _
    exact (radial_ends hD hL hxR hzR).1
  have hendA1 : nullA Φ lam 1 = qNH lam := by
    show SH.radialC chart Φ (chart.symm 0) (qNH lam) 1 = _
    exact (radial_ends hD hL hxR hzR).2
  have hendB1 : nullB Φ lam 1 = qNH lam := by
    show shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 1 = _
    rw [shift_apply, show (1 : ℝ) - 1 = 0 by norm_num]
    exact (radial_ends hD hL hzR hyR).1
  have hendB2 : nullB Φ lam 2 = qTH (2 * lam) := by
    show shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam))) 2 = _
    rw [shift_apply, show (2 : ℝ) - 1 = 1 by norm_num]
    exact (radial_ends hD hL hzR hyR).2
  have hjoin : nullA Φ lam 1 = nullB Φ lam 1 := by rw [hendA1, hendB1]
  -- the splice
  obtain ⟨-, -, hPW, -, -, hsum⟩ :=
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
  have hPTlt : SH.properTimeC2 (nullChain Φ lam) 0 2
      < SH.logRho chart chart_mem Φ (chart.symm 0) (qTH (2 * lam)) := by
    rw [hPT0, hρxy]
    linarith
  have hTLxy : SH.TLPiece (SH.radialC chart Φ (chart.symm 0) (qTH (2 * lam))) 0 1 :=
    radial_tlPiece hD hκ hL hR hG hxR hyR hrelTxy
  have hPTxy : SH.properTimeC2 (SH.radialC chart Φ (chart.symm 0) (qTH (2 * lam))) 0 1 = 2 * lam := by
    rw [radial_properTime (S := SH) (e := chart) (he := chart_mem) hD hκ hL hR hG hxR hyR, hρxy]
  -- the §6a root, actually consumed
  obtain ⟨e, he, p, ρ', κ', ro', ri', Φ', a', b', hp, hLC', hαa', ha'm, hmb', hb'β, hpA, hpB,
    -, -, -, -, -, -, hsum', hlt', hrelT', -, -, -⟩ :=
    shrinkProps SH (nullA Φ lam) (nullB Φ lam) 0 1 2 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcc1 hcc2 hjoin hnotprop
  exact ⟨hxU, hzU, hyU, hxz, hzy, hlz, hly, hwz0, hwm0, hrel0xz, hrel0zy, hQxz, hQzy, hQxy,
    hρxz, hρzy, hρxy, hcc1, hcc2', hvelB, hvelA, hnotprop, hendA0, hendA1, hendB1, hendB2,
    hPW, hPT0, hPTlt, hrelTxy, hTLxy, hPTxy,
    ⟨e, he, p, ρ', κ', ro', ri', Φ', a', b', hp, hLC', hαa', ha'm, hmb', hb'β, hpA, hpB,
      hsum', hlt', hrelT'⟩⟩

end HalfSpace

end SingularityLab.Geometry
