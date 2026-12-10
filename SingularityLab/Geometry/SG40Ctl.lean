import SingularityLab.Geometry.SG40Spec
import SingularityLab.Geometry.SG39CtlConsumer

/-!
# SG-40 direct controls (written before any SG-40 general proof; imports no SG-40 general module)

Same actual object `TwoChart.S` (strict `C²`, two charts).  Only the frozen general theorems of
SG-23/SG-35/SG-38/SG-39 (`radialSecondVariation`, `surfaceStartBridge`, `neg_energy_of`,
`normalBaseNullFuture`, `surfaceDensityIndex`) and the frozen SG-38/SG-39 controls are used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec.Control

open ContinuousLinearMap Filter Topology Set MeasureTheory SG32Spec SG34Spec SG35Spec SG36Spec
  SG38Spec SG38Spec.Control TwoChart SG39Spec SG39Spec.Control SG40Spec

local notation "e1" => (StrictC2.ev 1 : StrictC2.E4)

/-! ### Charts along the base -/

theorem eMinus_gamTC (r : ℝ) :
    eMinus (gamTC r) = ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) := by
  rw [eMinus_apply, H_gamTC]; funext k; fin_cases k <;> simp [StrictC2.ev]

theorem ePlus_gamTC (r : ℝ) :
    ePlus (gamTC r) = ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) +
      ((-5 / 4 : ℝ) + r) ^ 2 • e1 := by
  rw [ePlus_apply, H_gamTC]; funext k; fin_cases k <;> simp [P, StrictC2.ev]

theorem deriv_eMinus_gamTC (t : ℝ) :
    deriv (fun r => eMinus (gamTC r)) t = (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) := by
  have h : HasDerivAt (fun r : ℝ => ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4))
      (StrictC2.ev 0 + StrictC2.ev 2) t := by
    simpa using ((hasDerivAt_id t).const_add (-5 / 4 : ℝ)).smul_const
      (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4)
  rw [show (fun r => eMinus (gamTC r)) = fun r : ℝ =>
    ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) from funext eMinus_gamTC]
  exact h.deriv

theorem deriv_ePlus_gamTC (t : ℝ) :
    deriv (fun r => ePlus (gamTC r)) t = (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) +
      (2 * ((-5 / 4 : ℝ) + t)) • e1 := by
  have h1 := ((hasDerivAt_id t).const_add (-5 / 4 : ℝ)).smul_const
      (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4)
  have h2 := (((hasDerivAt_id t).const_add (-5 / 4 : ℝ)).pow 2).smul_const e1
  have h : HasDerivAt (fun r : ℝ =>
      ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) +
        ((-5 / 4 : ℝ) + r) ^ 2 • e1)
      ((StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) + (2 * ((-5 / 4 : ℝ) + t)) • e1) t :=
    (h1.add h2).congr_deriv (by simp)
  rw [show (fun r => ePlus (gamTC r)) = fun r : ℝ =>
    ((-5 / 4 : ℝ) + r) • (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) +
      ((-5 / 4 : ℝ) + r) ^ 2 • e1 from funext ePlus_gamTC]
  exact h.deriv

theorem lB_norm_eMinus (t : ℝ) :
    (TwoChart.S.metric eMinus eMinus_mem).g (eMinus (gamTC t)) lB
      (deriv (fun r => eMinus (gamTC r)) t) = -1 := by
  rw [metric_eMinus_g, deriv_eMinus_gamTC, StrictC2.g_apply]
  simp [lB, StrictC2.ev]

theorem lB_norm_ePlus (t : ℝ) :
    (TwoChart.S.metric ePlus ePlus_mem).g (ePlus (gamTC t)) lB
      (deriv (fun r => ePlus (gamTC r)) t) = -1 := by
  rw [metric_ePlus_g, deriv_ePlus_gamTC]
  simp [lB, StrictC2.ev]

theorem affine_lB : IsAffineAlongAt eMinus ePlus (eMinus (gamTC 2)) lB lB := by
  refine ⟨{y : StrictC2.E4 | -1 < y 0 ∧ y 0 < 1}, ?_, ?_, ?_⟩
  · refine IsOpen.mem_nhds ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)) ?_
    rw [eMinus_gamTC]; simp [StrictC2.ev]; norm_num
  · intro y hy; rw [eMinus_target]; exact hy.2
  · intro y hy a hya
    have hH : ∀ z : StrictC2.E4, H (H.symm z) = z := fun z => H.apply_symm_apply z
    refine ⟨?_, ?_, ?_⟩
    · rw [ePlus_source, eMinus_symm_apply]; show -1 < (H (H.symm y)) 0; rw [hH]; exact hy.1
    · rw [ePlus_source, eMinus_symm_apply]; show -1 < (H (H.symm _)) 0; rw [hH]; exact hya.1
    · rw [ePlus_apply, ePlus_apply, eMinus_symm_apply, eMinus_symm_apply, hH, hH]
      have h0 : (y + a • lB) 0 = y 0 := by simp [lB]
      simp only [P]; rw [h0]; abel

theorem lB_spacelike :
    (TwoChart.S.metric eMinus eMinus_mem).g (eMinus (gamTC 2)) lB lB = 1 := by
  rw [metric_eMinus_g, StrictC2.g_apply]; simp [lB]

/-! ### The base family identities (all `s`) -/

theorem normalGeo_TC : normalGeo TwoChart.S sigTC ellTC 0 = gamTC := consumerB_hyps.2.1

theorem chart_sig0 : chartAt StrictC2.E4 (sigTC 0) = eMinus := tcSurfaceData.2.1

theorem eMinus_left (p : Carrier) : eMinus.symm (eMinus p) = p := by
  rw [eMinus_apply, eMinus_symm_apply]; exact H.symm_apply_apply p

theorem ePlus_left (p : Carrier) : ePlus.symm (ePlus p) = p := by
  rw [ePlus_apply, ePlus_symm_apply, Pinv_P]; exact H.symm_apply_apply p

theorem maxGeo_zero_time (x : Carrier) (v : StrictC2.E4) :
    TwoChart.S.maxGeo x v 0 0 = x := (TwoChart.S.maxGeo_spec x v 0).2.1

theorem surfB_zero (r : ℝ) : surfB 0 r = gamTC r := by
  unfold surfB surfFam surfStartVar
  split_ifs with h1 h2
  · simp only [headVar, headRead, startCorr, joinCorr, LorentzSpacetimeC2.radialVar,
      maxGeo_zero_time, zero_smul, add_zero, sub_self, smul_zero, chart_sig0,
      normalGeo_TC]
    exact eMinus_left _
  · simp only [LorentzSpacetimeC2.radialVar, normalGeo_TC]; exact maxGeo_zero_time _ _
  · simp only [LorentzSpacetimeC2.radialVar, normalGeo_TC]; exact maxGeo_zero_time _ _

theorem surfB_start (s : ℝ) : surfB s 0 = sigTC (0 + s • wB) := by
  unfold surfB surfFam surfStartVar
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1)]
  have hrep := rep_zero_normal (σ := sigTC) (ℓ := ellTC) (u₀ := (0 : Fin 2 → ℝ))
    TwoChart.S VB
  have h0 : normalGeo TwoChart.S sigTC ellTC 0 0 = sigTC 0 :=
    (normalGeo_spec (S := TwoChart.S) (σ := sigTC) (ℓ := ellTC) (u₀ := 0)).2.1
  simp only [headVar, headRead, startCorr]
  rw [hrep, VB_zero, h0]
  simp only [zero_div, sub_zero, one_smul, zero_smul, add_zero, surfRead, chart_sig0]
  rw [show eMinus (sigTC 0) + s • surfTan sigTC 0 wB +
      (eMinus (sigTC (0 + s • wB)) - eMinus (sigTC 0) - s • surfTan sigTC 0 wB) =
      eMinus (sigTC (0 + s • wB)) by abel]
  exact eMinus_left _

theorem radial_zero_field_end (s : ℝ) :
    TwoChart.S.radialVar gamTC VB s (5 / 2) = gamTC (5 / 2) := by
  obtain ⟨η, L, R, -, -, -, -, -, -, -, hfix⟩ :=
    radialSecondVariation TwoChart.S gamTC univ (fun _ => (0 : StrictC2.E4)) 2 (5 / 2) gamTC_geo
      (by norm_num) (subset_univ _) (fun t _ => by
        have h0 : rep (chartAt StrictC2.E4 (gamTC t)) gamTC (fun _ => (0 : StrictC2.E4)) =
            fun _ => 0 := by funext r; simp [rep]
        rw [h0]; exact contDiffAt_const)
  have h := ((hfix rfl rfl).1 s).2
  simpa [LorentzSpacetimeC2.radialVar, VB_end] using h

theorem surfB_end (s : ℝ) : surfB s (5 / 2) = gamTC (5 / 2) := by
  unfold surfB surfFam surfStartVar
  rw [if_neg (by norm_num), if_neg (by norm_num), normalGeo_TC]
  exact radial_zero_field_end s

theorem corrB_start (ν : ℝ → ℝ) (s : ℝ) (hν : ν 0 = 0) : corrB ν s 0 = sigTC (0 + s • wB) := by
  unfold corrB corrSurfFam chartCorr
  rw [if_pos (by norm_num), hν, chart_sig0]
  simp only [mul_zero, zero_smul, add_zero]
  rw [eMinus_left]; exact surfB_start s

theorem corrB_end (ν : ℝ → ℝ) (s : ℝ) (hν : ν (5 / 2) = 0) : corrB ν s (5 / 2) = gamTC (5 / 2) := by
  unfold corrB corrSurfFam chartCorr
  rw [if_neg (by norm_num), hν]
  simp only [mul_zero, zero_smul, add_zero]
  rw [ePlus_left]; exact surfB_end s

theorem tcCorrectionData : TCCorrectionData := by
  refine ⟨lB_norm_eMinus, lB_norm_ePlus, affine_lB, lB_spacelike, chart_sig0, ?_, ?_,
    fun ν s h0 hb => ⟨corrB_start ν s h0, corrB_end ν s hb⟩⟩
  · intro t ht; rw [eMinus_source]; show (H (gamTC t)) 0 < 1; rw [H_gamTC_time]; linarith [ht.2]
  · intro t ht; rw [ePlus_source]; show -1 < (H (gamTC t)) 0; rw [H_gamTC_time]; linarith [ht.1]

/-! ### N-splice -/

theorem not_affine_lVec (v : StrictC2.E4) :
    ¬ IsAffineAlongAt eMinus ePlus (eMinus (gamTC 2)) lVec v := by
  rintro ⟨U, hU, -, hprop⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set y₀ := eMinus (gamTC 2) with hy₀_def
  have hy₀ : y₀ ∈ U := hball (Metric.mem_ball_self hε)
  have hnorm : ‖lVec‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> norm_num [lVec]
  have hmem : ∀ a : ℝ, |a| < ε → y₀ + a • lVec ∈ U := fun a ha => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |a| * ‖lVec‖ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hnorm (abs_nonneg a)
      _ < ε := by linarith)
  have key : ∀ a : ℝ, |a| < ε → a * y₀ 0 + a ^ 2 / 4 = a * v 1 := by
    intro a ha
    have h := (hprop y₀ hy₀ a (hmem a ha)).2.2
    rw [ePlus_apply, ePlus_apply, eMinus_symm_apply, eMinus_symm_apply, H.apply_symm_apply,
      H.apply_symm_apply] at h
    have h1 := congrFun h 1
    simp [P, lVec, StrictC2.ev, Matrix.vecHead, Matrix.vecTail] at h1
    linear_combination h1
  have k1 := key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have k2 := key (ε / 4) (by rw [abs_of_pos (by linarith)]; linarith)
  have : ε ^ 2 / 32 = 0 := by linear_combination k1 - 2 * k2
  have : 0 < ε ^ 2 / 32 := by positivity
  linarith

theorem splice_mismatch (ν : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0) (hν : ν 2 ≠ 0) :
    chartCorr eMinus (fun _ => gamTC) ν (fun _ => lVec) s 2 ≠
      chartCorr ePlus (fun _ => gamTC) ν (fun _ => DP (H (gamTC 2)) lVec) s 2 := by
  intro h
  have hc : s ^ 2 * ν 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) hν
  have h' := congrArg (fun p => (H p) 1) h
  simp only [chartCorr, eMinus_apply, ePlus_apply, eMinus_symm_apply, ePlus_symm_apply,
    H.apply_symm_apply, H_gamTC, Pinv, P, DP_apply] at h'
  simp [lVec, StrictC2.ev, Matrix.vecHead, Matrix.vecTail] at h'
  have h0 : (s ^ 2 * ν 2) ^ 2 = 0 := by nlinarith [h']
  exact hc (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)

theorem tcNaiveSplice : TCNaiveSplice := ⟨not_affine_lVec, splice_mismatch⟩

/-! ### N-unif -/

/-- (Helper) `∂ₜ A`. -/
noncomputable def aNUt (s t : ℝ) : ℝ :=
  s ^ 2 / 4 - 2 * s ^ 4 * (t ^ 2 * (3 * s ^ 2 - t ^ 2)) / (s ^ 2 + t ^ 2) ^ 3

theorem aNU_zero (t : ℝ) : aNU 0 t = 0 := by simp [aNU]

theorem hasDerivAt_aNU (s t : ℝ) : HasDerivAt (aNU s) (aNUt s t) t := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : aNU 0 = fun _ => 0 := funext aNU_zero
    rw [this]; simpa [aNUt] using hasDerivAt_const t (0 : ℝ)
  · have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs))
    have hd : ∀ r : ℝ, s ^ 2 + r ^ 2 ≠ 0 := fun r => (add_pos_of_pos_of_nonneg hs2 (sq_nonneg r)).ne'
    have h1 : HasDerivAt (fun r : ℝ => s ^ 2 * r / 4) (s ^ 2 * 1 / 4) t :=
      ((hasDerivAt_id t).const_mul (s ^ 2)).div_const 4
    have hn : HasDerivAt (fun r : ℝ => 2 * s ^ 4 * r ^ 3) (2 * s ^ 4 * (↑3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (2 * s ^ 4)
    have hden : HasDerivAt (fun r : ℝ => (s ^ 2 + r ^ 2) ^ 2)
        (↑2 * (s ^ 2 + t ^ 2) ^ (2 - 1) * (↑2 * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_add (s ^ 2)).pow 2
    have h2 := hn.div hden (pow_ne_zero 2 (hd t))
    have h := h1.sub h2
    refine h.congr_deriv ?_
    have := hd t
    simp only [aNUt]
    field_simp
    ring

/-- (Helper) the physical reading and its `t`-velocity. -/
noncomputable def nuPhys (s t : ℝ) : StrictC2.E4 := ![-5 / 4 + t + aNU s t, 0, -5 / 4 + t - aNU s t, 0]

noncomputable def nuVel (s t : ℝ) : StrictC2.E4 := ![1 + aNUt s t, 0, 1 - aNUt s t, 0]

theorem hasDerivAt_nuPhys (s r : ℝ) : HasDerivAt (nuPhys s) (nuVel s r) r := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t + aNU s t) (1 + aNUt s r) r
    exact ((hasDerivAt_id r).const_add (-5 / 4 : ℝ)).add (hasDerivAt_aNU s r)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
    exact hasDerivAt_const r (0 : ℝ)
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t - aNU s t) (1 - aNUt s r) r
    exact ((hasDerivAt_id r).const_add (-5 / 4 : ℝ)).sub (hasDerivAt_aNU s r)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
    exact hasDerivAt_const r (0 : ℝ)

theorem famDensity_famNU (s t : ℝ) :
    famDensity TwoChart.S famNU s t = -4 * aNUt s t := by
  have h := famDensity_phys hasDerivAt_nuPhys s t
  have hfun : famNU = fun s t => H.symm (nuPhys s t) := rfl
  rw [hfun, h, show nuVel s t = ![1 + aNUt s t, 0, 1 - aNUt s t, 0] from rfl, strictC2_g_vec]
  ring

/-- (Helper) `D = s² F(s)` with `F(s) = −1 + 8 t² s² (3 s² − t²)/(s² + t²)³`. -/
noncomputable def fNU (t s : ℝ) : ℝ := -1 + 8 * t ^ 2 * (s ^ 2 * (3 * s ^ 2 - t ^ 2)) / (s ^ 2 + t ^ 2) ^ 3

theorem famDensity_famNU_eq (s t : ℝ) : famDensity TwoChart.S famNU s t = s ^ 2 * fNU t s := by
  rw [famDensity_famNU]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [aNUt, fNU]; ring
  · have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
    have hd : s ^ 2 + t ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg s) ht2).ne'
    simp only [aNUt, fNU]
    field_simp
    ring

theorem coeffs_famNU (t : ℝ) : HasFamCoeffs TwoChart.S famNU t 0 (-2) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hF : ∀ s, HasDerivAt (fNU 0) 0 s := fun s => by
      have : fNU 0 = fun _ => -1 := funext fun r => by simp [fNU]
      rw [this]; exact hasDerivAt_const s _
    obtain ⟨D₁, h1, h2, h3⟩ := coeffs_sq_mul hF continuousAt_const
    refine ⟨D₁, Eventually.of_forall fun s => ?_, h2, ?_⟩
    · have hfun : (fun r => famDensity TwoChart.S famNU r 0) = fun r => r ^ 2 * fNU 0 r :=
        funext fun r => famDensity_famNU_eq r 0
      rw [hfun]; exact h1 s
    · simpa [fNU] using h3
  · have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
    have hd : ∀ r : ℝ, (s : ℝ) → True := fun _ _ => trivial
    have hden : ∀ r : ℝ, (r ^ 2 + t ^ 2) ^ 3 ≠ 0 := fun r =>
      pow_ne_zero 3 (add_pos_of_nonneg_of_pos (sq_nonneg r) ht2).ne'
    have hF : ∀ s, HasDerivAt (fNU t) (deriv (fNU t) s) s := fun s => by
      have : DifferentiableAt ℝ (fNU t) s := by
        unfold fNU
        exact (differentiableAt_const _).add
          (((differentiableAt_const _).mul ((differentiableAt_pow 2).mul
            ((differentiableAt_const _).mul (differentiableAt_pow 2) |>.sub
              (differentiableAt_const _)))).div ((differentiableAt_pow 2).add
                (differentiableAt_const _) |>.pow 3) (hden s))
      exact this.hasDerivAt
    have hc : ContinuousAt (deriv (fNU t)) 0 := by
      have hcd : ContDiff ℝ 1 (fNU t) := by
        unfold fNU
        refine contDiff_const.add ?_
        refine ContDiff.div (by fun_prop) (by fun_prop) fun r => hden r
      exact (hcd.continuous_deriv le_rfl).continuousAt
    obtain ⟨D₁, h1, h2, h3⟩ := coeffs_sq_mul hF hc
    refine ⟨D₁, Eventually.of_forall fun s => ?_, h2, ?_⟩
    · have hfun : (fun r => famDensity TwoChart.S famNU r t) = fun r => r ^ 2 * fNU t r :=
        funext fun r => famDensity_famNU_eq r t
      rw [hfun]; exact h1 s
    · have : fNU t 0 = -1 := by simp [fNU]
      rw [this] at h3; simpa using h3

theorem famNU_zero (t : ℝ) : famNU 0 t = gamTC t := by
  simp [famNU, aNU_zero, gamTC]

theorem famNU_positive (s : ℝ) (hs : s ≠ 0) : 0 < famDensity TwoChart.S famNU s s := by
  rw [famDensity_famNU]
  have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs))
  have h : aNUt s s = -(s ^ 2 / 4) := by
    simp only [aNUt]
    field_simp
    ring
  rw [h]; linarith

theorem tcNoUniformRemainder : TCNoUniformRemainder := by
  refine ⟨famNU_zero, fun t _ => coeffs_famNU t, fun δ hδ => ?_⟩
  set s := min (δ / 2) (1 / 2) with hs_def
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  refine ⟨s, hs0.ne', by rw [abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith),
    s, ⟨hs0.le, le_trans (min_le_right _ _) (by norm_num)⟩, famNU_positive s hs0.ne'⟩

/-! ### N-rev -/

theorem future_not_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) (x : X) (v : E) (h : S.IsFutureVecC2 x v) :
    ¬ (revC2 S).IsFutureVecC2 x v := by
  intro h'
  unfold LorentzSpacetimeC2.IsFutureVecC2 LorentzSpacetimeC2.timeVecC2 at h h'
  simp only [revC2, LorentzSpacetimeC2.met] at h h'
  simp at h'
  linarith

theorem gamTC_future : TwoChart.S.IsFutureVecC2 (gamTC 0) (vel gamTC 0) := by
  have h := (normalBaseNullFuture TwoChart.S 2 sigTC ellTC 0 tcSurfaceData.1).2 tcSurfaceData.2.2.1
  rwa [normalGeo_TC] at h

theorem tcReversedPast : TCReversedPast :=
  ⟨gamTC_future, future_not_rev _ _ _ gamTC_future, fun x v h => future_not_rev _ x v h⟩

/-! ### N-null -/

theorem chartCorr_zero_eMinus (c : ℝ → ℝ → Carrier) (ν : ℝ → ℝ) (L : ℝ → StrictC2.E4) (t : ℝ) :
    chartCorr eMinus c ν L 0 t = c 0 t := by
  simp only [chartCorr]; simp [eMinus_left]

theorem chartCorr_zero_ePlus (c : ℝ → ℝ → Carrier) (ν : ℝ → ℝ) (L : ℝ → StrictC2.E4) (t : ℝ) :
    chartCorr ePlus c ν L 0 t = c 0 t := by
  simp only [chartCorr]; simp [ePlus_left]

theorem corrB_zero (ν : ℝ → ℝ) : corrB ν 0 = gamTC := by
  funext t
  unfold corrB corrSurfFam
  rw [chart_sig0]
  split_ifs
  · rw [chartCorr_zero_eMinus]; exact surfB_zero t
  · rw [chartCorr_zero_ePlus]; exact surfB_zero t

theorem gamTC_null (t : ℝ) : TwoChart.S.gA gamTC (vel gamTC) (vel gamTC) t = 0 := by
  rw [vel_gamTC_fun, gA_ptT rfl rfl, strictC2_g_vec]; ring

theorem tcZeroSliceNull : TCZeroSliceNull := fun ν t _ => by
  refine ⟨congrFun (corrB_zero ν) t, ?_⟩
  show TwoChart.S.gA (corrB ν 0) (vel (corrB ν 0)) (vel (corrB ν 0)) t = 0
  rw [corrB_zero]; exact gamTC_null t

/-! ### N-energy -/

theorem gA_covDA_VB_vel (t : ℝ) :
    TwoChart.S.gA gamTC (TwoChart.S.covDA gamTC VB) (vel gamTC) t = 0 := by
  rw [vel_gamTC_fun, gA_ptT (covDA_VB t) rfl, strictC2_g_vec]; ring

theorem indexDensity_VB_pos (t : ℝ) : 0 < TwoChart.S.indexDensity gamTC VB t := by
  rw [indexDensity_VB, indexDensity_VX]
  have ha := StrictC2.a_pos (-5 / 4 + t)
  have hdd : 0 ≤ StrictC2.dda (-5 / 4 + t) := by unfold StrictC2.dda; positivity
  positivity

theorem ii_indexDensity_VB (a b : ℝ) :
    IntervalIntegrable (TwoChart.S.indexDensity gamTC VB) volume a b := by
  have : TwoChart.S.indexDensity gamTC VB = fun t => TwoChart.S.indexDensity gamTC VX t + 36 / 25 :=
    funext indexDensity_VB
  rw [this]; exact (ii_indexDensity_VX a b).add intervalIntegrable_const

theorem surfaceIndex_B :
    surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) = 5 / 4 * avgB := by
  unfold surfaceIndex
  rw [normalGeo_TC]
  have h := (tcMixedConnection).2.2.2.2.1
  rw [← h]
  unfold LorentzSpacetimeC2.indexForm
  rw [intervalIntegral.integral_add_adjacent_intervals (ii_indexDensity_VB 0 2)
    (ii_indexDensity_VB 2 (5 / 2))]

theorem surfaceIndex_B_neg : surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) < 0 := by
  rw [surfaceIndex_B]; have := (tcMixedConnection).2.2.2.2.2.1; linarith

theorem hV_B : C1Along (normalGeo TwoChart.S sigTC ellTC 0) VB (normalDom TwoChart.S sigTC ellTC 0) := by
  rw [consumerB_hyps.2.1, consumerB_hyps.2.2.1]; exact c1Along_VB

theorem hb_B : (5 / 2 : ℝ) ∈ normalDom TwoChart.S sigTC ellTC 0 := by
  rw [consumerB_hyps.2.2.1]; trivial

theorem surfB_energy_neg : ∃ s₀ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
    surfStartEnergy TwoChart.S sigTC ellTC 0 wB VB VB 1 2 (5 / 2) s < 0 := by
  obtain ⟨-, hbr⟩ := surfaceStartBridge TwoChart.S 2 sigTC ellTC 0 wB consumerB_hyps.1 VB VB 2 (5 / 2)
    hV_B hV_B (by norm_num) (by norm_num) hb_B VB_zero rfl VB_end
  obtain ⟨δ, hvar⟩ := hbr 1 (by norm_num) (by norm_num) consumerB_hyps.2.2.2
  exact neg_energy_of hvar surfaceIndex_B_neg

theorem surfB_coeffs_radial :
    HasFamCoeffs TwoChart.S surfB (9 / 4) 0 (2 * TwoChart.S.indexDensity gamTC VB (9 / 4)) := by
  have h := surfaceDensityIndex TwoChart.S 2 sigTC ellTC 0 wB consumerB_hyps.1 VB VB 1 2 (5 / 2)
    hV_B hV_B (by norm_num) (by norm_num) (by norm_num) hb_B VB_zero rfl VB_end
    consumerB_hyps.2.2.2
  have h3 := h.2.2.1 (9 / 4) ⟨by norm_num, by norm_num⟩
  rw [normalGeo_TC, gA_covDA_VB_vel, mul_zero] at h3
  exact h3

theorem surfB_zero_fun : surfB 0 = gamTC := funext surfB_zero

theorem surfB_density_pos : ∃ s₀ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
    0 < famDensity TwoChart.S surfB s (9 / 4) := by
  obtain ⟨D₁, hD, h0, h2⟩ := surfB_coeffs_radial
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hD
  have hδ' : ∀ s ∈ Ioo (-δ) δ,
      HasDerivAt (fun r => famDensity TwoChart.S surfB r (9 / 4)) (D₁ s) s := fun s hs =>
    hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have hq : 0 < 2 * TwoChart.S.indexDensity gamTC VB (9 / 4) := by
    have := indexDensity_VB_pos (9 / 4); linarith
  obtain ⟨ε, hε, hlt⟩ := Analysis.lt_of_deriv2_pos hδ hδ' h0 hq h2
  have hz : famDensity TwoChart.S surfB 0 (9 / 4) = 0 := by
    show TwoChart.S.gA (surfB 0) (vel (surfB 0)) (vel (surfB 0)) (9 / 4) = 0
    rw [surfB_zero_fun]; exact gamTC_null _
  refine ⟨ε, hε, fun s hs hs' => ?_⟩
  have := hlt s hs hs'
  rw [hz] at this; exact this

theorem tcNegEnergySpacelike : TCNegEnergySpacelike := by
  refine ⟨surfaceIndex_B_neg, surfB_energy_neg, 9 / 4, ⟨by norm_num, by norm_num⟩, ?_,
    surfB_density_pos⟩
  rw [(famSecond_of_coeffs surfB_coeffs_radial).2]
  have := indexDensity_VB_pos (9 / 4); linarith

/-- **All SG-40 direct controls.** -/
theorem sg40Controls : SG40Controls :=
  ⟨tcCorrectionData, tcNaiveSplice, tcNoUniformRemainder, tcReversedPast, tcZeroSliceNull,
    tcNegEnergySpacelike⟩

end SG40Spec.Control

end SingularityLab.Geometry
