import SingularityLab.MatrixODE.TidalHarmonicTests

/-!
A prescribed smooth step with an explicit derivative bound. It is built
before the tidal matrix is evaluated: normalize a fixed nonnegative bump
whose unit plateau has length one half. No Jacobi data enter this definition.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Set MeasureTheory intervalIntegral

noncomputable def tidalStepDensity (t : ℝ) : ℝ := tidalEndpointCutoff (1 / 4) t

theorem tidalStepDensity_contDiff : ContDiff ℝ (⊤ : ℕ∞) tidalStepDensity :=
  tidalEndpointCutoff_contDiff _

theorem tidalStepDensity_bounds (t : ℝ) : 0 ≤ tidalStepDensity t ∧ tidalStepDensity t ≤ 1 :=
  tidalEndpointCutoff_bounds _ _

theorem tidalStepDensity_plateau {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    tidalStepDensity t = 1 :=
  tidalEndpointCutoff_plateau (by norm_num) ⟨ht.1, by linarith [ht.2]⟩

theorem tidalStepDensity_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tidalStepDensity t = 0 := by
  unfold tidalStepDensity tidalEndpointCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ht (by norm_num)), zero_mul]

theorem tidalStepDensity_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : tidalStepDensity t = 0 := by
  unfold tidalStepDensity tidalEndpointCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show 1 - t ≤ 0 by linarith) (by norm_num)), mul_zero]

noncomputable def tidalStepMass : ℝ := ∫ t in (0 : ℝ)..1, tidalStepDensity t

theorem tidalStepMass_lower : (1 / 2 : ℝ) ≤ tidalStepMass := by
  have hc := tidalStepDensity_contDiff.continuous
  have hm : (∫ t in (1 / 4 : ℝ)..(3 / 4), tidalStepDensity t) = 1 / 2 := by
    calc
      _ = ∫ t in (1 / 4 : ℝ)..(3 / 4), (1 : ℝ) := integral_congr fun t ht =>
        tidalStepDensity_plateau (by rwa [uIcc_of_le (by norm_num)] at ht)
      _ = _ := by norm_num
  have hl : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), tidalStepDensity t :=
    integral_nonneg (by norm_num) fun t _ => (tidalStepDensity_bounds t).1
  have hr : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, tidalStepDensity t :=
    integral_nonneg (by norm_num) fun t _ => (tidalStepDensity_bounds t).1
  have h₁ := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 (1 / 4))
    (hc.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
  have h₂ := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 (3 / 4))
    (hc.intervalIntegrable (μ := volume) (3 / 4) 1)
  unfold tidalStepMass
  linarith

theorem tidalStepMass_pos : 0 < tidalStepMass := lt_of_lt_of_le (by norm_num) tidalStepMass_lower

noncomputable def tidalBoundedStep (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, tidalStepDensity s) / tidalStepMass

theorem tidalBoundedStep_hasDerivAt (t : ℝ) :
    HasDerivAt tidalBoundedStep (tidalStepDensity t / tidalStepMass) t := by
  have hc := tidalStepDensity_contDiff.continuous
  unfold tidalBoundedStep
  exact (integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
    (hc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ _))
    hc.continuousAt).div_const _

theorem tidalBoundedStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) tidalBoundedStep := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv tidalBoundedStep = fun t => tidalStepDensity t / tidalStepMass :=
    funext fun t => (tidalBoundedStep_hasDerivAt t).deriv
  refine ⟨fun t => (tidalBoundedStep_hasDerivAt t).differentiableAt, ?_⟩
  rw [hd]
  exact tidalStepDensity_contDiff.div_const _

theorem tidalBoundedStep_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tidalBoundedStep t = 0 := by
  have hi : (∫ s in (0 : ℝ)..t, tidalStepDensity s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := integral_congr fun s hs =>
        tidalStepDensity_zero_of_nonpos (by rw [uIcc_of_ge ht] at hs; exact hs.2)
      _ = 0 := by simp
  simp [tidalBoundedStep, hi]

theorem tidalBoundedStep_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : tidalBoundedStep t = 1 := by
  have hc := tidalStepDensity_contDiff.continuous
  have hi : (∫ s in (1 : ℝ)..t, tidalStepDensity s) = 0 := by
    calc
      _ = ∫ s in (1 : ℝ)..t, (0 : ℝ) := integral_congr fun s hs =>
        tidalStepDensity_zero_of_one_le (by rw [uIcc_of_le ht] at hs; exact hs.1)
      _ = 0 := by simp
  have hadd := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 t)
  have heq : (∫ s in (0 : ℝ)..t, tidalStepDensity s) = tidalStepMass := by
    rw [← hadd, hi, add_zero]
    rfl
  rw [tidalBoundedStep, heq, div_self tidalStepMass_pos.ne']

theorem tidalBoundedStep_bounds (t : ℝ) : 0 ≤ tidalBoundedStep t ∧ tidalBoundedStep t ≤ 1 := by
  by_cases h₀ : t ≤ 0
  · rw [tidalBoundedStep_zero_of_nonpos h₀]
    norm_num
  by_cases h₁ : 1 ≤ t
  · rw [tidalBoundedStep_one_of_one_le h₁]
    norm_num
  have ht : 0 ≤ t := (lt_of_not_ge h₀).le
  have ht1 : t ≤ 1 := (lt_of_not_ge h₁).le
  have hc := tidalStepDensity_contDiff.continuous
  have hl : 0 ≤ ∫ s in (0 : ℝ)..t, tidalStepDensity s :=
    integral_nonneg ht fun s _ => (tidalStepDensity_bounds s).1
  have hr : 0 ≤ ∫ s in t..(1 : ℝ), tidalStepDensity s :=
    integral_nonneg ht1 fun s _ => (tidalStepDensity_bounds s).1
  have hadd := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t 1)
  unfold tidalBoundedStep
  refine ⟨div_nonneg hl tidalStepMass_pos.le, (div_le_one tidalStepMass_pos).2 ?_⟩
  unfold tidalStepMass
  linarith

theorem tidalBoundedStep_deriv_bounds (t : ℝ) :
    0 ≤ deriv tidalBoundedStep t ∧ deriv tidalBoundedStep t ≤ 2 := by
  rw [(tidalBoundedStep_hasDerivAt t).deriv]
  refine ⟨div_nonneg (tidalStepDensity_bounds t).1 tidalStepMass_pos.le,
    (div_le_iff₀ tidalStepMass_pos).2 ?_⟩
  nlinarith [tidalStepMass_lower, (tidalStepDensity_bounds t).2]

theorem tidalBoundedStep_deriv_zero_of_outside {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    deriv tidalBoundedStep t = 0 := by
  rw [(tidalBoundedStep_hasDerivAt t).deriv]
  rcases ht with ht | ht
  · rw [tidalStepDensity_zero_of_nonpos ht, zero_div]
  · rw [tidalStepDensity_zero_of_one_le ht, zero_div]

/-- Plateau [0,L], transition length one at each end. -/
noncomputable def tidalRampCutoff (L t : ℝ) : ℝ :=
  tidalBoundedStep (t + 1) * tidalBoundedStep (L + 1 - t)

noncomputable def tidalRampCutoffPrime (L t : ℝ) : ℝ :=
  deriv tidalBoundedStep (t + 1) * tidalBoundedStep (L + 1 - t) -
    tidalBoundedStep (t + 1) * deriv tidalBoundedStep (L + 1 - t)

theorem tidalRampCutoff_contDiff (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tidalRampCutoff L) := by
  unfold tidalRampCutoff
  exact (tidalBoundedStep_contDiff.comp (by fun_prop)).mul
    (tidalBoundedStep_contDiff.comp (by fun_prop))

theorem tidalRampCutoff_hasDerivAt (L t : ℝ) :
    HasDerivAt (tidalRampCutoff L) (tidalRampCutoffPrime L t) t := by
  have hd (s : ℝ) : HasDerivAt tidalBoundedStep (deriv tidalBoundedStep s) s :=
    (tidalBoundedStep_hasDerivAt s).congr_deriv (tidalBoundedStep_hasDerivAt s).deriv.symm
  unfold tidalRampCutoff tidalRampCutoffPrime
  convert ((hd (t + 1)).comp t ((hasDerivAt_id t).add_const 1)).mul
    ((hd (L + 1 - t)).comp t ((hasDerivAt_const t (L + 1)).sub (hasDerivAt_id t))) using 1 <;>
    first | rfl | (simp [Function.comp_def] <;> ring)

theorem tidalRampCutoff_bounds (L t : ℝ) :
    0 ≤ tidalRampCutoff L t ∧ tidalRampCutoff L t ≤ 1 := by
  have h₁ := tidalBoundedStep_bounds (t + 1)
  have h₂ := tidalBoundedStep_bounds (L + 1 - t)
  unfold tidalRampCutoff
  exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa using h₂.2)⟩

theorem tidalRampCutoff_plateau {L t : ℝ} (ht : t ∈ Icc 0 L) : tidalRampCutoff L t = 1 := by
  unfold tidalRampCutoff
  rw [tidalBoundedStep_one_of_one_le (show 1 ≤ t + 1 by linarith [ht.1]),
    tidalBoundedStep_one_of_one_le (show 1 ≤ L + 1 - t by linarith [ht.2]), one_mul]

theorem tidalRampCutoff_zero_left {L t : ℝ} (ht : t ≤ -1) : tidalRampCutoff L t = 0 := by
  unfold tidalRampCutoff
  rw [tidalBoundedStep_zero_of_nonpos (show t + 1 ≤ 0 by linarith), zero_mul]

theorem tidalRampCutoff_zero_right {L t : ℝ} (ht : L + 1 ≤ t) : tidalRampCutoff L t = 0 := by
  unfold tidalRampCutoff
  rw [tidalBoundedStep_zero_of_nonpos (show L + 1 - t ≤ 0 by linarith), mul_zero]

theorem tidalRampCutoff_deriv_plateau {L t : ℝ} (ht : t ∈ Icc 0 L) :
    deriv (tidalRampCutoff L) t = 0 := by
  rw [(tidalRampCutoff_hasDerivAt L t).deriv]
  unfold tidalRampCutoffPrime
  rw [tidalBoundedStep_deriv_zero_of_outside (Or.inr (show 1 ≤ t + 1 by linarith [ht.1])),
    tidalBoundedStep_deriv_zero_of_outside (Or.inr (show 1 ≤ L + 1 - t by linarith [ht.2]))]
  ring

theorem tidalRampCutoff_deriv_bound {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    |deriv (tidalRampCutoff L) t| ≤ 2 := by
  rw [(tidalRampCutoff_hasDerivAt L t).deriv]
  unfold tidalRampCutoffPrime
  by_cases ht : t ≤ 0
  · have hs : 1 ≤ L + 1 - t := by linarith
    rw [tidalBoundedStep_one_of_one_le hs,
      tidalBoundedStep_deriv_zero_of_outside (Or.inr hs)]
    simpa [abs_of_nonneg (tidalBoundedStep_deriv_bounds (t + 1)).1] using
      (tidalBoundedStep_deriv_bounds (t + 1)).2
  · have hs : 1 ≤ t + 1 := by linarith
    rw [tidalBoundedStep_one_of_one_le hs,
      tidalBoundedStep_deriv_zero_of_outside (Or.inr hs)]
    simpa [abs_of_nonneg (tidalBoundedStep_deriv_bounds (L + 1 - t)).1] using
      (tidalBoundedStep_deriv_bounds (L + 1 - t)).2

theorem tidalRampCutoff_hasCompactSupport (L : ℝ) : HasCompactSupport (tidalRampCutoff L) := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) (L + 1)) isCompact_Icc
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · exact tidalRampCutoff_zero_left ht.le
  · exact tidalRampCutoff_zero_right ht.le

/-- The same prescribed cutoff in the dimensionless unit interval. -/
noncomputable def tidalUnitRampCutoff (L s : ℝ) : ℝ :=
  tidalBoundedStep ((L + 2) * s) * tidalBoundedStep ((L + 2) * (1 - s))

theorem tidalUnitRampCutoff_contDiff (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tidalUnitRampCutoff L) := by
  unfold tidalUnitRampCutoff
  exact (tidalBoundedStep_contDiff.comp (by fun_prop)).mul
    (tidalBoundedStep_contDiff.comp (by fun_prop))

theorem tidalUnitRampCutoff_zero (L : ℝ) : tidalUnitRampCutoff L 0 = 0 := by
  simp [tidalUnitRampCutoff, tidalBoundedStep_zero_of_nonpos (le_refl 0)]

theorem tidalUnitRampCutoff_one (L : ℝ) : tidalUnitRampCutoff L 1 = 0 := by
  simp [tidalUnitRampCutoff, tidalBoundedStep_zero_of_nonpos (le_refl 0)]

theorem tidalUnitRampCutoff_affine {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    tidalUnitRampCutoff L (tidalUnitParameter (-1) (L + 1) t) = tidalRampCutoff L t := by
  have hn : L + 2 ≠ 0 := by linarith
  have hd : L + 1 - -1 = L + 2 := by ring
  have h₁ : (L + 2) * ((t - -1) / (L + 1 - -1)) = t + 1 := by
    field_simp [hd, hn]
    <;> ring
  have h₂ : (L + 2) * (1 - (t - -1) / (L + 1 - -1)) = L + 1 - t := by
    field_simp [hd, hn]
    <;> ring
  unfold tidalUnitRampCutoff tidalUnitParameter tidalRampCutoff
  rw [h₁, h₂]

end SingularityLab.MatrixODE
