import SingularityLab.MatrixODE.RotatingTidalProfile
import SingularityLab.MatrixODE.TidalBoundedCutoff

/-!
A prescribed finite cutoff of the rotating trial. All transition costs
are explicit. The trial has zero endpoints, unlike the uncut periodic
trial; its strictly negative finite index is proved here.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral

noncomputable def rotatingCutoffTrial (L t : ℝ) : Fin 2 → ℝ :=
  tidalRampCutoff L t • rotatingTrial t

noncomputable def rotatingCutoffTrialPrime (L t : ℝ) : Fin 2 → ℝ :=
  deriv (tidalRampCutoff L) t • rotatingTrial t + tidalRampCutoff L t • rotatingTrialPrime t

theorem rotatingCutoffTrial_hasDerivAt (L t : ℝ) :
    HasVDerivAt (rotatingCutoffTrial L) (rotatingCutoffTrialPrime L t) t := by
  have hc : HasDerivAt (tidalRampCutoff L) (deriv (tidalRampCutoff L) t) t :=
    (tidalRampCutoff_hasDerivAt L t).congr_deriv (tidalRampCutoff_hasDerivAt L t).deriv.symm
  unfold rotatingCutoffTrial rotatingCutoffTrialPrime
  intro i
  convert hc.mul (rotatingTrial_hasDerivAt t i) using 1 <;> rfl

theorem rotatingCutoffTrial_contDiff (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rotatingCutoffTrial L) := by
  have hv : ContDiff ℝ (⊤ : ℕ∞) rotatingTrial := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [rotatingTrial] <;> fun_prop
  exact (tidalRampCutoff_contDiff L).smul hv

theorem rotatingCutoffTrialPrime_continuous (L : ℝ) : Continuous (rotatingCutoffTrialPrime L) := by
  have hc := (tidalRampCutoff_contDiff L).continuous
  have hc1 : ContDiff ℝ 1 (tidalRampCutoff L) := (tidalRampCutoff_contDiff L).of_le (by simp)
  have hd := hc1.continuous_deriv_one
  have hv : Continuous rotatingTrial := by unfold rotatingTrial; fun_prop
  have hp : Continuous rotatingTrialPrime := by unfold rotatingTrialPrime; fun_prop
  unfold rotatingCutoffTrialPrime
  fun_prop

theorem rotatingCutoff_density (t x p : ℝ) :
    indexIntegrand (rotatingK t) (x • rotatingTrial t)
      (p • rotatingTrial t + x • rotatingTrialPrime t) =
      x ^ 2 * (-3 / 80 - (77 / 80 : ℝ) * Real.cos (2 * t)) +
        p ^ 2 * (17 / 16 + Real.cos (2 * t) / 2) - x * p * Real.sin (2 * t) := by
  simp [indexIntegrand, rotatingK, rotatingD, rotatingTrial, rotatingTrialPrime,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (p ^ 2 / 16 - x ^ 2 * (19 / 80 + Real.cos (2 * t) / 16)) *
    (Real.sin_sq_add_cos_sq (2 * t))

theorem rotatingCutoff_density_bound {t x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : |p| ≤ 2) :
    indexIntegrand (rotatingK t) (x • rotatingTrial t)
      (p • rotatingTrial t + x • rotatingTrialPrime t) ≤ 87 / 8 := by
  have hxs : x ^ 2 ≤ 1 := by nlinarith
  have hps : p ^ 2 ≤ 4 := by obtain ⟨h₁, h₂⟩ := abs_le.1 hp; nlinarith
  have hbase : (-3 / 80 - (77 / 80 : ℝ) * Real.cos (2 * t)) ≤ 1 := by
    linarith [Real.neg_one_le_cos (2 * t)]
  have ha : x ^ 2 * (-3 / 80 - (77 / 80 : ℝ) * Real.cos (2 * t)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hbase (sq_nonneg x)
    nlinarith
  have hn0 : 0 ≤ (17 / 16 : ℝ) + Real.cos (2 * t) / 2 := by
    linarith [Real.neg_one_le_cos (2 * t)]
  have hn1 : (17 / 16 : ℝ) + Real.cos (2 * t) / 2 ≤ 25 / 16 := by
    linarith [Real.cos_le_one (2 * t)]
  have hb : p ^ 2 * (17 / 16 + Real.cos (2 * t) / 2) ≤ 25 / 4 := by
    have h := mul_le_mul hps hn1 hn0 (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith
  have hxp : |x| * |p| ≤ 2 := by
    rw [abs_of_nonneg hx0]
    have h := mul_le_mul hx1 hp (abs_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hcross : |x * p * Real.sin (2 * t)| ≤ 2 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul hxp (Real.abs_sin_le_one (2 * t))
      (abs_nonneg (Real.sin (2 * t))) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  rw [rotatingCutoff_density]
  have hneg := (neg_le_abs (x * p * Real.sin (2 * t))).trans hcross
  nlinarith

theorem rotatingCutoffTrial_density_bound {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    indexIntegrand (rotatingK t) (rotatingCutoffTrial L t) (rotatingCutoffTrialPrime L t) ≤ 87 / 8 :=
  rotatingCutoff_density_bound (tidalRampCutoff_bounds L t).1 (tidalRampCutoff_bounds L t).2
    (tidalRampCutoff_deriv_bound hL t)

theorem rotatingCutoffTrial_core {L t : ℝ} (ht : t ∈ Icc 0 L) :
    indexIntegrand (rotatingK t) (rotatingCutoffTrial L t) (rotatingCutoffTrialPrime L t) =
      indexIntegrand (rotatingK t) (rotatingTrial t) (rotatingTrialPrime t) := by
  simp [rotatingCutoffTrial, rotatingCutoffTrialPrime, tidalRampCutoff_plateau ht,
    tidalRampCutoff_deriv_plateau ht]

theorem rotatingCutoffTrial_index_upper {L : ℝ} (hL : 0 ≤ L) :
    indexForm rotatingK (rotatingCutoffTrial L) (rotatingCutoffTrialPrime L) (-1) (L + 1) ≤
      indexForm rotatingK rotatingTrial rotatingTrialPrime 0 L + 87 / 4 := by
  have hk : Continuous rotatingK := by unfold rotatingK rotatingD; fun_prop
  have hw := (rotatingCutoffTrial_contDiff L).continuous
  have hp := rotatingCutoffTrialPrime_continuous L
  let q : ℝ → ℝ := fun t => indexIntegrand (rotatingK t)
    (rotatingCutoffTrial L t) (rotatingCutoffTrialPrime L t)
  have hq : Continuous q := by unfold q indexIntegrand Matrix.mulVec dotProduct; fun_prop
  have hl : (∫ t in (-1 : ℝ)..0, q t) ≤ 87 / 8 := by
    have h := integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
      (hq.intervalIntegrable (μ := volume) (-1) 0) intervalIntegrable_const
      (fun t _ => rotatingCutoffTrial_density_bound hL t)
    simpa using h
  have hr : (∫ t in L..(L + 1), q t) ≤ 87 / 8 := by
    have h := integral_mono_on (by linarith : L ≤ L + 1)
      (hq.intervalIntegrable (μ := volume) L (L + 1)) intervalIntegrable_const
      (fun t _ => rotatingCutoffTrial_density_bound hL t)
    simpa using h
  have hm : (∫ t in (0 : ℝ)..L, q t) =
      indexForm rotatingK rotatingTrial rotatingTrialPrime 0 L := by
    unfold indexForm
    exact integral_congr fun t ht => rotatingCutoffTrial_core (by rwa [uIcc_of_le hL] at ht)
  have h₁ := integral_add_adjacent_intervals (hq.intervalIntegrable (μ := volume) (-1) 0)
    (hq.intervalIntegrable (μ := volume) 0 L)
  have h₂ := integral_add_adjacent_intervals (hq.intervalIntegrable (μ := volume) (-1) L)
    (hq.intervalIntegrable (μ := volume) L (L + 1))
  change (∫ t in (-1 : ℝ)..(L + 1), q t) ≤ _
  linarith

/-- A quantitative margin, retained for perturbing the same finite test. -/
theorem rotatingCutoffTrial_index_margin :
    indexForm rotatingK (rotatingCutoffTrial (200 * Real.pi))
      (rotatingCutoffTrialPrime (200 * Real.pi)) (-1) (200 * Real.pi + 1) < -3 / 4 := by
  have h := rotatingCutoffTrial_index_upper (L := 200 * Real.pi) (by positivity)
  have hm := rotatingTrial_whole_periods 200
  norm_num at hm
  rw [hm] at h
  nlinarith [Real.pi_gt_three]

/-- The original research length and its explicit strict negative margin. -/
theorem rotatingCutoffTrial_index_neg :
    indexForm rotatingK (rotatingCutoffTrial (200 * Real.pi))
      (rotatingCutoffTrialPrime (200 * Real.pi)) (-1) (200 * Real.pi + 1) < 0 := by
  have h := rotatingCutoffTrial_index_upper (L := 200 * Real.pi) (by positivity)
  have hm := rotatingTrial_whole_periods 200
  norm_num at hm
  rw [hm] at h
  nlinarith [Real.pi_gt_three]

theorem rotatingCutoffTrial_zero_left (L : ℝ) : rotatingCutoffTrial L (-1) = 0 := by
  simp [rotatingCutoffTrial, tidalRampCutoff_zero_left (le_refl (-1))]

theorem rotatingCutoffTrial_zero_right (L : ℝ) : rotatingCutoffTrial L (L + 1) = 0 := by
  simp [rotatingCutoffTrial, tidalRampCutoff_zero_right (le_refl (L + 1))]

end SingularityLab.MatrixODE
