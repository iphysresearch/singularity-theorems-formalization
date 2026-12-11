import SingularityLab.MatrixODE.TidalHarmonicTests

/-!
The explicit rotating two-dimensional profile. This module is matrix
analysis, not a global-spacetime witness. Its prescribed trial does not use
a Jacobi solution. In particular its exact index average is -3/80.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral

noncomputable def rotatingD (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * s), Real.sin (2 * s); Real.sin (2 * s), -Real.cos (2 * s)]

noncomputable def rotatingK (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotatingD s - (1 / 5 : ℝ) • 1

noncomputable def rotatingTrial (s : ℝ) : Fin 2 → ℝ :=
  ![1 + Real.cos (2 * s) / 4, Real.sin (2 * s) / 4]

noncomputable def rotatingTrialPrime (s : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin (2 * s) / 2, Real.cos (2 * s) / 2]

theorem rotatingD_symm (s : ℝ) : (rotatingD s)ᵀ = rotatingD s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotatingD]

theorem rotatingK_symm (s : ℝ) : (rotatingK s)ᵀ = rotatingK s := by
  simp [rotatingK, rotatingD_symm]

theorem rotatingD_sq (s : ℝ) : rotatingD s * rotatingD s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatingD, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq (2 * s)]

theorem rotatingK_trace (s : ℝ) : (rotatingK s).trace = -2 / 5 := by
  simp [rotatingK, rotatingD, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem rotatingTrial_hasDerivAt (s : ℝ) :
    HasVDerivAt rotatingTrial (rotatingTrialPrime s) s := by
  intro i
  fin_cases i
  · change HasDerivAt (fun t => 1 + Real.cos (2 * t) / 4)
      (-Real.sin (2 * s) / 2) s
    convert ((((hasDerivAt_id s).const_mul 2).cos).div_const 4).const_add 1 using 1 <;>
      first | rfl | (simp <;> ring)
  · change HasDerivAt (fun t => Real.sin (2 * t) / 4) (Real.cos (2 * s) / 2) s
    convert (((hasDerivAt_id s).const_mul 2).sin).div_const 4 using 1 <;>
      first | rfl | (simp <;> ring)

/-- Pointwise identity; its mean is negative despite the negative trace. -/
theorem rotatingTrial_density (s : ℝ) :
    indexIntegrand (rotatingK s) (rotatingTrial s) (rotatingTrialPrime s) =
      -3 / 80 - (77 / 80 : ℝ) * Real.cos (2 * s) := by
  simp [indexIntegrand, rotatingK, rotatingD, rotatingTrial, rotatingTrialPrime,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(19 / 80 + Real.cos (2 * s) / 16) *
    (Real.sin_sq_add_cos_sq (2 * s))

noncomputable def rotatingPrimitive (s : ℝ) : ℝ :=
  -(3 / 80 : ℝ) * s - (77 / 160 : ℝ) * Real.sin (2 * s)

theorem rotatingPrimitive_hasDerivAt (s : ℝ) :
    HasDerivAt rotatingPrimitive (-3 / 80 - (77 / 80 : ℝ) * Real.cos (2 * s)) s := by
  unfold rotatingPrimitive
  convert ((hasDerivAt_id s).const_mul (-(3 / 80 : ℝ))).sub
    ((((hasDerivAt_id s).const_mul 2).sin).const_mul (77 / 160 : ℝ)) using 1 <;>
      first | rfl | (simp <;> ring)

theorem rotatingTrial_index (a b : ℝ) :
    indexForm rotatingK rotatingTrial rotatingTrialPrime a b =
      rotatingPrimitive b - rotatingPrimitive a := by
  unfold indexForm
  simp_rw [rotatingTrial_density]
  exact integral_eq_sub_of_hasDerivAt (fun s _ => rotatingPrimitive_hasDerivAt s)
    ((by fun_prop : Continuous (fun s : ℝ => -3 / 80 - (77 / 80 : ℝ) *
      Real.cos (2 * s))).intervalIntegrable a b)

theorem rotatingTrial_whole_periods (n : ℕ) :
    indexForm rotatingK rotatingTrial rotatingTrialPrime 0 ((n : ℝ) * Real.pi) =
      -(3 / 80 : ℝ) * ((n : ℝ) * Real.pi) := by
  have hs : Real.sin (2 * ((n : ℝ) * Real.pi)) = 0 := by
    have heq : (2 : ℝ) * ((n : ℝ) * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [heq, Real.sin_nat_mul_pi]
  rw [rotatingTrial_index]
  simp [rotatingPrimitive, hs]

theorem rotatingTrial_period_average {n : ℕ} (hn : 0 < n) :
    indexForm rotatingK rotatingTrial rotatingTrialPrime 0 ((n : ℝ) * Real.pi) /
      ((n : ℝ) * Real.pi) = -(3 / 80 : ℝ) := by
  rw [rotatingTrial_whole_periods]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero)

/-- A strictly positive scalar supersolution for every translate of the
fixed-direction Hill operator. Its analytic use is proved separately. -/
noncomputable def rotatingSupersolution (s : ℝ) : ℝ :=
  1 + Real.cos (2 * s) / 4 + Real.cos (4 * s) / 128

noncomputable def rotatingSupersolutionPrime (s : ℝ) : ℝ :=
  -Real.sin (2 * s) / 2 - Real.sin (4 * s) / 32

noncomputable def rotatingSupersolutionSecond (s : ℝ) : ℝ :=
  -Real.cos (2 * s) - Real.cos (4 * s) / 8

theorem rotatingSupersolution_hasDerivAt (s : ℝ) :
    HasDerivAt rotatingSupersolution (rotatingSupersolutionPrime s) s := by
  unfold rotatingSupersolution rotatingSupersolutionPrime
  convert (((((hasDerivAt_id s).const_mul 2).cos).div_const 4).const_add 1).add
    ((((hasDerivAt_id s).const_mul 4).cos).div_const 128) using 1 <;>
      first | rfl | (simp <;> ring)

theorem rotatingSupersolutionPrime_hasDerivAt (s : ℝ) :
    HasDerivAt rotatingSupersolutionPrime (rotatingSupersolutionSecond s) s := by
  unfold rotatingSupersolutionPrime rotatingSupersolutionSecond
  convert (((((hasDerivAt_id s).const_mul 2).sin).neg).div_const 2).sub
    ((((hasDerivAt_id s).const_mul 4).sin).div_const 32) using 1 <;>
      first | rfl | (simp <;> ring)

theorem rotatingSupersolution_bounds (s : ℝ) :
    (95 / 128 : ℝ) ≤ rotatingSupersolution s ∧ rotatingSupersolution s ≤ 161 / 128 := by
  unfold rotatingSupersolution
  constructor <;> nlinarith [Real.neg_one_le_cos (2 * s), Real.cos_le_one (2 * s),
    Real.neg_one_le_cos (4 * s), Real.cos_le_one (4 * s)]

theorem rotatingSupersolution_pos (s : ℝ) : 0 < rotatingSupersolution s :=
  lt_of_lt_of_le (by norm_num) (rotatingSupersolution_bounds s).1

noncomputable def rotatingResidual (s : ℝ) : ℝ :=
  -rotatingSupersolutionSecond s + ((1 / 5 : ℝ) - Real.cos (2 * s)) * rotatingSupersolution s

theorem rotatingResidual_formula (s : ℝ) :
    rotatingResidual s = 3 / 40 + Real.cos (2 * s) / 20 + Real.cos (4 * s) / 640 -
      Real.cos (2 * s) * Real.cos (4 * s) / 128 := by
  have hc : Real.cos (4 * s) = 2 * Real.cos (2 * s) ^ 2 - 1 := by
    have heq : (4 : ℝ) * s = 2 * (2 * s) := by ring
    rw [heq, Real.cos_two_mul]
  unfold rotatingResidual rotatingSupersolutionSecond rotatingSupersolution
  linear_combination (1 / 8 : ℝ) * hc

theorem rotatingResidual_lower (s : ℝ) : (1 / 64 : ℝ) ≤ rotatingResidual s := by
  have hm : Real.cos (2 * s) * Real.cos (4 * s) ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * s), Real.sin_sq_add_cos_sq (4 * s),
      sq_nonneg (Real.sin (2 * s)), sq_nonneg (Real.sin (4 * s)),
      sq_nonneg (Real.cos (2 * s) - Real.cos (4 * s))]
  rw [rotatingResidual_formula]
  nlinarith [Real.neg_one_le_cos (2 * s), Real.neg_one_le_cos (4 * s)]

/-- The explicit positive gap needed also for equality-sensitive comparisons. -/
theorem rotatingResidual_ratio_lower (s : ℝ) :
    (2 / 161 : ℝ) ≤ rotatingResidual s / rotatingSupersolution s := by
  apply (le_div_iff₀ (rotatingSupersolution_pos s)).2
  nlinarith [(rotatingSupersolution_bounds s).2, rotatingResidual_lower s]

end SingularityLab.MatrixODE
