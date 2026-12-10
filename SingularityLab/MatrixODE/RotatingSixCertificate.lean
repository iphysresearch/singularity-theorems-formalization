import SingularityLab.MatrixODE.RotatingCutoffIndex

/-!
An explicit coefficient vector in the six prescribed tests. The phase
shift is fixed by the interval [-1,L+1], and does not depend on Jacobi data.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set

noncomputable def rotatingSixCoefficients (i : TidalSix) : ℝ :=
  ![![1, 0], ![Real.cos 2 / 4, -Real.sin 2 / 4], ![Real.sin 2 / 4, Real.cos 2 / 4]] i.1 i.2

theorem rotatingSixCoefficients_ne_zero : rotatingSixCoefficients ≠ 0 := by
  intro h
  have he := congrFun h (0, 0)
  norm_num [rotatingSixCoefficients] at he

theorem tidalSix_expansion (χ : ℝ → ℝ) (a b ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasis χ a b ω) c t =
      ![χ (tidalUnitParameter a b t) * (c (0, 0) +
          c (1, 0) * Real.cos (ω * tidalUnitParameter a b t) +
          c (2, 0) * Real.sin (ω * tidalUnitParameter a b t)),
        χ (tidalUnitParameter a b t) * (c (0, 1) +
          c (1, 1) * Real.cos (ω * tidalUnitParameter a b t) +
          c (2, 1) * Real.sin (ω * tidalUnitParameter a b t))] := by
  ext i
  fin_cases i <;>
    simp [finiteTestField, tidalSixBasis, tidalHarmonic, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply] <;> ring

theorem rotatingSixTrial_eq {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    finiteTestField (tidalSixBasis (tidalUnitRampCutoff L) (-1) (L + 1) (2 * (L + 2)))
      rotatingSixCoefficients t = rotatingCutoffTrial L t := by
  have hn : L + 2 ≠ 0 := by linarith
  have hd : L + 1 - -1 = L + 2 := by ring
  have ha : 2 * (L + 2) * tidalUnitParameter (-1) (L + 1) t = 2 * t + 2 := by
    unfold tidalUnitParameter
    field_simp [hd, hn]
    <;> ring
  have hc : Real.cos (2 * t) = Real.cos (2 * t + 2) * Real.cos 2 +
      Real.sin (2 * t + 2) * Real.sin 2 := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hs : Real.sin (2 * t) = Real.sin (2 * t + 2) * Real.cos 2 -
      Real.cos (2 * t + 2) * Real.sin 2 := by
    rw [← Real.sin_sub]
    congr 1
    ring
  rw [tidalSix_expansion, tidalUnitRampCutoff_affine hL t, ha]
  ext i
  fin_cases i <;>
    simp [rotatingSixCoefficients, rotatingCutoffTrial, rotatingTrial, hc, hs] <;> ring_nf <;> simp

theorem rotatingSixTrialPrime_eq {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    finiteTestField (tidalSixBasisPrime (tidalUnitRampCutoff L) (deriv (tidalUnitRampCutoff L))
      (-1) (L + 1) (2 * (L + 2))) rotatingSixCoefficients t = rotatingCutoffTrialPrime L t := by
  have hc1 : ContDiff ℝ 1 (tidalUnitRampCutoff L) :=
    (tidalUnitRampCutoff_contDiff L).of_le (by simp)
  have hd : ∀ s, HasDerivAt (tidalUnitRampCutoff L) (deriv (tidalUnitRampCutoff L) s) s :=
    fun s => (hc1.differentiable (by simp)).differentiableAt.hasDerivAt
  have heq : finiteTestField
      (tidalSixBasis (tidalUnitRampCutoff L) (-1) (L + 1) (2 * (L + 2))) rotatingSixCoefficients =
      rotatingCutoffTrial L := funext fun s => rotatingSixTrial_eq hL s
  have hder := finiteTestField_deriv
    (fun i => tidalSixBasis_hasDerivAt hd (-1) (L + 1) (2 * (L + 2)) i t) rotatingSixCoefficients
  rw [heq] at hder
  exact funext fun i => (hder i).unique (rotatingCutoffTrial_hasDerivAt L t i)

/-- A specific nonzero coefficient vector has strictly negative c^T M c. -/
theorem rotatingSixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix rotatingK (tidalUnitRampCutoff (200 * Real.pi))
      (-1) (200 * Real.pi + 1) (2 * (200 * Real.pi + 2)) *ᵥ rotatingSixCoefficients) < 0 := by
  have hL : 0 ≤ 200 * Real.pi := by positivity
  have hk : Continuous rotatingK := by unfold rotatingK rotatingD; fun_prop
  rw [tidalSixMatrix_quadratic (tidalUnitRampCutoff_contDiff (200 * Real.pi))
    hk.continuousOn (2 * (200 * Real.pi + 2)) rotatingSixCoefficients]
  have hw : finiteTestField (tidalSixBasis (tidalUnitRampCutoff (200 * Real.pi))
      (-1) (200 * Real.pi + 1) (2 * (200 * Real.pi + 2))) rotatingSixCoefficients =
      rotatingCutoffTrial (200 * Real.pi) := funext fun t => rotatingSixTrial_eq hL t
  have hp : finiteTestField (tidalSixBasisPrime (tidalUnitRampCutoff (200 * Real.pi))
      (deriv (tidalUnitRampCutoff (200 * Real.pi))) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2))) rotatingSixCoefficients = rotatingCutoffTrialPrime (200 * Real.pi) :=
    funext fun t => rotatingSixTrialPrime_eq hL t
  rw [hw, hp]
  exact rotatingCutoffTrial_index_neg

end SingularityLab.MatrixODE
