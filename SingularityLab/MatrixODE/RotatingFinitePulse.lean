import SingularityLab.MatrixODE.TidalPartitionIndex
import SingularityLab.MatrixODE.RotatingSixCertificate

/-!
A smooth finite pulse selected before solving any Jacobi equation.
The partition is identically (a,b)=(1,0) on a neighborhood of the
negative six-test support. Outside a larger compact interval it is (0,1).
-/
set_option autoImplicit false
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory

noncomputable def rotatingPulseAngle (L t : ℝ) : ℝ :=
  (Real.pi / 2) * (1 - tidalRampCutoff (L + 4) (t + 2))
noncomputable def rotatingPulseA (L t : ℝ) : ℝ := Real.cos (rotatingPulseAngle L t)
noncomputable def rotatingPulseB (L t : ℝ) : ℝ := Real.sin (rotatingPulseAngle L t)
noncomputable def rotatingPulseK (L t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tidalPartitionProfile (rotatingK t) (rotatingPulseA L t)
    (deriv (rotatingPulseA L) t) (deriv (rotatingPulseB L) t)

theorem rotatingPulseAngle_contDiff (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rotatingPulseAngle L) := by
  unfold rotatingPulseAngle
  exact contDiff_const.mul (contDiff_const.sub
    ((tidalRampCutoff_contDiff (L + 4)).comp (contDiff_id.add contDiff_const)))
theorem rotatingPulseA_contDiff (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rotatingPulseA L) :=
  (rotatingPulseAngle_contDiff L).cos
theorem rotatingPulseB_contDiff (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rotatingPulseB L) :=
  (rotatingPulseAngle_contDiff L).sin

theorem rotatingPulseA_deriv (L t : ℝ) :
    deriv (rotatingPulseA L) t = -Real.sin (rotatingPulseAngle L t) *
      deriv (rotatingPulseAngle L) t :=
  (((rotatingPulseAngle_contDiff L).differentiable (by simp)).differentiableAt.hasDerivAt.cos).deriv
theorem rotatingPulseB_deriv (L t : ℝ) :
    deriv (rotatingPulseB L) t = Real.cos (rotatingPulseAngle L t) *
      deriv (rotatingPulseAngle L) t :=
  (((rotatingPulseAngle_contDiff L).differentiable (by simp)).differentiableAt.hasDerivAt.sin).deriv

theorem rotatingPulse_partition (L t : ℝ) :
    rotatingPulseA L t ^ 2 + rotatingPulseB L t ^ 2 = 1 := by
  simpa [rotatingPulseA, rotatingPulseB, add_comm] using
    Real.sin_sq_add_cos_sq (rotatingPulseAngle L t)
theorem rotatingPulse_partition_deriv (L t : ℝ) :
    rotatingPulseA L t * deriv (rotatingPulseA L) t +
      rotatingPulseB L t * deriv (rotatingPulseB L) t = 0 := by
  rw [rotatingPulseA_deriv, rotatingPulseB_deriv]
  unfold rotatingPulseA rotatingPulseB
  ring
theorem rotatingPulse_deriv_squares (L t : ℝ) :
    deriv (rotatingPulseA L) t ^ 2 + deriv (rotatingPulseB L) t ^ 2 =
      deriv (rotatingPulseAngle L) t ^ 2 := by
  rw [rotatingPulseA_deriv, rotatingPulseB_deriv]
  linear_combination (deriv (rotatingPulseAngle L) t) ^ 2 *
    Real.sin_sq_add_cos_sq (rotatingPulseAngle L t)

theorem rotatingPulseAngle_plateau {L t : ℝ} (ht : t ∈ Icc (-2) (L + 2)) :
    rotatingPulseAngle L t = 0 := by
  unfold rotatingPulseAngle
  rw [tidalRampCutoff_plateau (show t + 2 ∈ Icc 0 (L + 4) from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  ring
theorem rotatingPulseAngle_deriv_plateau {L t : ℝ} (ht : t ∈ Icc (-2) (L + 2)) :
    deriv (rotatingPulseAngle L) t = 0 := by
  have hc := (tidalRampCutoff_hasDerivAt (L + 4) (t + 2)).comp t
    ((hasDerivAt_id t).add_const 2)
  have h := ((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul (Real.pi / 2)
  have he : HasDerivAt (rotatingPulseAngle L)
      (-(Real.pi / 2) * tidalRampCutoffPrime (L + 4) (t + 2)) t := by
    convert h using 1 <;> first | rfl | (simp <;> ring)
  rw [he.deriv]
  have hz := tidalRampCutoff_deriv_plateau (show t + 2 ∈ Icc 0 (L + 4) from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [(tidalRampCutoff_hasDerivAt (L + 4) (t + 2)).deriv] at hz
  rw [hz, mul_zero]

theorem rotatingPulseK_plateau {L t : ℝ} (ht : t ∈ Icc (-2) (L + 2)) :
    rotatingPulseK L t = rotatingK t := by
  simp [rotatingPulseK, tidalPartitionProfile, rotatingPulseA_deriv,
    rotatingPulseB_deriv, rotatingPulseA, rotatingPulseAngle_plateau ht,
    rotatingPulseAngle_deriv_plateau ht]

theorem rotatingPulseA_zero_outside {L t : ℝ} (ht : t ≤ -3 ∨ L + 3 ≤ t) :
    rotatingPulseA L t = 0 := by
  have hz : tidalRampCutoff (L + 4) (t + 2) = 0 := by
    rcases ht with ht | ht
    · exact tidalRampCutoff_zero_left (by linarith)
    · exact tidalRampCutoff_zero_right (by linarith)
  simp [rotatingPulseA, rotatingPulseAngle, hz]
theorem rotatingPulseA_hasCompactSupport (L : ℝ) : HasCompactSupport (rotatingPulseA L) := by
  apply HasCompactSupport.intro (K := Icc (-3 : ℝ) (L + 3)) isCompact_Icc
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  exact rotatingPulseA_zero_outside (ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
theorem rotatingPulseB_deriv_hasCompactSupport (L : ℝ) :
    HasCompactSupport (deriv (rotatingPulseB L)) := by
  have he : deriv (rotatingPulseB L) = fun t =>
      rotatingPulseA L t * deriv (rotatingPulseAngle L) t :=
    funext (rotatingPulseB_deriv L)
  rw [he]
  exact (rotatingPulseA_hasCompactSupport L).mul_right

theorem rotatingPulseK_symm (L t : ℝ) : (rotatingPulseK L t).transpose = rotatingPulseK L t :=
  tidalPartitionProfile_symm (rotatingK_symm t) _ _ _
theorem rotatingPulseK_contDiff (L : ℝ) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => rotatingPulseK L t i j) := by
  have ha := rotatingPulseA_contDiff L
  have hap := (contDiff_infty_iff_deriv.mp ha).2
  have hbp := (contDiff_infty_iff_deriv.mp (rotatingPulseB_contDiff L)).2
  fin_cases i <;> fin_cases j <;>
    simp [rotatingPulseK, tidalPartitionProfile, rotatingK, rotatingD] <;> fun_prop

theorem rotatingPulseK_trace (L t : ℝ) :
    (rotatingPulseK L t).trace = -(2 / 5 : ℝ) * rotatingPulseA L t ^ 2 -
      2 * (deriv (rotatingPulseA L) t ^ 2 + deriv (rotatingPulseB L) t ^ 2) := by
  simp [rotatingPulseK, tidalPartitionProfile, Matrix.trace_sub, Matrix.trace_smul,
    rotatingK_trace, Matrix.trace_one]
  ring

theorem rotatingPulseK_continuous (L : ℝ) : Continuous (rotatingPulseK L) :=
  continuous_pi fun i => continuous_pi fun j => (rotatingPulseK_contDiff L i j).continuous

theorem rotatingPulseK_hasCompactSupport (L : ℝ) : HasCompactSupport (rotatingPulseK L) := by
  apply (rotatingPulseA_hasCompactSupport L).mono'
  intro t ht
  by_contra hn
  have ha : rotatingPulseA L t = 0 := image_eq_zero_of_notMem_tsupport hn
  have hap : deriv (rotatingPulseA L) t = 0 := deriv_of_notMem_tsupport hn
  have hbp : deriv (rotatingPulseB L) t = 0 := by
    rw [rotatingPulseB_deriv]
    change rotatingPulseA L t * deriv (rotatingPulseAngle L) t = 0
    rw [ha, zero_mul]
  apply ht
  simp [rotatingPulseK, tidalPartitionProfile, ha, hap, hbp]

theorem rotatingPulse_trace_hasCompactSupport (L : ℝ) :
    HasCompactSupport (fun t => (rotatingPulseK L t).trace) := by
  simpa [Function.comp_def] using
    (rotatingPulseK_hasCompactSupport L).comp_left (g := fun M => M.trace) (by simp)

theorem rotatingPulse_trace_integrable (L : ℝ) :
    Integrable (fun t => (rotatingPulseK L t).trace) := by
  have hc : Continuous (fun t => (rotatingPulseK L t).trace) := by
    convert ((rotatingPulseK_contDiff L 0 0).continuous.add
      (rotatingPulseK_contDiff L 1 1).continuous) using 1
    funext t
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  exact hc.integrable_of_hasCompactSupport (rotatingPulse_trace_hasCompactSupport L)

theorem rotatingPulse_trace_nonpos (L t : ℝ) : (rotatingPulseK L t).trace ≤ 0 := by
  rw [rotatingPulseK_trace]
  nlinarith [sq_nonneg (rotatingPulseA L t), sq_nonneg (deriv (rotatingPulseA L) t),
    sq_nonneg (deriv (rotatingPulseB L) t)]

theorem rotatingPulse_trace_total_neg {L : ℝ} (hL : 0 ≤ L) :
    (∫ t : ℝ, (rotatingPulseK L t).trace) < 0 := by
  have hc : Continuous (fun t => -(rotatingPulseK L t).trace) := by
    convert ((rotatingPulseK_contDiff L 0 0).continuous.add
      (rotatingPulseK_contDiff L 1 1).continuous).neg using 1
    funext t
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hs : HasCompactSupport (fun t => -(rotatingPulseK L t).trace) :=
    (rotatingPulse_trace_hasCompactSupport L).neg
  have ha : rotatingPulseA L 0 = 1 := by
    unfold rotatingPulseA
    rw [rotatingPulseAngle_plateau (show (0 : ℝ) ∈ Icc (-2) (L + 2) by
      constructor <;> linarith)]
    exact Real.cos_zero
  have hz : -(rotatingPulseK L 0).trace ≠ 0 := by
    rw [rotatingPulseK_trace, ha]
    nlinarith [sq_nonneg (deriv (rotatingPulseA L) 0), sq_nonneg (deriv (rotatingPulseB L) 0)]
  have hp : 0 < ∫ t : ℝ, -(rotatingPulseK L t).trace :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs
    (fun t => neg_nonneg.mpr (rotatingPulse_trace_nonpos L t)) hz
  rw [MeasureTheory.integral_neg] at hp
  linarith

/-- The SAME prescribed six coefficients survive the smooth finite pulse. -/
theorem rotatingPulseSixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix (rotatingPulseK (200 * Real.pi))
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) *ᵥ rotatingSixCoefficients) < 0 := by
  have hm : tidalSixMatrix (rotatingPulseK (200 * Real.pi))
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) = tidalSixMatrix rotatingK
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) := by
    ext i j
    unfold tidalSixMatrix finiteTidalMatrix
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (-1 : ℝ) ≤ 200 * Real.pi + 1 by linarith [Real.pi_gt_three])] at ht
    dsimp only
    rw [rotatingPulseK_plateau (show t ∈ Icc (-2) (200 * Real.pi + 2) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  rw [hm]
  exact rotatingSixMatrix_negative

end SingularityLab.MatrixODE
