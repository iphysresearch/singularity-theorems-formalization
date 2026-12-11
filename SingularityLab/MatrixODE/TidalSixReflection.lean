import SingularityLab.MatrixODE.TidalSixAffinePositive
import SingularityLab.MatrixODE.TidalHarmonicReflection
import SingularityLab.MatrixODE.SixOrthogonalFullMatrix

/-! Reversal of the actual predetermined six tests.  Whole fields agree before
entrywise derivative uniqueness is used; arbitrary smooth cutoffs are reflected. -/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral

/-- H tensor I2, on the original Fin3 x Fin2 coefficient type. -/
def harmonicSixChange (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix TidalSix TidalSix ℝ :=
  fun i j => if i.2 = j.2 then H i.1 j.1 else 0

theorem harmonicSixChange_transpose (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (harmonicSixChange H)ᵀ = harmonicSixChange Hᵀ := by
  ext i j
  simp [harmonicSixChange, Matrix.transpose_apply, eq_comm]

theorem harmonicSixChange_mul (H J : Matrix (Fin 3) (Fin 3) ℝ) :
    harmonicSixChange (H*J) = harmonicSixChange H * harmonicSixChange J := by
  ext i j
  rcases i with ⟨m, i⟩
  rcases j with ⟨n, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [harmonicSixChange, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two]

theorem harmonicSixChange_one : harmonicSixChange (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  rcases i with ⟨m, i⟩
  rcases j with ⟨n, j⟩
  by_cases hmn : m = n <;> by_cases hij : i = j <;>
    simp [harmonicSixChange, Matrix.one_apply, hmn, hij, Prod.ext_iff]

theorem harmonicSixChange_orthogonal (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : Hᵀ*H = 1) :
    (harmonicSixChange H)ᵀ * harmonicSixChange H = 1 ∧
      harmonicSixChange H * (harmonicSixChange H)ᵀ = 1 := by
  have hT : (harmonicSixChange H)ᵀ * harmonicSixChange H = 1 := by
    rw [harmonicSixChange_transpose, ← harmonicSixChange_mul, hH, harmonicSixChange_one]
  exact ⟨hT, (Matrix.mul_eq_one_comm_of_card_eq TidalSix TidalSix ℝ rfl).mp hT⟩

theorem tidalUnitParameter_reverse {a b : ℝ} (hab : a < b) (t : ℝ) :
    tidalUnitParameter b a t = 1 - tidalUnitParameter a b t := by
  unfold tidalUnitParameter
  field_simp [sub_ne_zero.mpr hab.ne, sub_ne_zero.mpr hab.ne'] <;> ring

theorem finiteTestField_six_reverse (χ : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasis χ b a ω) c t =
      finiteTestField (tidalSixBasis (fun u => χ (1-u)) a b ω)
        (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c) t := by
  ext k
  fin_cases k <;>
    simp [finiteTestField, tidalSixBasis, tidalUnitParameter_reverse hab,
      harmonicSixChange, tidalHarmonicReflection, tidalHarmonic, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      mul_sub, Real.cos_sub, Real.sin_sub] <;> ring

/-- Actual derivatives of the equal whole fields; no independent prime-field assumption. -/
theorem finiteTestField_six_prime_reverse {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ} (hab : a < b)
    (ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasisPrime χ (deriv χ) b a ω) c t =
      finiteTestField (tidalSixBasisPrime (fun u => χ (1-u))
        (deriv (fun u => χ (1-u))) a b ω)
        (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c) t := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun u => χ (1-u)) :=
    hχ.comp (contDiff_const.sub contDiff_id)
  have hr1 : ContDiff ℝ 1 (fun u => χ (1-u)) := hr.of_le (by simp)
  have hd : ∀ s, HasDerivAt χ (deriv χ s) s :=
    fun s => (hχ1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdr : ∀ s, HasDerivAt (fun u => χ (1-u)) (deriv (fun u => χ (1-u)) s) s :=
    fun s => (hr1.differentiable (by simp)).differentiableAt.hasDerivAt
  have heq : finiteTestField (tidalSixBasis χ b a ω) c =
      finiteTestField (tidalSixBasis (fun u => χ (1-u)) a b ω)
        (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c) :=
    funext (finiteTestField_six_reverse χ hab ω c)
  have hl := finiteTestField_deriv (fun i => tidalSixBasis_hasDerivAt hd b a ω i t) c
  have hh := finiteTestField_deriv (fun i => tidalSixBasis_hasDerivAt hdr a b ω i t)
    (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c)
  rw [heq] at hl
  exact funext fun i => (hl i).unique (hh i)

/-- Equality of actual original index integrals after reversing the window. -/
theorem tidalSixMatrix_reverse_quadratic
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ} (hab : a < b)
    (hK : ContinuousOn K (uIcc a b)) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix K χ b a ω *ᵥ c) =
      -((harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c) ⬝ᵥ
        (tidalSixMatrix K (fun u => χ (1-u)) a b ω *ᵥ
          (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c))) := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun u => χ (1-u)) :=
    hχ.comp (contDiff_const.sub contDiff_id)
  have hKr : ContinuousOn K (uIcc b a) := by simpa only [uIcc_comm] using hK
  rw [tidalSixMatrix_quadratic hχ hKr ω c,
    tidalSixMatrix_quadratic hr hK ω (harmonicSixChange (tidalHarmonicReflection ω) *ᵥ c)]
  have hw := funext (finiteTestField_six_reverse χ hab ω c)
  have hp := funext (finiteTestField_six_prime_reverse hχ hab ω c)
  rw [hw, hp]
  exact intervalIntegral.integral_symm a b

/-- Original entrywise integral matrices, recovered from all their actual quadratics. -/
theorem tidalSixMatrix_reverse_window
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ} (hab : a < b)
    (hK : ContinuousOn K (uIcc a b)) (hKs : ∀ t, (K t)ᵀ = K t) (ω : ℝ) :
    tidalSixMatrix K χ b a ω =
      -((harmonicSixChange (tidalHarmonicReflection ω))ᵀ *
        tidalSixMatrix K (fun u => χ (1-u)) a b ω *
          harmonicSixChange (tidalHarmonicReflection ω)) := by
  have hs := tidalSixMatrix_symm hKs (fun u => χ (1-u)) a b ω
  apply matrix_eq_of_symmetric_quadratic
  · exact tidalSixMatrix_symm hKs χ b a ω
  · simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      hs, Matrix.mul_assoc]
  · intro c
    rw [Matrix.neg_mulVec, dotProduct_neg, matrix_quadratic_congruence]
    exact tidalSixMatrix_reverse_quadratic hχ hab hK ω c

/-- Both transformed windows ascend; reflecting arbitrary smooth χ is essential. -/
theorem tidalSixMatrix_comp_affine_neg
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {α a b : ℝ}
    (hα : α < 0) (hab : a < b) (β ω : ℝ)
    (hK : ContinuousOn K (uIcc (α*b+β) (α*a+β)))
    (hKs : ∀ t, (K t)ᵀ = K t) :
    tidalSixMatrix (fun s => α^2 • K (α*s+β)) (fun u => χ (1-u)) a b ω =
      |α| • ((harmonicSixChange (tidalHarmonicReflection ω))ᵀ *
        tidalSixMatrix K χ (α*b+β) (α*a+β) ω *
          harmonicSixChange (tidalHarmonicReflection ω)) := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun u => χ (1-u)) :=
    hχ.comp (contDiff_const.sub contDiff_id)
  have hold : α*b+β < α*a+β := by linarith [mul_lt_mul_of_neg_left hab hα]
  have hrr : (fun u => χ (1-(1-u))) = χ := funext fun u => congrArg χ (by ring)
  have hrev := tidalSixMatrix_reverse_window hr hold hK hKs ω
  change tidalSixMatrix K (fun u => χ (1-u)) (α*a+β) (α*b+β) ω =
    -((harmonicSixChange (tidalHarmonicReflection ω))ᵀ *
      tidalSixMatrix K (fun u => χ (1-(1-u))) (α*b+β) (α*a+β) ω *
        harmonicSixChange (tidalHarmonicReflection ω)) at hrev
  rw [hrr] at hrev
  rw [tidalSixMatrix_comp_affine K (fun u => χ (1-u)) hα.ne hab β ω, hrev,
    abs_of_neg hα, neg_smul, smul_neg]

section PositiveMatrixScale
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_quadratic_smul (A : Matrix ι ι ℝ) (r : ℝ) (c : ι → ℝ) :
    c ⬝ᵥ ((r • A) *ᵥ c) = r * (c ⬝ᵥ (A *ᵥ c)) := by
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem negative_quadratic_pos_smul_iff (A : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    (∃ c, c ⬝ᵥ ((r • A) *ᵥ c) < 0) ↔ ∃ c, c ⬝ᵥ (A *ᵥ c) < 0 := by
  simp only [matrix_quadratic_smul]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    by_contra hn
    exact not_lt_of_ge (mul_nonneg hr.le (le_of_not_gt hn)) hc
  · rintro ⟨c, hc⟩
    exact ⟨c, mul_neg_of_pos_of_neg hr hc⟩
end PositiveMatrixScale

end SingularityLab.MatrixODE
