import SingularityLab.MatrixODE.ScreenOrthogonalIndex

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set

theorem screenSixChange_transpose (O : Matrix (Fin 2) (Fin 2) ℝ) :
    (screenSixChange O)ᵀ = screenSixChange Oᵀ := by
  ext i j
  simp [screenSixChange, Matrix.transpose_apply, eq_comm]

theorem screenSixChange_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    screenSixChange (A*B) = screenSixChange A * screenSixChange B := by
  ext i j
  rcases i with ⟨m, i⟩
  rcases j with ⟨n, j⟩
  fin_cases m <;> fin_cases n <;>
    simp [screenSixChange, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two]

theorem screenSixChange_one : screenSixChange (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  rcases i with ⟨m, i⟩
  rcases j with ⟨n, j⟩
  by_cases hmn : m = n <;> by_cases hij : i = j <;>
    simp [screenSixChange, Matrix.one_apply, hmn, hij, Prod.ext_iff]

theorem screenSixChange_orthogonal (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : Oᵀ*O = 1) :
    (screenSixChange O)ᵀ * screenSixChange O = 1 ∧
      screenSixChange O * (screenSixChange O)ᵀ = 1 := by
  have hT : (screenSixChange O)ᵀ * screenSixChange O = 1 := by
    rw [screenSixChange_transpose, ← screenSixChange_mul, hO, screenSixChange_one]
  exact ⟨hT, (Matrix.mul_eq_one_comm_of_card_eq TidalSix TidalSix ℝ rfl).mp hT⟩

section ArbitraryFiniteIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fin-d helper is not used on the product index type; this is the actual generic lemma. -/
theorem matrix_quadratic_congruence (T A : Matrix ι ι ℝ) (c : ι → ℝ) :
    c ⬝ᵥ ((Tᵀ*A*T)*ᵥc) = (T*ᵥc) ⬝ᵥ (A*ᵥ(T*ᵥc)) := by
  calc
    _ = c ⬝ᵥ (Tᵀ*ᵥ(A*ᵥ(T*ᵥc))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Both transports are explicit: new c maps to T*c, old d maps to T^T*d. -/
theorem negative_quadratic_iff_of_transform (A B T : Matrix ι ι ℝ)
    (hTT : T*Tᵀ = 1)
    (hq : ∀ c, c ⬝ᵥ (A*ᵥc) = (T*ᵥc) ⬝ᵥ (B*ᵥ(T*ᵥc))) :
    (∃ c, c ⬝ᵥ (A*ᵥc) < 0) ↔ ∃ d, d ⬝ᵥ (B*ᵥd) < 0 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨T*ᵥc, ?_⟩
    rw [← hq c]
    exact hc
  · rintro ⟨d, hd⟩
    refine ⟨Tᵀ*ᵥd, ?_⟩
    rw [hq]
    simpa only [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec] using hd

theorem negative_quadratic_witness_ne_zero (A : Matrix ι ι ℝ) {c : ι → ℝ}
    (hc : c ⬝ᵥ (A*ᵥc) < 0) : c ≠ 0 := by
  intro hz
  subst c
  simp at hc

/-- Unit basis and their sums recover a real symmetric matrix; no matrix identity input. -/
theorem matrix_eq_of_symmetric_quadratic (A B : Matrix ι ι ℝ)
    (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hq : ∀ c, c ⬝ᵥ (A*ᵥc) = c ⬝ᵥ (B*ᵥc)) : A = B := by
  have hdiag (i : ι) : A i i = B i i := by
    have h := hq (Pi.single i 1)
    simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using h
  ext i j
  have h := hq (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] at h
  have ha : A j i = A i j := by
    simpa only [Matrix.transpose_apply] using congrArg (fun M : Matrix ι ι ℝ => M i j) hA
  have hb : B j i = B i j := by
    simpa only [Matrix.transpose_apply] using congrArg (fun M : Matrix ι ι ℝ => M i j) hB
  linarith [hdiag i, hdiag j]

end ArbitraryFiniteIndex

/-- Negative directions in the same prescribed six space are equivalent, without symmetry input. -/
theorem tidalSixMatrix_negative_iff_orthogonal
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : Oᵀ*O = 1)
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) (ω : ℝ) :
    (∃ c, c ⬝ᵥ (tidalSixMatrix (fun t => Oᵀ*K t*O) χ a b ω *ᵥc) < 0) ↔
      ∃ d, d ⬝ᵥ (tidalSixMatrix K χ a b ω *ᵥd) < 0 :=
  negative_quadratic_iff_of_transform _ _ (screenSixChange O)
    (screenSixChange_orthogonal O hO).2
    (fun c => tidalSixMatrix_orthogonal_quadratic O hO hχ hK ω c)

/-- The matrices are the original finite integrals. Equality is proved, never used as a definition. -/
theorem tidalSixMatrix_orthogonal_congruence
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : Oᵀ*O = 1)
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) (hKs : ∀ t, (K t)ᵀ = K t) (ω : ℝ) :
    tidalSixMatrix (fun t => Oᵀ*K t*O) χ a b ω =
      (screenSixChange O)ᵀ * tidalSixMatrix K χ a b ω * screenSixChange O := by
  have hs : (tidalSixMatrix K χ a b ω)ᵀ = tidalSixMatrix K χ a b ω :=
    tidalSixMatrix_symm hKs χ a b ω
  apply matrix_eq_of_symmetric_quadratic
  · apply tidalSixMatrix_symm
    intro t
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hKs, Matrix.mul_assoc]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  · intro c
    rw [matrix_quadratic_congruence]
    exact tidalSixMatrix_orthogonal_quadratic O hO hχ hK ω c

end SingularityLab.MatrixODE
