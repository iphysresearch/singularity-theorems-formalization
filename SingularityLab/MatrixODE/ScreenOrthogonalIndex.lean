import SingularityLab.MatrixODE.TidalHarmonicTests

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral
variable {d : ℕ}

/-- Algebraic pullback of the actual matrix pairing. No symmetry of K needed. -/
theorem dotProduct_congruence (O K : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ ((Oᵀ * K * O) *ᵥ v) = (O *ᵥ u) ⬝ᵥ (K *ᵥ (O *ᵥ v)) := by
  calc
    _ = u ⬝ᵥ (Oᵀ *ᵥ (K *ᵥ (O *ᵥ v))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem dotProduct_orthogonal_mulVec (O : Matrix (Fin d) (Fin d) ℝ)
    (hO : Oᵀ * O = 1) (u v : Fin d → ℝ) :
    (O *ᵥ u) ⬝ᵥ (O *ᵥ v) = u ⬝ᵥ v := by
  simpa only [Matrix.mul_one, hO, Matrix.one_mulVec] using
    (dotProduct_congruence O 1 u v).symm

theorem tidalPair_orthogonal_conj (O K : Matrix (Fin d) (Fin d) ℝ)
    (hO : Oᵀ * O = 1) (v w p q : Fin d → ℝ) :
    tidalPair (Oᵀ*K*O) v w p q =
      tidalPair K (O*ᵥv) (O*ᵥw) (O*ᵥp) (O*ᵥq) := by
  have hpot : ((Oᵀ*K*O)*ᵥv) ⬝ᵥ w = (K*ᵥ(O*ᵥv)) ⬝ᵥ (O*ᵥw) := by
    calc
      _ = w ⬝ᵥ ((Oᵀ*K*O)*ᵥv) := dotProduct_comm _ _
      _ = (O*ᵥw) ⬝ᵥ (K*ᵥ(O*ᵥv)) := dotProduct_congruence O K w v
      _ = _ := dotProduct_comm _ _
  simp only [tidalPair, hpot, dotProduct_orthogonal_mulVec O hO]

theorem indexIntegrand_orthogonal_conj (O K : Matrix (Fin d) (Fin d) ℝ)
    (hO : Oᵀ * O = 1) (v p : Fin d → ℝ) :
    indexIntegrand (Oᵀ*K*O) v p = indexIntegrand K (O*ᵥv) (O*ᵥp) :=
  tidalPair_orthogonal_conj O K hO v v p p

/-- Equality of actual interval-integral expressions; physical integrability is separate. -/
theorem indexForm_orthogonal_conj (O : Matrix (Fin d) (Fin d) ℝ) (hO : Oᵀ*O = 1)
    (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (W P : ℝ → Fin d → ℝ) (a b : ℝ) :
    indexForm (fun t => Oᵀ*K t*O) W P a b =
      indexForm K (fun t => O*ᵥW t) (fun t => O*ᵥP t) a b := by
  unfold indexForm
  apply intervalIntegral.integral_congr
  intro t _
  exact indexIntegrand_orthogonal_conj O (K t) hO (W t) (P t)

/-- I3 tensor O, explicitly indexed by the real TidalSix=Fin3 x Fin2. -/
def screenSixChange (O : Matrix (Fin 2) (Fin 2) ℝ) : Matrix TidalSix TidalSix ℝ :=
  fun i j => if i.1 = j.1 then O i.2 j.2 else 0

theorem finiteTestField_six_change (O : Matrix (Fin 2) (Fin 2) ℝ)
    (χ : ℝ → ℝ) (a b ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasis χ a b ω) (screenSixChange O *ᵥ c) t =
      O *ᵥ finiteTestField (tidalSixBasis χ a b ω) c t := by
  ext i
  fin_cases i <;>
    simp [finiteTestField, tidalSixBasis, screenSixChange, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

theorem finiteTestField_six_prime_change (O : Matrix (Fin 2) (Fin 2) ℝ)
    (χ χ' : ℝ → ℝ) (a b ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasisPrime χ χ' a b ω) (screenSixChange O *ᵥ c) t =
      O *ᵥ finiteTestField (tidalSixBasisPrime χ χ' a b ω) c t := by
  ext i
  fin_cases i <;>
    simp [finiteTestField, tidalSixBasisPrime, screenSixChange, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- Actual cMc equality: both matrices are the original integrals, not congruence definitions. -/
theorem tidalSixMatrix_orthogonal_quadratic
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : Oᵀ*O = 1)
    {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix (fun t => Oᵀ*K t*O) χ a b ω *ᵥ c) =
      (screenSixChange O *ᵥ c) ⬝ᵥ
        (tidalSixMatrix K χ a b ω *ᵥ (screenSixChange O *ᵥ c)) := by
  have hnew : ContinuousOn (fun t => Oᵀ*K t*O) (uIcc a b) := by fun_prop
  rw [tidalSixMatrix_quadratic hχ hnew ω c,
    tidalSixMatrix_quadratic hχ hK ω (screenSixChange O *ᵥ c),
    indexForm_orthogonal_conj O hO]
  have hw : (fun t => O*ᵥfiniteTestField (tidalSixBasis χ a b ω) c t) =
      finiteTestField (tidalSixBasis χ a b ω) (screenSixChange O *ᵥ c) :=
    funext fun t => (finiteTestField_six_change O χ a b ω c t).symm
  have hp : (fun t => O*ᵥfiniteTestField (tidalSixBasisPrime χ (deriv χ) a b ω) c t) =
      finiteTestField (tidalSixBasisPrime χ (deriv χ) a b ω) (screenSixChange O *ᵥ c) :=
    funext fun t => (finiteTestField_six_prime_change O χ (deriv χ) a b ω c t).symm
  rw [hw, hp]

end SingularityLab.MatrixODE
