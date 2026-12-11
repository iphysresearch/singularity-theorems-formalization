import SingularityLab.MatrixODE.IndexForm

/-!
Finite, predetermined test spaces for the actual tidal index form.
The entries are ordinary integrals of the bilinear density. No Jacobi
solution, conjugate point, eigenvalue or negative direction is a field of
the test space. Geometry is connected in a separate module.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE
open Matrix Finset Set MeasureTheory intervalIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A constant linear combination of explicitly supplied test functions. -/
noncomputable def finiteTestField (φ : ι → ℝ → Fin d → ℝ) (c : ι → ℝ)
    (t : ℝ) : Fin d → ℝ := ∑ i, c i • φ i t

/-- The real bilinear index density; its diagonal is `indexIntegrand`. -/
def tidalPair (K : Matrix (Fin d) (Fin d) ℝ) (v w p q : Fin d → ℝ) : ℝ :=
  p ⬝ᵥ q - (K *ᵥ v) ⬝ᵥ w

/-- A finite real matrix obtained by integrating each actual density. -/
noncomputable def finiteTidalMatrix (K : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (φ φ' : ι → ℝ → Fin d → ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ t in a..b, tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t)

theorem tidalPair_symm {K : Matrix (Fin d) (Fin d) ℝ} (hK : Kᵀ = K)
    (v w p q : Fin d → ℝ) : tidalPair K v w p q = tidalPair K w v q p := by
  unfold tidalPair
  rw [symm_dot hK, dotProduct_comm v, dotProduct_comm p]

theorem finiteTidalMatrix_symm {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ t, (K t)ᵀ = K t) (φ φ' : ι → ℝ → Fin d → ℝ) (a b : ℝ) :
    (finiteTidalMatrix K φ φ' a b)ᵀ = finiteTidalMatrix K φ φ' a b := by
  ext i j
  exact intervalIntegral.integral_congr fun t _ => tidalPair_symm (hK t) _ _ _ _

theorem finiteTestField_deriv {φ φ' : ι → ℝ → Fin d → ℝ} {t : ℝ}
    (hφ : ∀ i, HasVDerivAt (φ i) (φ' i t) t) (c : ι → ℝ) :
    HasVDerivAt (finiteTestField φ c) (finiteTestField φ' c t) t := by
  intro k
  simp only [finiteTestField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (hφ i k).const_mul (c i)

theorem finiteTestField_zero {φ : ι → ℝ → Fin d → ℝ} {t : ℝ}
    (hφ : ∀ i, φ i t = 0) (c : ι → ℝ) : finiteTestField φ c t = 0 := by
  simp [finiteTestField, hφ]

theorem finiteTestField_density (K : Matrix (Fin d) (Fin d) ℝ)
    (φ φ' : ι → Fin d → ℝ) (c : ι → ℝ) :
    indexIntegrand K (∑ i, c i • φ i) (∑ i, c i • φ' i) =
      ∑ i, ∑ j, c i * c j * tidalPair K (φ i) (φ j) (φ' i) (φ' j) := by
  have hd (u v : ι → Fin d → ℝ) :
      (∑ i, c i • u i) ⬝ᵥ (∑ j, c j • v j) =
        ∑ i, ∑ j, c i * c j * (u i ⬝ᵥ v j) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  simp only [indexIntegrand, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hd, hd, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold tidalPair
    ring

theorem tidalPair_continuousOn {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {v w p q : ℝ → Fin d → ℝ} {s : Set ℝ}
    (hK : ContinuousOn K s) (hv : ContinuousOn v s) (hw : ContinuousOn w s)
    (hp : ContinuousOn p s) (hq : ContinuousOn q s) :
    ContinuousOn (fun t => tidalPair (K t) (v t) (w t) (p t) (q t)) s := by
  unfold tidalPair Matrix.mulVec dotProduct
  fun_prop

/-- Entrywise integration really gives the index of the linear combination.
Continuity is local to the tested interval, not an extra global regularity. -/
theorem finiteTidalMatrix_quadratic {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {φ φ' : ι → ℝ → Fin d → ℝ} {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (uIcc a b))
    (hφ' : ∀ i, ContinuousOn (φ' i) (uIcc a b)) (c : ι → ℝ) :
    c ⬝ᵥ (finiteTidalMatrix K φ φ' a b *ᵥ c) =
      indexForm K (finiteTestField φ c) (finiteTestField φ' c) a b := by
  have hi : ∀ i j, IntervalIntegrable
      (fun t => c i * c j * tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t))
      volume a b := fun i j =>
    ((tidalPair_continuousOn hK (hφ i) (hφ j) (hφ' i) (hφ' j)).const_mul
      (c i * c j)).intervalIntegrable
  simp only [finiteTidalMatrix, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [indexForm, finiteTestField, finiteTestField_density]
  have hout : (∫ t in a..b, ∑ i, ∑ j,
      c i * c j * tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t)) =
      ∑ i, ∫ t in a..b, ∑ j,
        c i * c j * tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t) :=
    intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i t => ∑ j, c i * c j *
        tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t))
      (fun i _ => by
        have hc : ∀ j, ContinuousOn (fun t => c i * c j *
            tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t)) (uIcc a b) :=
          fun j => (tidalPair_continuousOn hK (hφ i) (hφ j)
            (hφ' i) (hφ' j)).const_mul (c i * c j)
        have hr : ContinuousOn (fun t => ∑ j, c i * c j *
            tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t)) (uIcc a b) := by
          fun_prop
        exact hr.intervalIntegrable)
  rw [hout]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j t => c i * c j *
      tidalPair (K t) (φ i t) (φ j t) (φ' i t) (φ' j t)) (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [intervalIntegral.integral_const_mul]
  ring

end SingularityLab.MatrixODE
