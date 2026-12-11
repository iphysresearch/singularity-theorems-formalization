import SingularityLab.MatrixODE.TidalHarmonicTests

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix

def tidalHarmonicReflection (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,Real.cos ω,Real.sin ω; 0,Real.sin ω,-Real.cos ω]

theorem tidalHarmonic_reflect (ω u : ℝ) :
    (fun i => tidalHarmonic ω i (1-u)) =
      tidalHarmonicReflection ω *ᵥ (fun i => tidalHarmonic ω i u) := by
  ext i
  fin_cases i <;>
    simp [tidalHarmonic, tidalHarmonicReflection, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, mul_sub, Real.cos_sub, Real.sin_sub] <;> ring

theorem tidalHarmonicReflection_transpose (ω : ℝ) :
    (tidalHarmonicReflection ω)ᵀ = tidalHarmonicReflection ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tidalHarmonicReflection, Matrix.transpose_apply]

theorem tidalHarmonicReflection_transpose_mul (ω : ℝ) :
    (tidalHarmonicReflection ω)ᵀ * tidalHarmonicReflection ω = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tidalHarmonicReflection, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_two] <;> nlinarith [Real.sin_sq_add_cos_sq ω]

theorem tidalHarmonicReflection_mul_transpose (ω : ℝ) :
    tidalHarmonicReflection ω * (tidalHarmonicReflection ω)ᵀ = 1 := by
  simpa only [tidalHarmonicReflection_transpose] using tidalHarmonicReflection_transpose_mul ω

theorem tidalEndpointCutoff_reflect (δ u : ℝ) :
    tidalEndpointCutoff δ (1-u) = tidalEndpointCutoff δ u := by
  unfold tidalEndpointCutoff
  rw [show (1:ℝ)-(1-u)=u by ring]
  exact mul_comm _ _

end SingularityLab.MatrixODE
