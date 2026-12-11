import SingularityLab.MatrixODE.RotatingFixedIndex

/-! Actual partition-of-unity identity for the finite-pulse index form. -/
set_option autoImplicit false
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory

noncomputable def tidalPartitionProfile {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a ap bp : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  a ^ 2 • K - (ap ^ 2 + bp ^ 2) • 1

theorem tidalPartitionProfile_symm {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.transpose = K) (a ap bp : ℝ) :
    (tidalPartitionProfile K a ap bp).transpose = tidalPartitionProfile K a ap bp := by
  simp [tidalPartitionProfile, hK]

theorem tidalPartition_density {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (W P : Fin d → ℝ) {a b ap bp : ℝ}
    (h0 : a ^ 2 + b ^ 2 = 1) (h1 : a * ap + b * bp = 0) :
    indexIntegrand (tidalPartitionProfile K a ap bp) W P =
      indexIntegrand K (a • W) (ap • W + a • P) +
      indexIntegrand 0 (b • W) (bp • W + b • P) := by
  simp only [tidalPartitionProfile, indexIntegrand, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec, Matrix.zero_mulVec,
    sub_dotProduct, smul_dotProduct, dotProduct_smul,
    add_dotProduct, dotProduct_add, zero_dotProduct, smul_eq_mul]
  rw [dotProduct_comm P W]
  linear_combination -(P ⬝ᵥ P) * h0 - 2 * (W ⬝ᵥ P) * h1

/-- Products use the actual ordinary derivatives, with no independent jet data. -/
theorem tidalPartition_fixed_density (K : Matrix (Fin 2) (Fin 2) ℝ)
    (e : Fin 2 → ℝ) {a b f : ℝ → ℝ} (t : ℝ)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t)
    (hf : DifferentiableAt ℝ f t)
    (h0 : a t ^ 2 + b t ^ 2 = 1)
    (h1 : a t * deriv a t + b t * deriv b t = 0) :
    indexIntegrand (tidalPartitionProfile K (a t) (deriv a t) (deriv b t))
        (f t • e) (deriv f t • e) =
      indexIntegrand K ((a t * f t) • e)
        (deriv (fun s => a s * f s) t • e) +
      indexIntegrand 0 ((b t * f t) • e)
        (deriv (fun s => b s * f s) t • e) := by
  rw [deriv_fun_mul ha hf, deriv_fun_mul hb hf]
  convert tidalPartition_density K (f t • e) (deriv f t • e) h0 h1 using 1 <;>
    simp only [smul_smul, add_smul] <;> congr 1 <;> ring

end SingularityLab.MatrixODE
