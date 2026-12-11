import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}





/-- Shear `Σ = B − (θ/d) I`. -/
noncomputable def shear (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  expTensor A P - (theta A P / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Squared Frobenius norm. -/
def frobSq (S : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, S i j ^ 2



/-- Wronskian `Aᵀ P − Pᵀ A`. -/
def wronskian (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Aᵀ * P - Pᵀ * A

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}



























end SingularityLab.MatrixODE
