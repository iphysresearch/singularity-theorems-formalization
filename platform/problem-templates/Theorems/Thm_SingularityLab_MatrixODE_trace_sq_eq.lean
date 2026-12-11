import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology
variable {d : ℕ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

theorem SingularityLab.MatrixODE.trace_sq_eq (hd : (d : ℝ) ≠ 0) {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB : (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀) :
    (expTensor A₀ P₀ * expTensor A₀ P₀).trace =
      theta A₀ P₀ ^ 2 / d + frobSq (shear A₀ P₀) := by sorry
