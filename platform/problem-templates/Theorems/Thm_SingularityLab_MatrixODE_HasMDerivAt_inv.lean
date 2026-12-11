import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus

set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
open SingularityLab
open SingularityLab.MatrixODE
open SingularityLab.MatrixODE.HasMDerivAt
variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}

theorem SingularityLab.MatrixODE.HasMDerivAt.inv (hA : HasMDerivAt A A' t) (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by sorry
