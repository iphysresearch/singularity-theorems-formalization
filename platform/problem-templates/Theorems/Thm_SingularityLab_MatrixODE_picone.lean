import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}
variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem SingularityLab.MatrixODE.picone {V' : ℝ → Fin d → ℝ} (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) (hV : HasVDerivAt V (V' t) t) :
    HasDerivAt (fun s => (expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ V s)
      (indexIntegrand (K t) (V t) (V' t) -
        (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)) t := by sorry
