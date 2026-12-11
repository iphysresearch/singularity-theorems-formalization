import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}

theorem SingularityLab.MatrixODE.sum_indexForm_wide_le {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K) {M : ℝ}
    (hM : ∀ u, |deriv plateau u| ≤ M) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • Pi.single k 1)
      (fun t => bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - plateauQ (fun t => (K t).trace) t₀ R := by sorry
