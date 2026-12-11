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

theorem SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (hav : PlateauAverageNonneg fun t => (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 := by sorry
