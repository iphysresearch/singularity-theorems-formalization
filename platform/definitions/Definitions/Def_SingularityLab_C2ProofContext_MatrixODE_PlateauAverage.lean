import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



/-- `Q_r(t₀,R) = ∫_{t₀−2R}^{t₀+2R} plateau((t − t₀)/R)² r(t) dt`: the plateau-weighted integral
of `r` (not divided by `R`). -/
noncomputable def plateauQ (r : ℝ → ℝ) (t₀ R : ℝ) : ℝ :=
  ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), bumpAt t₀ R t ^ 2 * r t

/-- **Plateau-average non-negativity** (SG-05 contract §1): for every centre `t₀` and every
`ε > 0` there is `R₀ ≥ 1` such that `Q_r(t₀,R) ≥ −ε` for **all** `R ≥ R₀`. -/
def PlateauAverageNonneg (r : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ plateauQ r t₀ R























end SingularityLab.MatrixODE
