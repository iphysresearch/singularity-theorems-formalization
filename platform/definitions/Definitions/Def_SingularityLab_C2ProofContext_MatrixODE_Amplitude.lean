import Mathlib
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

open Matrix Finset Filter Topology Set

variable {d : ℕ}

/-- `det A(t) / det A(t₀)`. -/
noncomputable def detRatio (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  (A t).det / (A t₀).det

/-- Volume amplitude `W = exp(log r / d)` (equal to `r^{1/d}` on the branch `r > 0`). -/
noncomputable def amplitude (d : ℕ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (Real.log (detRatio A t₀ t) / d)

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}





















end SingularityLab.MatrixODE
