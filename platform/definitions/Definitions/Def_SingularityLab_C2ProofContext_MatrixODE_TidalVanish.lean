import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm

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



/-- Smooth plateau: `1` on `[-1,1]`, `0` outside `(-2,2)`, values in `[0,1]`. -/
noncomputable def plateau (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 2) * Real.smoothTransition (2 - u)



















/-- Rescaled plateau around `t₀` of half-width `r`. -/
noncomputable def bumpAt (t₀ r t : ℝ) : ℝ := plateau ((t - t₀) / r)

/-- Derivative of the rescaled plateau. -/
noncomputable def bumpAt' (t₀ r t : ℝ) : ℝ := deriv plateau ((t - t₀) / r) / r


































end SingularityLab.MatrixODE
