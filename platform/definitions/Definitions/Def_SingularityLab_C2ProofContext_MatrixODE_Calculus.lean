import Mathlib




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise derivative of a matrix-valued function. -/
def HasMDerivAt (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t

namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}































end HasMDerivAt

end SingularityLab.MatrixODE
