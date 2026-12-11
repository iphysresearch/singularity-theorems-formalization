import Mathlib




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}

/-- Expansion tensor `B = P A⁻¹`. -/
noncomputable def expTensor (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := P * A⁻¹

/-- Expansion `θ = tr B`. -/
noncomputable def theta (A P : Matrix (Fin d) (Fin d) ℝ) : ℝ := (expTensor A P).trace









variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}



























end SingularityLab.MatrixODE
