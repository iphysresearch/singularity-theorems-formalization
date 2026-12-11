import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.Thm_SingularityLab_MatrixODE_plateauQ_comp_affine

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

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}













/-- The averaged condition survives an affine change of parameter (one direction). -/
private theorem PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4 {r : ℝ → ℝ} (hr : PlateauAverageNonneg r) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b) := by
  intro s₀ ε hε
  have hpa : 0 < |a| := abs_pos.2 ha
  obtain ⟨R₀, hR₀1, hR₀⟩ := hr (a * s₀ + b) (ε / |a|) (div_pos hε hpa)
  refine ⟨max 1 (R₀ / |a|), le_max_left _ _, fun R hR => ?_⟩
  have hR' : R₀ ≤ |a| * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hpa] at this; linarith
  have h := hR₀ _ hR'
  rw [plateauQ_comp_affine r ha]
  have : |a| * (-(ε / |a|)) = -ε := by field_simp
  nlinarith















end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4) := @SingularityLab.MatrixODE.PlateauAverageNonneg.__p2m_sourceProof_a4c3b43f911868e4
