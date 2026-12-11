import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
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

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}





















































/-- A continuous function vanishing outside `[t₀ − 1, t₀ + 1]` has the same integral over any
larger symmetric interval. -/
private theorem __p2m_sourceProof_e8792aefe02c5541 {g : ℝ → ℝ} (hg : Continuous g) {t₀ R : ℝ} (hR : 1 ≤ R)
    (hzero : ∀ t, 1 ≤ |t - t₀| → g t = 0) :
    ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), g t = ∫ t in (t₀ - 1)..(t₀ + 1), g t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (t₀ - 1)) (hi (t₀ - 1) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - 1) (t₀ + 1)) (hi (t₀ + 1) _)]
  have h1 : ∫ t in (t₀ - 2 * R)..(t₀ - 1), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]; · simp
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hzero t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2])
  have h2 : ∫ t in (t₀ + 1)..(t₀ + 2 * R), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]; · simp
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hzero t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  rw [h1, h2, zero_add, add_zero]






end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_e8792aefe02c5541) := @SingularityLab.MatrixODE.__p2m_sourceProof_e8792aefe02c5541
