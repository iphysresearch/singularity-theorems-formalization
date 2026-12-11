import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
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
open Matrix Finset Filter Topology Set
variable {d : ℕ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}

theorem SingularityLab.MatrixODE.matrix_budget_focusing {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {t₁ κ : ℝ} {a : ℝ → ℝ} (hd : 0 < d) (hsub : Icc t₀ t₁ ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ContinuousOn (fun t => (K t).trace) (Icc t₀ t₁))
    (h0 : (A t₀).det ≠ 0) (hW0 : wronskian (A t₀) (P t₀) = 0)
    (hθ0 : theta (A t₀) (P t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ (K t).trace)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (A t).det = 0 := by sorry
