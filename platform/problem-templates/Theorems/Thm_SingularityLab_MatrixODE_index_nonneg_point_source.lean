import Mathlib
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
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
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}
variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}
variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

theorem SingularityLab.MatrixODE.index_nonneg_point_source (hSo : IsOpen S) (hSc : IsPreconnected S) (hab : a ≤ b)
    (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVa : V a = 0) (hVb : V b = 0) : 0 ≤ indexForm K V V' a b := by sorry
