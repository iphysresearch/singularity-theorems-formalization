import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude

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

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-- Entrywise derivative of a vector-valued function. -/
def HasVDerivAt (V : ℝ → Fin d → ℝ) (V' : Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => V s i) (V' i) t

variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}







/-- Index-form integrand `|V'|² − ⟨K V, V⟩`. -/
def indexIntegrand (K : Matrix (Fin d) (Fin d) ℝ) (V V' : Fin d → ℝ) : ℝ :=
  V' ⬝ᵥ V' - (K *ᵥ V) ⬝ᵥ V

/-- Index form on `[a,b]`. -/
noncomputable def indexForm (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (V V' : ℝ → Fin d → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, indexIntegrand (K t) (V t) (V' t)



variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}













section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}







end PointSource

end SingularityLab.MatrixODE
