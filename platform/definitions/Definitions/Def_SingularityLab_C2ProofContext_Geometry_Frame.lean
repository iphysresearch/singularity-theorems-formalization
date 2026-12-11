import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curve

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}

theorem dual_linearIndependent (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h := congrArg (B (b' a)) hc
  simp only [map_sum, map_smul, smul_eq_mul, hdual, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

/-- The basis given by a frame with a dual frame. -/
noncomputable def dualBasis (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) : Module.Basis (Fin (m + 1)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (dual_linearIndependent hdual) (by simp [hdim])









end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

















end Pointwise





























end LorentzMetric

end SingularityLab.Geometry
