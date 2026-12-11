import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
open SingularityLab
open SingularityLab.Analysis
open SingularityLab.Analysis.LocalFlowData
variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

theorem SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {t : ℝ} {x : F}
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (hx : x ∈ ball x₀ r) :
    HasFDerivAt (fun p : ℝ × F => α p.2 p.1)
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) (t, x) := by sorry
