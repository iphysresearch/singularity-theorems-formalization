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

theorem SingularityLab.Analysis.exists_c1_flow {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ V : Set F, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ W ∧ ∃ Φ : ℝ × F → F,
      (∀ z ∈ V, Φ (t₀, z) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        Φ (t, z) ∈ W ∧ HasDerivAt (fun τ => Φ (τ, z)) (f (Φ (t, z))) t) ∧
      ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, ∀ (σ : ℝ → F) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (fderiv ℝ (fun q => Φ (t, q)) z) z) ∧
      ContinuousOn (fun p : ℝ × F => fderiv ℝ (fun q => Φ (p.1, q)) p.2)
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, fderiv ℝ (fun q => Φ (t₀, q)) z = ContinuousLinearMap.id ℝ F) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : F,
        HasDerivAt (fun τ => fderiv ℝ (fun q => Φ (τ, q)) z h)
          (fderiv ℝ f (Φ (t, z)) (fderiv ℝ (fun q => Φ (t, q)) z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : F), fderiv ℝ Φ p (δ, h) = δ • f (Φ p) + fderiv ℝ (fun q => Φ (p.1, q)) p.2 h) := by sorry
