import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}

private theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂



end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
private theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc



/-- Continuity of one actual C² causal piece. -/
private theorem CCPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt



/-- A finite piecewise actual C² causal curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureCausalC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureCausalC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => CCPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
private theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb







































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem __p2m_sourceProof_68077cabf16b8087 {R V V' : X → Set X} {F : Finset X}
    (hVo : ∀ i ∈ F, IsOpen (V i)) (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i)
    (hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b → c a ∈ V' i → c b ∈ V' i →
      ∀ t ∈ Icc a b, c t ∈ R i)
    (hV'R : ∀ i ∈ F, V' i ⊆ R i)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b) :
    ∀ (n : ℕ) (G : Finset X), G ⊆ F → G.card ≤ n → ∀ a' ∈ Icc a b,
      (∀ t ∈ Icc a' b, c t ∈ ⋃ i ∈ G, V i) →
      ∃ (m : ℕ) (τ : ℕ → ℝ) (ι : ℕ → X), m ≤ G.card ∧ τ 0 = a' ∧ τ m = b ∧
        (∀ j < m, τ j ≤ τ (j + 1)) ∧
        ∀ j < m, ι j ∈ G ∧ c (τ j) ∈ closure (V (ι j)) ∧ c (τ (j + 1)) ∈ closure (V (ι j)) ∧
          ∀ t ∈ Icc (τ j) (τ (j + 1)), c t ∈ R (ι j) := by
  classical
  have hcc := hc.continuousOn
  intro n
  induction n with
  | zero =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | h
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl, fun j hj => absurd hj (by omega),
        fun j hj => absurd hj (by omega)⟩
    · have := hcov a' ⟨le_rfl, h.le⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hG)] at this
      simp at this
  | succ n ih =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | hab'
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl,
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    obtain ⟨i, hiG, hi⟩ : ∃ i ∈ G, c a' ∈ V i := by
      have := hcov a' ⟨le_rfl, hab'.le⟩
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, h⟩ := this; exact ⟨i, hi, h⟩
    set A := {t | t ∈ Icc a' b ∧ c t ∈ V i}
    have hAne : A.Nonempty := ⟨a', ⟨le_rfl, hab'.le⟩, hi⟩
    have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
    set s := sSup A
    have hs₁ : a' ≤ s := le_csSup hAb ⟨⟨le_rfl, hab'.le⟩, hi⟩
    have hs₂ : s ≤ b := csSup_le hAne fun t ht => ht.1.2
    have hsI : s ∈ Icc a b := ⟨ha'.1.trans hs₁, hs₂⟩
    have hcl : c s ∈ closure (V i) := by
      have hsA : s ∈ closure A := csSup_mem_closure hAne hAb
      have hcw : ContinuousWithinAt c A s :=
        (hcc s hsI).mono fun t ht => ⟨ha'.1.trans ht.1.1, ht.1.2⟩
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) (hcw.mem_closure_image hsA)
    have hseg : ∀ t ∈ Icc a' s, c t ∈ R i := by
      rcases eq_or_lt_of_le hs₁ with heq | hlt
      · intro t ht
        have : t = a' := le_antisymm (heq ▸ ht.2) ht.1
        rw [this]; exact hV'R i (hGF hiG) (hVV' i (hGF hiG) (subset_closure hi))
      · exact hsc i (hGF hiG) c a' s (hc.restrict ha'.1 hlt hs₂)
          (hVV' i (hGF hiG) (subset_closure hi)) (hVV' i (hGF hiG) hcl)
    have hafter : ∀ t ∈ Ioc s b, c t ∉ V i := fun t ht hct =>
      absurd (le_csSup hAb ⟨⟨hs₁.trans ht.1.le, ht.2⟩, hct⟩) (not_le.2 ht.1)
    rcases eq_or_lt_of_le hs₂ with hsb | hsb
    · refine ⟨1, fun j => if j = 0 then a' else b, fun _ => i, Finset.one_le_card.2 ⟨i, hiG⟩,
        by simp, by simp, fun j hj => ?_, fun j hj => ?_⟩
      · have : j = 0 := by omega
        subst this; simp [hab'.le]
      · have : j = 0 := by omega
        subst this
        simp only
        exact ⟨hiG, subset_closure hi, hsb ▸ hcl, fun t ht => hseg t (hsb ▸ ht)⟩
    · -- `c s ∉ V i`
      have hcs : c s ∉ V i := by
        intro hcs
        have hcw : ContinuousWithinAt c (Icc a b) s := hcc s hsI
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          (hcw.preimage_mem_nhdsWithin ((hVo i (hGF hiG)).mem_nhds hcs))
        set t := min b (s + δ / 2)
        have hts : s < t := lt_min hsb (by linarith)
        apply hafter t ⟨hts, min_le_left _ _⟩
        refine hball ⟨?_, ⟨ha'.1.trans (hs₁.trans hts.le), min_le_left _ _⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right b (s + δ / 2)]
      have hcov' : ∀ t ∈ Icc s b, c t ∈ ⋃ j ∈ G.erase i, V j := by
        intro t ht
        have hct := hcov t ⟨hs₁.trans ht.1, ht.2⟩
        simp only [mem_iUnion] at hct ⊢
        obtain ⟨j, hj, hjt⟩ := hct
        refine ⟨j, Finset.mem_erase.2 ⟨fun hji => ?_, hj⟩, hjt⟩
        subst hji
        rcases eq_or_lt_of_le ht.1 with h | h
        · subst h; exact hcs hjt
        · exact hafter t ⟨h, ht.2⟩ hjt
      have hcard : (G.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem hiG]; omega
      obtain ⟨m', τ', ι', hm', hτ0, hτm, hmono, hprop⟩ :=
        ih (G.erase i) ((Finset.erase_subset i G).trans hGF) hcard s hsI hcov'
      refine ⟨m' + 1, fun j => Nat.casesOn (motive := fun _ => ℝ) j a' τ',
        fun j => Nat.casesOn (motive := fun _ => X) j i ι', ?_, rfl, hτm, ?_, ?_⟩
      · have := Finset.card_erase_of_mem hiG (s := G)
        have h1 : 1 ≤ G.card := Finset.one_le_card.2 ⟨i, hiG⟩
        omega
      · intro j hj
        cases j with
        | zero => show a' ≤ τ' 0; rw [hτ0]; exact hs₁
        | succ k => exact hmono k (by omega)
      · intro j hj
        cases j with
        | zero =>
          show i ∈ G ∧ c a' ∈ closure (V i) ∧ c (τ' 0) ∈ closure (V i) ∧
            ∀ t ∈ Icc a' (τ' 0), c t ∈ R i
          rw [hτ0]; exact ⟨hiG, subset_closure hi, hcl, hseg⟩
        | succ k =>
          obtain ⟨h1, h2, h3, h4⟩ := hprop k (by omega)
          exact ⟨(Finset.mem_erase.1 h1).2, h2, h3, h4⟩








end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_68077cabf16b8087) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_68077cabf16b8087
