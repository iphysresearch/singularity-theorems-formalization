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
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCoreHelpers
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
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
import Theorems.Thm_SingularityLab_Geometry_C2ChartBall_exists_CB_subset_nhds
import Theorems.Thm_SingularityLab_Geometry_C2ChartBall_first_exit
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isClosed_local_causIn
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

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
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



/-- Actual causal reachability includes its stated reflexive alternative. -/
private theorem C2Caus.refl (x : X) : S.C2Caus x x := Or.inl rfl





variable (S)

























end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2ChartBall







variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The centre lies in the chart source; this is read from the proved local data. -/
private theorem center_mem_source (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) : p ∈ e.source := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact hpU.1

/-- Every closed ball strictly smaller than the inner radius is in the actual chart target. -/
private theorem closedBall_sub_target (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : Metric.closedBall (e p) r ⊆ e.target := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  intro y hy
  exact hD.1 (Metric.ball_subset_ball (hriro.trans hroρ) (Metric.closedBall_subset_ball hr hy))

/-- Finite-dimensional compactness is transferred through the actual chart inverse. -/
private theorem isCompact_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (CB e p r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (closedBall_sub_target hcmp hr))

private theorem isCompact_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (SB e p r) :=
  (isCompact_sphere _ _).image_of_continuousOn (e.continuousOn_symm.mono
    (Metric.sphere_subset_closedBall.trans (closedBall_sub_target hcmp hr)))

private theorem isOpen_OB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : IsOpen (OB e p r) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

private theorem OB_sub_CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : OB e p r ⊆ CB e p r :=
  fun x hx => ⟨e x,Metric.ball_subset_closedBall hx.2,e.left_inv hx.1⟩

/-- The actual compact set lies inside the inner comparison domain. -/
private theorem CB_sub_inner (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ri := by
  rintro _ ⟨y,hy,rfl⟩
  have hyt := closedBall_sub_target hcmp hr hy
  refine ⟨e.map_target hyt,?_⟩
  change e (e.symm y) ∈ Metric.ball (e p) ri
  rw [e.right_inv hyt]
  exact Metric.closedBall_subset_ball hr hy

private theorem CB_sub_outer (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ro := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact (CB_sub_inner hcmp hr).trans hUR



private theorem OB_mem_nhds (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : 0 < r) : OB e p r ∈ 𝓝 p :=
  (isOpen_OB e p r).mem_nhds ⟨center_mem_source hcmp,Metric.mem_ball_self hr⟩

private theorem not_mem_OB_of_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {x : X} (hx : x ∈ SB e p r) : x ∉ OB e p r := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro h
  have h' := h.2
  change e (e.symm y) ∈ Metric.ball (e p) r at h'
  rw [e.right_inv (closedBall_sub_target hcmp hr (Metric.sphere_subset_closedBall hy))] at h'
  exact (Metric.mem_sphere.1 hy).not_lt (Metric.mem_ball.1 h')

private theorem SB_center_ne (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ri) {x : X} (hx : x ∈ SB e p r) : x ≠ p := by
  rintro rfl
  exact not_mem_OB_of_SB hcmp hr hx ⟨center_mem_source hcmp,Metric.mem_ball_self hr0⟩





/-- A last entry follows by reversing the real parameter; the spacetime time orientation
and causal definitions are unchanged. -/
private theorem last_entry (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∉ OB e p r) (hb : c b ∈ OB e p r) :
    ∃ t ∈ Ico a b, c t ∈ SB e p r ∧ ∀ u ∈ Icc t b, c u ∈ CB e p r := by
  have hc' : ContinuousOn (fun u => c (-u)) (Icc (-b) (-a)) :=
    hc.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨t,ht,hS,hC⟩ := first_exit hcmp hr (neg_le_neg hab) hc'
    (by simpa using hb) (by simpa using ha)
  refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,hS,fun u hu => ?_⟩
  have h := hC (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  simpa using h

/-- The concrete compact chart ball supplies both closedness and the endpoint-domain condition. -/
private theorem isClosed_causIn_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) :
    IsClosed {q : X × X | q.1 ∈ CB e p r ∧ q.2 ∈ CB e p r ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} :=
  LorentzSpacetimeC2.isClosed_local_causIn hcmp (isCompact_CB hcmp hr).isClosed
    (CB_sub_inner hcmp hr)







end C2ChartBall
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

private theorem IsPWFutureCausalC2.caus_between {c : ℝ → X} {a b s t : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : S.C2Caus (c s) (c t) := by
  rcases hst.lt_or_eq with hst | rfl
  · exact Or.inr ⟨c, s, t, hc.restrict hs.1 hst ht.2, rfl, rfl, fun _ _ => mem_univ _⟩
  · exact C2Caus.refl _











end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}



private theorem c2Caus_mem_jbar {x y : X} (h : S.C2Caus x y) : (x, y) ∈ S.C2JBar := subset_closure h

private theorem isClosed_c2JBar : IsClosed S.C2JBar := isClosed_closure



























end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}















end LorentzSpacetimeC2

/-- Topological cluster helpers used by the actual sphere-exit construction below. -/
private theorem c2_mem_of_mapClusterPt {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) {u : ℕ → Y} {z : Y} (hz : MapClusterPt z atTop u)
    (hu : ∀ n, u n ∈ K) : z ∈ K := by
  by_contra hzK
  exact ((mapClusterPt_iff_frequently.1 hz) Kᶜ (hK.isOpen_compl.mem_nhds hzK)).exists.elim
    (fun n hn => hn (hu n))

private theorem c2_mapClusterPt_fst {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.1 atTop (fun n => (u n).1) := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz (U ×ˢ univ) (prod_mem_nhds hU univ_mem)).mono (fun n hn => hn.1)

private theorem c2_mapClusterPt_snd {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.2 atTop (fun n => (u n).2) := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz (univ ×ˢ U) (prod_mem_nhds univ_mem hU)).mono (fun n hn => hn.2)

private theorem c2_mapClusterPt_prod_left {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (p, z) atTop (fun n => (x n, u n)) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  exact (((mapClusterPt_iff_frequently.1 hz) V hV).and_eventually (hx hU)).mono
    (fun n hn => hUV ⟨hn.2, hn.1⟩)

private theorem c2_mapClusterPt_prod_right {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (z, p) atTop (fun n => (u n, x n)) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1 hW
  exact (((mapClusterPt_iff_frequently.1 hz) V hV).and_eventually (hx hU)).mono
    (fun n hn => hVU ⟨hn.1, hn.2⟩)

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem c2_strongFailure_bad_neighborhood {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ U : Set X, U ∈ 𝓝 p ∧ ∀ V : Set X, V ∈ 𝓝 p → V ⊆ U →
      ∃ (c : ℝ → X) (a b t : ℝ), S.C2CausalCurveOn c a b ∧
        c a ∈ V ∧ c b ∈ V ∧ t ∈ Icc a b ∧ c t ∉ U := by
  classical
  by_contra hno
  apply hfail
  intro U hU
  by_contra hV
  apply hno
  refine ⟨U, hU, ?_⟩
  intro V hVn hVU
  have hnot : ¬ ∀ (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
      c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U := by
    intro hgood
    exact hV ⟨V, hVn, hVU, hgood⟩
  push_neg at hnot
  obtain ⟨c, a, b, hc, ha, hb, t, ht, hout⟩ := hnot
  exact ⟨c, a, b, t, hc, ha, hb, ht, hout⟩

private theorem __p2m_sourceProof_8459bd0158aba64e {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
      (ρ κ ro ri : ℝ) (Φ : E → E → E),
      LocalComparisonAt S e he p ρ κ ro ri Φ ∧ ∃ r : ℝ, 0 < r ∧ r < ri ∧
      ∃ x y : X, x ∈ C2ChartBall.SB e p r ∧ y ∈ C2ChartBall.SB e p r ∧
        S.CausIn (chartBallSet e (e p) ro) p x ∧
        S.CausIn (chartBallSet e (e p) ro) y p ∧
        (x, y) ∈ S.C2JBar ∧ x ≠ p ∧ y ≠ p := by
  classical
  obtain ⟨U, hU, hbad⟩ := c2_strongFailure_bad_neighborhood hfail
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E p)
  obtain ⟨r, hr0, hrri, hCBU⟩ := C2ChartBall.exists_CB_subset_nhds hcmp hU
  have hOBU : C2ChartBall.OB e p r ⊆ U := (C2ChartBall.OB_sub_CB e p r).trans hCBU
  have hsmall : ∀ n : ℕ, C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ⊆
      C2ChartBall.OB e p r := by
    intro n x hx
    exact ⟨hx.1, Metric.ball_subset_ball
      (div_le_self hr0.le (by linarith [n.cast_nonneg (α := ℝ)])) hx.2⟩
  have hcurves : ∀ n : ℕ, ∃ (c : ℝ → X) (a b t : ℝ),
      S.IsPWFutureCausalC2 c a b ∧
      c a ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ∧
      c b ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ∧
      t ∈ Icc a b ∧ c t ∉ C2ChartBall.OB e p r := by
    intro n
    obtain ⟨c, a, b, t, hc, ha, hb, ht, hout⟩ := hbad
      (C2ChartBall.OB e p (r / ((n : ℝ) + 2)))
      (C2ChartBall.OB_mem_nhds hcmp (by positivity)) ((hsmall n).trans hOBU)
    exact ⟨c, a, b, t, hc.2, ha, hb, ht, fun h => hout (hOBU h)⟩
  choose c a b t hc ha hb ht hout using hcurves
  have hex : ∀ n, ∃ te tl, te ∈ Ioc (a n) (t n) ∧ tl ∈ Ico (t n) (b n) ∧
      c n te ∈ C2ChartBall.SB e p r ∧ c n tl ∈ C2ChartBall.SB e p r ∧
      (∀ u ∈ Icc (a n) te, c n u ∈ C2ChartBall.CB e p r) ∧
      ∀ u ∈ Icc tl (b n), c n u ∈ C2ChartBall.CB e p r := by
    intro n
    have hcont := (hc n).continuousOn
    obtain ⟨te, hte, hteS, hteC⟩ := C2ChartBall.first_exit hcmp hrri (ht n).1
      (hcont.mono (Icc_subset_Icc le_rfl (ht n).2)) (hsmall n (ha n)) (hout n)
    obtain ⟨tl, htl, htlS, htlC⟩ := C2ChartBall.last_entry hcmp hrri (ht n).2
      (hcont.mono (Icc_subset_Icc (ht n).1 le_rfl)) (hout n) (hsmall n (hb n))
    exact ⟨te, tl, hte, htl, hteS, htlS, hteC, htlC⟩
  choose te tl hte htl hteS htlS hteC htlC using hex
  have hlim : ∀ {x : ℕ → X},
      (∀ n : ℕ, x n ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2))) →
      Tendsto x atTop (𝓝 p) := by
    intro x hx
    have hec : Tendsto (fun n => e (x n)) atTop (𝓝 (e p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := Metric.mem_ball.1 (hx n).2
      have h2 : r / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h4 : r < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h5 : ε * N ≤ ε * n := mul_le_mul_of_nonneg_left hn' hε.le
        have h6 : ε * (n : ℝ) < ε * (n + 2) :=
          mul_lt_mul_of_pos_left (by linarith) hε
        linarith
      exact h1.trans h2
    have h := (e.continuousAt_symm (e.map_source (mem_chart_source E p))).tendsto.comp hec
    rw [e.left_inv (mem_chart_source E p)] at h
    exact h.congr (fun n => e.left_inv (hx n).1)
  have hxlim := hlim ha
  have hylim := hlim hb
  obtain ⟨xy, hxyS, hxy⟩ :=
    ((C2ChartBall.isCompact_SB hcmp hrri).prod (C2ChartBall.isCompact_SB hcmp hrri)).exists_mapClusterPt
      (f := atTop) (u := fun n => (c n (te n), c n (tl n))) (by
        rw [le_principal_iff, mem_map]
        exact Filter.Eventually.of_forall (fun n => ⟨hteS n, htlS n⟩))
  have hfirst : ∀ n, S.CausIn (chartBallSet e (e p) ro) (c n (a n)) (c n (te n)) := by
    intro n
    exact Or.inr ⟨c n, a n, te n,
      (hc n).restrict le_rfl (hte n).1 ((hte n).2.trans (ht n).2), rfl, rfl,
      fun u hu => C2ChartBall.CB_sub_outer hcmp hrri (hteC n u hu)⟩
  have hlast : ∀ n, S.CausIn (chartBallSet e (e p) ro) (c n (tl n)) (c n (b n)) := by
    intro n
    exact Or.inr ⟨c n, tl n, b n,
      (hc n).restrict ((ht n).1.trans (htl n).1) (htl n).2 le_rfl, rfl, rfl,
      fun u hu => C2ChartBall.CB_sub_outer hcmp hrri (htlC n u hu)⟩
  have hclosed := C2ChartBall.isClosed_causIn_CB hcmp hrri
  have hpx : S.CausIn (chartBallSet e (e p) ro) p xy.1 :=
    (c2_mem_of_mapClusterPt hclosed (c2_mapClusterPt_prod_left hxlim (c2_mapClusterPt_fst hxy))
      (fun n => ⟨C2ChartBall.OB_sub_CB e p r (hsmall n (ha n)),
        hteC n _ ⟨(hte n).1.le, le_rfl⟩, hfirst n⟩)).2.2
  have hyp : S.CausIn (chartBallSet e (e p) ro) xy.2 p :=
    (c2_mem_of_mapClusterPt hclosed (c2_mapClusterPt_prod_right hylim (c2_mapClusterPt_snd hxy))
      (fun n => ⟨htlC n _ ⟨le_rfl, (htl n).2.le⟩,
        C2ChartBall.OB_sub_CB e p r (hsmall n (hb n)), hlast n⟩)).2.2
  have hJ : (xy.1, xy.2) ∈ S.C2JBar := by
    apply c2_mem_of_mapClusterPt isClosed_c2JBar hxy
    intro n
    apply c2Caus_mem_jbar
    exact (hc n).caus_between
      ⟨(hte n).1.le, (hte n).2.trans (ht n).2⟩
      ⟨(ht n).1.trans (htl n).1, (htl n).2.le⟩ ((hte n).2.trans (htl n).1)
  exact ⟨e, he, ρ, κ, ro, ri, Φ, hcmp, r, hr0, hrri, xy.1, xy.2, hxyS.1,
    hxyS.2, hpx, hyp, hJ, C2ChartBall.SB_center_ne hcmp hr0 hrri hxyS.1,
    C2ChartBall.SB_center_ne hcmp hr0 hrri hxyS.2⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_8459bd0158aba64e) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_8459bd0158aba64e
