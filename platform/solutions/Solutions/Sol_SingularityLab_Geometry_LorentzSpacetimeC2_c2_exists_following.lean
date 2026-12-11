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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalHorizonBase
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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Caus_trans_chron
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_eventually_left
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_trans_caus
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsPWFutureTimelikeC2_reparam
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2PastTimelikeRay_of_pieces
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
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



private theorem mono (hQQ : ∀ σ a b, Q σ a b → Q' σ a b) (h : PWC2 Q c a b) : PWC2 Q' c a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ (hQQ _ _ _ hσ) heq
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}











/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
private theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb



/-- Restrict a finite piecewise actual C² timelike curve to a strictly shorter closed segment. -/
private theorem IsPWFutureTimelikeC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureTimelikeC2 c s t := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb





















private theorem TLPiece.cc {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) : S.CCPiece σ a b :=
  ⟨h.1, fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
    refine ⟨h1, h2, fun h0 => ?_, h3.le, h4⟩
    simp [gA, h0] at h3⟩

private theorem pw_timelike_causal {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) :
    S.IsPWFutureCausalC2 c a b :=
  PWC2.mono (fun _ _ _ hσ => TLPiece.cc hσ) h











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















private theorem isOpen_c2ChronPast (y : X) : IsOpen {x | S.C2Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact hx.eventually_left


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

private theorem c2TLPiece_chartLine {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p v : E} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, p + t • v ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (p + t • v) v) :
    S.TLPiece (fun t => e.symm (p + t • v)) a b := by
  refine ⟨hab, ?_⟩
  intro t ht
  let c : ℝ → X := fun r => e.symm (p + r • v)
  have hlin : ContDiff ℝ 1 (fun r : ℝ => p + r • v) := by fun_prop
  have htarget := hmem t ht
  have hread : (fun r => e (c r)) =ᶠ[𝓝 t] (fun r => p + r • v) := by
    filter_upwards [hlin.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)] with r hr
    exact e.right_inv hr
  have hsrc : c t ∈ e.source := e.map_target htarget
  have hct : e (c t) = p + t • v := e.right_inv htarget
  have hc : ContinuousAt c t := (e.continuousAt_symm htarget).comp (f := fun r : ℝ => p + r • v)
    hlin.continuous.continuousAt
  have hc1 : ContDiffAt ℝ 1 (fun r => e (c r)) t :=
    hlin.contDiffAt.congr_of_eventuallyEq hread
  have hder : deriv (fun r => e (c r)) t = v := by
    rw [hread.deriv_eq]
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  have hdiff := curveDiffAt_of_c1 he hsrc hc hc1
  have hneg : S.gA c (vel c) (vel c) t < 0 := by
    rw [S.gA_vel_chart hdiff he hsrc, hder, hct]
    exact (hcone t ht).1
  have hv0 : vel (E := E) c t ≠ 0 := by
    intro hzero
    simp [gA, hzero] at hneg
  have htrans : trD (chartAt E (c t)) e (c t) (vel c t) = v :=
    (deriv_chart hdiff he hsrc).symm.trans hder
  refine ⟨hc, contDiffAt_pref_of_chart hc he hsrc hc1, hneg, ?_⟩
  apply (S.isFutureVecC2_iff_chart hneg.le hv0 he hsrc).2
  rw [htrans, hct]
  exact (hcone t ht).2

private theorem exists_c2TimelikeArc_near (x : X) (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ (c : ℝ → X) (h : ℝ), 0 < h ∧ c 0 = x ∧
      (∀ t ∈ Icc (-h) h, c t ∈ U) ∧ S.IsPWFutureTimelikeC2 c (-h) h := by
  let e := chartAt E x
  have he : e ∈ atlas E X := chart_mem_atlas E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hxt : e x ∈ e.target := e.map_source hx
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hx
  rcases hcmp.1 with
    ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hro : 0 < ro := hri.trans_le hriro
  let T₀ := S.timeField e he (e x)
  let c : ℝ → X := fun t => e.symm (e x + t • T₀)
  have hlin : Continuous (fun t : ℝ => e x + t • T₀) := by fun_prop
  have hzero : c 0 = x := by simpa only [c, zero_smul, add_zero] using e.left_inv hx
  have hc0 : ContinuousAt c 0 := by
    have hs : ContinuousAt e.symm (e x + (0 : ℝ) • T₀) := by
      simpa only [zero_smul, add_zero] using e.continuousAt_symm hxt
    exact hs.comp (f := fun t : ℝ => e x + t • T₀) hlin.continuousAt
  have hevR : ∀ᶠ t in 𝓝 (0 : ℝ), e x + t • T₀ ∈ Metric.ball (e x) ro :=
    hlin.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hro))
  have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc0.preimage_mem_nhds (by rw [hzero]; exact hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hevR.and hevU)
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have hseg : ∀ t ∈ Icc (-h) h,
      e x + t • T₀ ∈ Metric.ball (e x) ro ∧ c t ∈ U := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    dsimp [h] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hpiece : S.TLPiece c (-h) h :=
    c2TLPiece_chartLine he (by linarith)
      (fun t ht => hD.1 (Metric.ball_subset_ball hroρ (hseg t ht).1))
      (fun t ht => hT _ (hseg t ht).1)
  exact ⟨c, h, hh, hzero, fun t ht => (hseg t ht).2,
    PWC2.piece c hpiece (fun _ _ => rfl)⟩

variable (S)

/-- Every neighbourhood contains a point in the actual chronological future. -/
private theorem exists_c2Chron_near_future (x : X) :
    ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.C2Chron x y := by
  intro U hU
  obtain ⟨c, h, hh, hzero, hmem, hc⟩ := exists_c2TimelikeArc_near (S := S) x U hU
  refine ⟨c h, hmem h ⟨by linarith, le_rfl⟩, c, 0, h,
    hc.restrict (by linarith) hh le_rfl, hzero, rfl, fun _ _ => mem_univ _⟩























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

private theorem C2PastCausalRay.caus {c : ℝ → X} (hc : S.C2PastCausalRay c)
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) : S.C2Caus (c a) (c b) := by
  rcases hab.lt_or_eq with hab | rfl
  · have ha0 : a < 0 := hab.trans_le hb0
    exact (hc a ha0).caus_between ⟨le_rfl, ha0.le⟩ ⟨hab.le, hb0⟩ hab.le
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















/-- A recurring actual causal ray converges at a point of strong causality. -/
private theorem C2PastCausalRay.tendsto_of_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c) {p : X}
    (hsc : S.C2StronglyCausalAt p) (hfr : ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U) :
    Tendsto c atBot (𝓝 p) := by
  intro U hU
  obtain ⟨V, hV, -, hVc⟩ := hsc U hU
  obtain ⟨t₁, ht₁V, ht₁0⟩ := ((hfr V hV).and_eventually (eventually_le_atBot 0)).exists
  rw [Filter.mem_map, mem_atBot_sets]
  refine ⟨t₁, fun t ht => ?_⟩
  obtain ⟨t₂, ht₂V, ht₂⟩ := ((hfr V hV).and_eventually (eventually_lt_atBot t)).exists
  have hPW : S.IsPWFutureCausalC2 c t₂ t₁ :=
    (hc (t₂ - 1) (by linarith)).restrict (by linarith) (by linarith) ht₁0
  exact hVc c t₂ t₁ ⟨by linarith, hPW⟩ ht₂V ht₁V t ⟨ht₂.le, ht⟩

private theorem C2PastCausalRay.not_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) (p : X) :
    ¬ ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U :=
  fun hfr => hno ⟨p, hc.tendsto_of_frequently (hsc p) hfr⟩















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

private theorem __p2m_sourceProof_aadfae024c1baaff (hsc : S.C2StronglyCausal) {c : ℝ → X}
    (hc : S.C2IsPastInextCausal c) {d : X} (hd : S.C2Chron (c 0) d) :
    ∃ c' : ℝ → X, S.C2IsPastInextTimelike c' ∧ c' 0 = d ∧
      ∀ s ≤ 0, ∃ t ≤ 0, S.C2Chron (c t) (c' s) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hstep : ∀ (k : ℕ) (w : X), ∃ w' : X, S.C2Chron (c (-(k : ℝ))) w →
      S.C2Chron (c (-((k : ℝ) + 1))) w' ∧ S.C2Chron w' w ∧
        dist w' (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := by
    intro k w
    by_cases hw : S.C2Chron (c (-(k : ℝ))) w
    · have hcaus : S.C2Caus (c (-((k : ℝ) + 1))) (c (-(k : ℝ))) :=
        hc.1.caus (by linarith) (by simp)
      have h1 : S.C2Chron (c (-((k : ℝ) + 1))) w := hcaus.trans_chron hw
      have hU : {u | S.C2Chron u w} ∩ Metric.ball (c (-((k : ℝ) + 1))) (1 / ((k : ℝ) + 2)) ∈
          𝓝 (c (-((k : ℝ) + 1))) :=
        Filter.inter_mem ((S.isOpen_c2ChronPast w).mem_nhds h1)
          (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨w', hw'U, hw'⟩ := S.exists_c2Chron_near_future _ _ hU
      exact ⟨w', fun _ => ⟨hw', hw'U.1, hw'U.2⟩⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose F hF using hstep
  set w : ℕ → X := fun k => Nat.rec d (fun k w => F k w) k
  have hw0 : w 0 = d := rfl
  have hwsucc : ∀ k, w (k + 1) = F k (w k) := fun k => rfl
  have hinv : ∀ k : ℕ, S.C2Chron (c (-(k : ℝ))) (w k) := by
    intro k
    induction k with
    | zero => simpa [hw0] using hd
    | succ k ih =>
      rw [hwsucc]; have := (hF k (w k) ih).1; push_cast; exact this
  have hrel : ∀ k : ℕ, S.C2Chron (w (k + 1)) (w k) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.1
  have hdist : ∀ k : ℕ, dist (w (k + 1)) (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.2
  have hpiece : ∀ k : ℕ, ∃ κ : ℝ → X, S.IsPWFutureTimelikeC2 κ (-((k : ℝ) + 1)) (-(k : ℝ)) ∧
      κ (-((k : ℝ) + 1)) = w (k + 1) ∧ κ (-(k : ℝ)) = w k := by
    intro k
    obtain ⟨κ, a, b, hκ, ha, hb, _⟩ := hrel k
    obtain ⟨κ', hκ', h1, h2⟩ := hκ.reparam (show -((k : ℝ) + 1) < -(k : ℝ) by linarith)
    exact ⟨κ', hκ', h1.trans ha, h2.trans hb⟩
  choose κ hκ hκa hκb using hpiece
  have hmatch : ∀ k : ℕ, κ (k + 1) (-((k : ℝ) + 1)) = κ k (-((k : ℝ) + 1)) := fun k => by
    have := hκb (k + 1); push_cast at this; rw [this, hκa]
  obtain ⟨heq, hray⟩ := c2PastTimelikeRay_of_pieces κ hκ hmatch
  set c' : ℝ → X := fun t => κ ⌊-t⌋₊ t
  have hc'k : ∀ k : ℕ, c' (-(k : ℝ)) = w k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩, hκb]
  refine ⟨c', ⟨hray, ?_⟩, by simpa [hw0] using hc'k 0, fun s hs => ?_⟩
  · rintro ⟨p, hp⟩
    have hlim : Tendsto (fun k : ℕ => w (k + 1)) atTop (𝓝 p) := by
      have h1 := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ => w k) atTop (𝓝 p) :=
        h1.congr fun k => by simp only [Function.comp_def]; exact hc'k k
      exact (tendsto_add_atTop_iff_nat 1).2 h2
    have hlim' : Tendsto (fun k : ℕ => c (-((k : ℝ) + 1))) atTop (𝓝 p) := by
      refine tendsto_iff_dist_tendsto_zero.2 ?_
      have hd0 : Tendsto (fun k : ℕ => dist (w (k + 1)) (c (-((k : ℝ) + 1)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hdist k).le) ?_
        have : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
          tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        refine this.inv_tendsto_atTop.congr fun k => ?_
        simp [one_div]
      have hw := tendsto_iff_dist_tendsto_zero.1 hlim
      have hsum := hd0.add hw
      rw [zero_add] at hsum
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
      show dist (c (-((k : ℝ) + 1))) p ≤
        dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p
      calc dist (c (-((k : ℝ) + 1))) p ≤ dist (c (-((k : ℝ) + 1))) (w (k + 1)) + dist (w (k + 1)) p :=
            dist_triangle _ _ _
        _ = dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p := by rw [dist_comm]
    refine hc.1.not_frequently hc.2 hsc p fun U hU => ?_
    have hT : Tendsto (fun k : ℕ => -((k : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [Filter.Frequently]
    intro hev
    have h1 := hT.eventually hev
    have h2 := hlim' hU
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact hk1 hk2
  · set k := ⌊-s⌋₊
    have hk1 : (k : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hk2 : -s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsI : s ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
    refine ⟨-((k : ℝ) + 1), by linarith, ?_⟩
    have hcs : c' s = κ k s := heq k hsI
    have hcaus : S.C2Caus (w (k + 1)) (c' s) := by
      rw [hcs, ← hκa k]
      exact (pw_timelike_causal (hκ k)).caus_between
        ⟨le_rfl, by linarith⟩ hsI hsI.1
    have := hinv (k + 1); push_cast at this
    exact this.trans_caus hcaus

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_aadfae024c1baaff) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_aadfae024c1baaff
