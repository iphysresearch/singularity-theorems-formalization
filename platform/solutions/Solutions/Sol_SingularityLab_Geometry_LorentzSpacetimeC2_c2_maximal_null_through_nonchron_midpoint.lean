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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Caus_trans_chron
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_eventually_right
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_trans_caus
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_CCPiece_comp_affine
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_future_causal_of_initial
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_gA_vel_const
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_c2_finite_boundary_development
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict
import Theorems.Thm_SingularityLab_Geometry_PWC2_comp_affine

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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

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



































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

namespace PWC2



end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Increasing affine reparametrisation preserves the actual finite causal curve class. -/
private theorem IsPWFutureCausalC2.comp_affine {c : ℝ → X} {a b l m : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (hl : 0 < l) :
    S.IsPWFutureCausalC2 (fun u => c (l * u + m)) ((a - m) / l) ((b - m) / l) := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact PWC2.comp_affine (fun {σ s t} hσ => hσ.comp_affine hl) h hl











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













private theorem isOpen_c2ChronFuture (x : X) : IsOpen {y | S.C2Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  exact hy.eventually_right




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







private theorem isOpen_c2IFut (A : Set X) : IsOpen (S.C2IFut A) := by
  have hEq : S.C2IFut A = ⋃ x ∈ A, {y | S.C2Chron x y} := by ext y; simp [C2IFut]
  rw [hEq]
  exact isOpen_biUnion fun x _ => S.isOpen_c2ChronFuture x





/-- Nearby future points and mixed push-up approximate each actual causal future point. -/
private theorem c2JFut_subset_closure_c2IFut (A : Set X) :
    S.C2JFut A ⊆ closure (S.C2IFut A) := by
  rintro y ⟨x, hx, hxy⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z, hzU, hyz⟩ := S.exists_c2Chron_near_future y U hU
  exact ⟨z, hzU, x, hx, hxy.trans_chron hyz⟩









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



private theorem c2EFut_subset_frontier_c2IFut (A : Set X) :
    S.C2EFut A ⊆ frontier (S.C2IFut A) := by
  intro y hy
  rw [(S.isOpen_c2IFut A).frontier_eq]
  exact ⟨S.c2JFut_subset_closure_c2IFut A hy.1, hy.2⟩

/-- Every point of an actual causal witness from A to its future horismos remains on that
same future horismos. The mixed causal/chronological push-up uses the ORIGINAL curve class. -/
private theorem IsPWFutureCausalC2.image_subset_efut {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (haA : c a ∈ A) (hbE : c b ∈ S.C2EFut A) :
    c '' Icc a b ⊆ S.C2EFut A := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨⟨c a, haA, hc.caus_between ha ht ht.1⟩, ?_⟩
  rintro ⟨x, hx, hxt⟩
  exact hbE.2 ⟨x, hx, hxt.trans_caus (hc.caus_between ht hb ht.2)⟩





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

/-- Initialize the affine realization of an actual geodesic in its actual
maximal extension, translating the chosen original affine parameter to zero. -/
private theorem c2_geodesic_into_maxGeo {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {r : ℝ} (hr : r ∈ I) :
    ∀ s ∈ I, s - r ∈ S.maxDom (γ r) (vel (E := E) γ r) 0 ∧
      γ s = S.maxGeo (γ r) (vel (E := E) γ r) 0 (s - r) := by
  have hδ := hγ.comp_affine' one_ne_zero r
  have h0 : (0 : ℝ) ∈ (fun q => 1 * q + r) ⁻¹' I := by simpa using hr
  obtain ⟨hD0, hp, hv, hmax, hext⟩ := S.maxGeo_spec (γ r) (vel (E := E) γ r) 0
  obtain ⟨hsub, heq⟩ := hext (fun q => γ (1 * q + r)) _ hδ h0 (by simp)
    (by simp only [vel_comp_affine_local, mul_zero, zero_add, one_smul])
  intro s hs
  have hmem : s - r ∈ (fun q => 1 * q + r) ⁻¹' I := by simpa using hs
  exact ⟨hsub hmem, by simpa using heq hmem⟩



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



/-- Develop an actual nonchronological causal trace and reanchor at its ACTUAL interior
physical point. Every velocity property is proved over the new actual maximal domain. -/
private theorem __p2m_sourceProof_6a941011cfab046f {c : ℝ → X} {a m b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hnot : ¬ S.C2Chron (c a) (c b))
    (ham : a < m) (hmb : m < b) :
    ∃ (k : E) (ts tr : ℝ),
      S.IsMaximalSpacetimeGeodesic (S.maxGeo (c m) k 0) (S.maxDom (c m) k 0) ∧
      (∀ t ∈ S.maxDom (c m) k 0, S.C2ConeAt (S.maxGeo (c m) k 0 t)
        (vel (E := E) (S.maxGeo (c m) k 0) t)) ∧
      (∀ t ∈ S.maxDom (c m) k 0, S.gA (S.maxGeo (c m) k 0)
        (vel (S.maxGeo (c m) k 0)) (vel (S.maxGeo (c m) k 0)) t = 0) ∧
      ts ∈ S.maxDom (c m) k 0 ∧ tr ∈ S.maxDom (c m) k 0 ∧ ts < 0 ∧ 0 < tr ∧
      S.maxGeo (c m) k 0 0 = c m ∧
      S.maxGeo (c m) k 0 ts = c a ∧ S.maxGeo (c m) k 0 tr = c b := by
  have hab : a < b := ham.trans hmb
  have hE : c b ∈ S.C2EFut {c a} := by
    refine ⟨⟨c a, mem_singleton _, Or.inr ⟨c, a, b, hc, rfl, rfl,
      fun _ _ => mem_univ _⟩⟩, ?_⟩
    rintro ⟨x, hx, hxb⟩
    have hx' : x = c a := mem_singleton_iff.mp hx
    exact hnot (hx' ▸ hxb)
  have htraceE := hc.image_subset_efut (mem_singleton (c a)) hE
  let d : ℝ → X := fun t => c (t + b)
  have hd : S.IsPWFutureCausalC2 d (a - b) 0 := by
    simpa only [d, one_mul, div_one, sub_self] using hc.comp_affine (l := 1) (m := b) one_pos
  have hdfront : ∀ t ∈ Icc (a - b) 0, d t ∈ frontier (S.C2IFut {c a}) := by
    intro t ht
    apply c2EFut_subset_frontier_c2IFut (S := S) {c a}
    exact htraceE ⟨t + b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  obtain ⟨v, f, hvne, hvfuture, hvnull, hf, hfm, hfa, hf0, hdev⟩ :=
    exists_c2_finite_boundary_development hd hdfront
  have haI : a - b ∈ Icc (a - b) 0 := ⟨le_rfl, by linarith⟩
  have hmI : m - b ∈ Icc (a - b) 0 := ⟨by linarith, by linarith⟩
  have hbI : (0 : ℝ) ∈ Icc (a - b) 0 := ⟨by linarith, le_rfl⟩
  have hda : d (a - b) = c a := by simp only [d, sub_add_cancel]
  have hdm : d (m - b) = c m := by simp only [d, sub_add_cancel]
  have hd0 : d 0 = c b := by simp only [d, zero_add]
  let H := S.maxGeo (d (a - b)) v 0
  let I := S.maxDom (d (a - b)) v 0
  obtain ⟨hH0, hHp, hHv, hHm, _⟩ := S.maxGeo_spec (d (a - b)) v 0
  change (0 : ℝ) ∈ I at hH0
  change S.IsMaximalSpacetimeGeodesic H I at hHm
  change H 0 = d (a - b) at hHp
  change vel (E := E) H 0 = v at hHv
  have hnormH0 : S.gA H (vel H) (vel H) 0 = 0 := by
    change (S.met (H 0)).g (chartAt E (H 0) (H 0)) (vel H 0) (vel H 0) = 0
    rw [hHp, hHv]
    exact hvnull
  have hprop := hHm.1.future_causal_of_initial hH0
    (by rw [hHv]; exact hvne) hnormH0.le (by rw [hHp, hHv]; exact hvfuture)
  have hfmd : f (m - b) ∈ I := (hdev (m - b) hmI).1
  have hmid : H (f (m - b)) = c m := (hdev (m - b) hmI).2.symm.trans hdm
  let k := vel (E := E) H (f (m - b))
  have hkne : k ≠ 0 := (hprop _ hfmd).1
  have hkfuture : S.IsFutureVecC2 (c m) k := by
    rw [← hmid]
    exact (hprop _ hfmd).2.2
  have hknull : (S.met (c m)).g (chartAt E (c m) (c m)) k k = 0 := by
    rw [← hmid]
    change S.gA H (vel H) (vel H) (f (m - b)) = 0
    rw [hHm.1.gA_vel_const S hfmd hH0]
    exact hnormH0
  have hinto := c2_geodesic_into_maxGeo hHm.1 hfmd
  rw [hmid] at hinto
  let ts := f (a - b) - f (m - b)
  let tr := f 0 - f (m - b)
  have hts := hinto (f (a - b)) (hdev (a - b) haI).1
  have htr := hinto (f 0) (hdev 0 hbI).1
  have hts0 : ts < 0 := sub_neg.mpr (hfm haI hmI (by linarith))
  have htr0 : 0 < tr := sub_pos.mpr (hfm hmI hbI (by linarith))
  obtain ⟨hG0, hGp, hGv, hGm, _⟩ := S.maxGeo_spec (c m) k 0
  have hnormG0 : S.gA (S.maxGeo (c m) k 0) (vel (S.maxGeo (c m) k 0))
      (vel (S.maxGeo (c m) k 0)) 0 = 0 := by
    change (S.met (S.maxGeo (c m) k 0 0)).g
      (chartAt E (S.maxGeo (c m) k 0 0) (S.maxGeo (c m) k 0 0))
      (vel (S.maxGeo (c m) k 0) 0) (vel (S.maxGeo (c m) k 0) 0) = 0
    rw [hGp, hGv]
    exact hknull
  have hGprop := hGm.1.future_causal_of_initial hG0
    (by rw [hGv]; exact hkne) hnormG0.le (by rw [hGp, hGv]; exact hkfuture)
  refine ⟨k, ts, tr, hGm, hGprop, ?_, hts.1, htr.1, hts0, htr0, hGp, ?_, ?_⟩
  · intro t ht
    rw [hGm.1.gA_vel_const S ht hG0]
    exact hnormG0
  · exact hts.2.symm.trans ((hdev (a - b) haI).2.symm.trans hda)
  · exact htr.2.symm.trans ((hdev 0 hbI).2.symm.trans hd0)



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_6a941011cfab046f) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_6a941011cfab046f
