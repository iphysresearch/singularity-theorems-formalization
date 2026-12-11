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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_piecewise_union
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_boundary_common_trace_affine_overlap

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

/-- **Extension into the maximal geodesic** from data at any parameter of its domain. -/
private theorem maxGeo_ext {p : X} {v : E} {t₀ : ℝ} {σ : ℝ → X} {K : Set ℝ}
    (hσ : S.IsSpacetimeGeodesic σ K) {T : ℝ} (hTK : T ∈ K) (hTD : T ∈ S.maxDom p v t₀)
    (hx : σ T = S.maxGeo p v t₀ T) (hv : vel (E := E) σ T = vel (S.maxGeo p v t₀) T) :
    K ⊆ S.maxDom p v t₀ ∧ EqOn σ (S.maxGeo p v t₀) K := by
  classical
  obtain ⟨-, -, -, hmax, -⟩ := S.maxGeo_spec p v t₀
  have heq := (hσ.eqOn S hmax.1 hTK hTD hx hv).1
  have hg := hmax.1.piecewise_union S hσ hTD hTK (fun r hr => (heq ⟨hr.2, hr.1⟩).symm)
  have hsub := hmax.2 _ _ hg subset_union_left
    (fun r hr => (Set.piecewise_eq_of_mem _ _ _ hr).symm)
  have hKD : K ⊆ S.maxDom p v t₀ := fun r hr => hsub (Or.inr hr)
  exact ⟨hKD, fun r hr => heq ⟨hr, hKD hr⟩⟩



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



/-- Extend an overlapping actual boundary arc into the same already fixed
maxGeo. Its new positive affine parameter agrees with the first original
trace parameter on the entire closed overlap. -/
private theorem __p2m_sourceProof_722a8a0a6d248a9d
    {A : Set X} {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ}
    {a b κ₁ κ₂ A₁ B₁ : ℝ} {p₀ : X} {v₀ : E}
    (hab : a < b) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hgeo₁ : S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)))
    (hgeo₂ : S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)))
    (hcc₁ : S.CCPiece γ₁ 0 1) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hmono₁ : StrictMonoOn θ₁ (Icc a b))
    (hcont₂ : ContinuousOn θ₂ (Icc a b)) (hmono₂ : StrictMonoOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A))
    (hA₁ : 0 < A₁)
    (hinto₁ : ∀ r ∈ Ioo (-κ₁) (1 + κ₁),
      A₁ * r + B₁ ∈ S.maxDom p₀ v₀ 0 ∧ γ₁ r = S.maxGeo p₀ v₀ 0 (A₁ * r + B₁))
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s)) :
    ∃ A₂ B₂ : ℝ, 0 < A₂ ∧
      (∀ r ∈ Ioo (-κ₂) (1 + κ₂), A₂ * r + B₂ ∈ S.maxDom p₀ v₀ 0 ∧
        γ₂ r = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂)) ∧
      EqOn (fun s => A₁ * θ₁ s + B₁) (fun s => A₂ * θ₂ s + B₂) (Icc a b) := by
  obtain ⟨l, m, hl, hparam, heqγ⟩ := c2_boundary_common_trace_affine_overlap hab hκ₁ hκ₂
    hgeo₁ hgeo₂ hcc₁ hcc₂ hcont₁ hmono₁ hcont₂ hmono₂ hgraph₁ hgraph₂ hfront
  let A₂ : ℝ := A₁ / l
  let B₂ : ℝ := B₁ - A₂ * m
  let L : ℝ := l / A₁
  let M : ℝ := m - L * B₁
  let F : ℝ → ℝ := fun q => L * q + M
  have hA₂ : 0 < A₂ := div_pos hA₁ hl
  have hL : L ≠ 0 := (div_pos hl hA₁).ne'
  have hFψ : ∀ r : ℝ, F (A₂ * r + B₂) = r := by
    intro r
    dsimp only [F, L, M, A₂, B₂]
    field_simp [hA₁.ne', hl.ne']
    <;> ring
  have hFτ : ∀ q : ℝ, F q = l * ((q - B₁) / A₁) + m := by
    intro q
    dsimp only [F, L, M]
    field_simp [hA₁.ne']
    <;> ring
  have hτψ : ∀ r : ℝ, (A₁ * r + B₁ - B₁) / A₁ = r := by
    intro r
    field_simp [hA₁.ne']
    <;> ring
  have hψτ : ∀ q : ℝ, A₁ * ((q - B₁) / A₁) + B₁ = q := by
    intro q
    field_simp [hA₁.ne']
    <;> ring
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Icc a b := by dsimp only [t]; constructor <;> linarith
  have hr₁ : θ₁ t ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hr := (hgraph₁ t ht).1
    constructor <;> linarith [hr.1, hr.2]
  have hr₂ : θ₂ t ∈ Ioo (-κ₂) (1 + κ₂) := by
    have hr := (hgraph₂ t ht).1
    constructor <;> linarith [hr.1, hr.2]
  let T : ℝ := A₁ * θ₁ t + B₁
  have hTD : T ∈ S.maxDom p₀ v₀ 0 := (hinto₁ (θ₁ t) hr₁).1
  have hFT : F T = θ₂ t := by
    rw [hFτ]
    change l * ((A₁ * θ₁ t + B₁ - B₁) / A₁) + m = θ₂ t
    rw [hτψ]
    exact (hparam ht).symm
  have hδ := hgeo₂.comp_affine' hL M
  have hTK : T ∈ F ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
    change F T ∈ Ioo (-κ₂) (1 + κ₂)
    rwa [hFT]
  have hτcont : ContinuousAt (fun q : ℝ => (q - B₁) / A₁) T := by fun_prop
  have hτT : (T - B₁) / A₁ = θ₁ t := hτψ _
  have hnear₁ : ∀ᶠ q in 𝓝 T, (q - B₁) / A₁ ∈ Ioo (-κ₁) (1 + κ₁) := by
    apply hτcont.tendsto
    rw [hτT]
    exact isOpen_Ioo.mem_nhds hr₁
  have hnear₂ : ∀ᶠ q in 𝓝 T, F q ∈ Ioo (-κ₂) (1 + κ₂) := hδ.1.mem_nhds hTK
  have hev : (fun q => γ₂ (F q)) =ᶠ[𝓝 T] S.maxGeo p₀ v₀ 0 := by
    filter_upwards [hnear₁, hnear₂] with q hq₁ hq₂
    have hdom : (q - B₁) / A₁ ∈ Ioo (-κ₁) (1 + κ₁) ∩
        (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
      refine ⟨hq₁, ?_⟩
      change l * ((q - B₁) / A₁) + m ∈ Ioo (-κ₂) (1 + κ₂)
      rwa [← hFτ]
    calc γ₂ (F q) = γ₁ ((q - B₁) / A₁) := by
          rw [hFτ]; exact (heqγ hdom).symm
      _ = S.maxGeo p₀ v₀ 0 (A₁ * ((q - B₁) / A₁) + B₁) := (hinto₁ _ hq₁).2
      _ = S.maxGeo p₀ v₀ 0 q := by rw [hψτ]
  obtain ⟨hKsub, hKeq⟩ := S.maxGeo_ext hδ hTK hTD hev.self_of_nhds (vel_congr hev)
  refine ⟨A₂, B₂, hA₂, ?_, ?_⟩
  · intro r hr
    have hq : A₂ * r + B₂ ∈ F ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
      change F (A₂ * r + B₂) ∈ Ioo (-κ₂) (1 + κ₂)
      rwa [hFψ]
    refine ⟨hKsub hq, ?_⟩
    have heq := hKeq hq
    change γ₂ (F (A₂ * r + B₂)) = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂) at heq
    rwa [hFψ] at heq
  · intro s hs
    change A₁ * θ₁ s + B₁ = A₂ * θ₂ s + B₂
    rw [hparam hs]
    dsimp only [A₂, B₂]
    field_simp [hl.ne']
    <;> ring

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_722a8a0a6d248a9d) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_722a8a0a6d248a9d
