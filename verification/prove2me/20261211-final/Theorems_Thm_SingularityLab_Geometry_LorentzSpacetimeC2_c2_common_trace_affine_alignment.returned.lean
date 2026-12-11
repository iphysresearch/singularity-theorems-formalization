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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_piece_null_radial_rigidity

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

















end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)























/-- **Actual velocity in any chart**: `(e ∘ γ)'(t) = D(transition)(vel γ t)`. -/
private theorem IsSpacetimeGeodesic.hasDerivAt_chart {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s))
      (fderiv ℝ (transition (chartAt E (γ t)) e) (chartAt E (γ t) (γ t)) (vel γ t)) t :=
  SingularityLab.Geometry.hasDerivAt_chart (h.curveDiffAt S ht) he hte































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
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- Pull back one actual geodesic arc to the closed trace interval using IVT,
then use the shared original base for actual radial tangent rigidity. -/
private theorem common_trace_radial_deriv
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c γ : ℝ → X} {θ : ℝ → ℝ} {a b t : ℝ}
    (hγ : S.CCPiece γ 0 1) (hcont : ContinuousOn θ (Icc a b))
    (hmono : StrictMonoOn θ (Icc a b))
    (hgraph : ∀ s ∈ Icc a b, θ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ (θ s))
    (hcR : ∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) (ht : t ∈ Ioo a b) :
    ∃ k : ℝ, 0 < k ∧ deriv (fun s => e (γ s)) (θ t) = k •
      fderiv ℝ (S.expRead e (e (c a))) (logVec e Φ (c a) (c t))
        (logVec e Φ (c a) (c t)) := by
  have hab := ht.1.trans ht.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have htI := Ioo_subset_Icc_self ht
  have hθab : θ a < θ b := hmono ha hb hab
  have hθt : θ t ∈ Ioo (θ a) (θ b) := ⟨hmono ha htI ht.1, hmono htI hb ht.2⟩
  have hpiece : S.CCPiece γ (θ a) (θ b) :=
    ⟨hθab, fun s hs => hγ.2 s ⟨(hgraph a ha).1.1.trans hs.1,
      hs.2.trans (hgraph b hb).1.2⟩⟩
  have hR : ∀ s ∈ Icc (θ a) (θ b), γ s ∈ chartBallSet e (e p) ro := by
    intro s hs
    obtain ⟨r, hr, hθr⟩ := intermediate_value_Icc hab.le hcont hs
    rw [← hθr, ← (hgraph r hr).2]
    exact hcR r hr
  have hstart := (hgraph a ha).2
  have hend := (hgraph b hb).2
  have hpoint := (hgraph t htI).2
  have ha' : γ (θ a) ∈ chartBallSet e (e p) ri := hstart ▸ haU
  have hb' : γ (θ b) ∈ chartBallSet e (e p) ri := hend ▸ hbU
  have hnot' : ¬ S.C2Chron (γ (θ a)) (γ (θ b)) := by rwa [← hstart, ← hend]
  obtain ⟨hnull, k, hk, hlogder, hparallel⟩ :=
    c2_piece_null_radial_rigidity hcmp hpiece hR ha' hb' hnot' hθt
  exact ⟨k, hk, by simpa only [← hstart, ← hpoint] using hparallel⟩

/-- Two actual nonzero future geodesic arcs following one original trace have
an internally derived positive affine alignment. Equality holds on their
whole common affine domain, even outside the initial small comparison ball. -/
private theorem __p2m_sourceProof_c9df521a49ccd0ed
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ} {a b t κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hgeo₁ : S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)))
    (hgeo₂ : S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)))
    (hcc₁ : S.CCPiece γ₁ 0 1) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hmono₁ : StrictMonoOn θ₁ (Icc a b))
    (hcont₂ : ContinuousOn θ₂ (Icc a b)) (hmono₂ : StrictMonoOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hcR : ∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) (ht : t ∈ Ioo a b)
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s)) :
    ∃ l m : ℝ, 0 < l ∧ θ₂ t = l * θ₁ t + m ∧
      vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  obtain ⟨k₁, hk₁, hd₁⟩ := common_trace_radial_deriv hcmp hcc₁ hcont₁ hmono₁
    hgraph₁ hcR haU hbU hnot ht
  obtain ⟨k₂, hk₂, hd₂⟩ := common_trace_radial_deriv hcmp hcc₂ hcont₂ hmono₂
    hgraph₂ hcR haU hbU hnot ht
  let l : ℝ := k₁ / k₂
  let m : ℝ := θ₂ t - l * θ₁ t
  have hl : 0 < l := div_pos hk₁ hk₂
  have hm : l * θ₁ t + m = θ₂ t := by dsimp only [m]; ring
  have hratio : l * k₂ = k₁ := div_mul_cancel₀ k₁ hk₂.ne'
  have htI := Ioo_subset_Icc_self ht
  have hpt : γ₁ (θ₁ t) = γ₂ (θ₂ t) :=
    ((hgraph₁ t htI).2).symm.trans (hgraph₂ t htI).2
  have h₁ : θ₁ t ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hr := (hgraph₁ t htI).1
    constructor <;> linarith [hr.1, hr.2]
  have h₂ : θ₂ t ∈ Ioo (-κ₂) (1 + κ₂) := by
    have hr := (hgraph₂ t htI).1
    constructor <;> linarith [hr.1, hr.2]
  have hgeoδ := hgeo₂.comp_affine' hl.ne' m
  have hδ : θ₁ t ∈ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
    change l * θ₁ t + m ∈ Ioo (-κ₂) (1 + κ₂)
    rwa [hm]
  have hx : γ₁ (θ₁ t) = (fun r => γ₂ (l * r + m)) (θ₁ t) := by
    dsimp only; rw [hm]; exact hpt
  have h1e : γ₁ (θ₁ t) ∈ e.source := by rw [← (hgraph₁ t htI).2]; exact (hcR t htI).1
  have h2e : γ₂ (θ₂ t) ∈ e.source := hpt ▸ h1e
  have hdiff : DifferentiableAt ℝ (fun s => e (γ₂ s)) (θ₂ t) :=
    (hgeo₂.hasDerivAt_chart S h₂ he h2e).differentiableAt
  have hderδ : deriv (fun r => e (γ₂ (l * r + m))) (θ₁ t) =
      l • deriv (fun s => e (γ₂ s)) (θ₂ t) := by
    have hd0 : HasDerivAt (fun s => e (γ₂ s))
        (deriv (fun s => e (γ₂ s)) (θ₂ t)) (l * θ₁ t + m) := by
      rw [hm]; exact hdiff.hasDerivAt
    have hd := hd0.scomp (θ₁ t)
      (((hasDerivAt_id (θ₁ t)).const_mul l).add_const m)
    simpa only [Function.comp_def, id_eq, mul_one] using hd.deriv
  have hv : vel (E := E) γ₁ (θ₁ t) = vel (E := E) (fun r => γ₂ (l * r + m)) (θ₁ t) := by
    apply (vel_eq_iff_deriv (hgeo₁.curveDiffAt S h₁) (hgeoδ.curveDiffAt S hδ) hx he h1e).1
    rw [hderδ, hd₁, hd₂, smul_smul, hratio]
  have hv' : vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) := by
    simpa only [vel_comp_affine_local, hm] using hv
  exact ⟨l, m, hl, hm.symm, hv', (hgeo₁.eqOn S hgeoδ h₁ hδ hx hv).1⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_c9df521a49ccd0ed) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_c9df521a49ccd0ed
