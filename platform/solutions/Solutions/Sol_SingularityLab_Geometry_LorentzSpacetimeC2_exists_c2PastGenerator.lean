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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Caus_trans_chron
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_eventually_left
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_eventually_right
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2Chron_trans_caus
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_c2PastCausalRay_of_vertices
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pastQuasiLimit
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

/-- An actual finite timelike connection is an actual causal connection. -/
private theorem C2Chron.caus {x y : X} (h : S.C2Chron x y) : S.C2Caus x y := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h
  exact Or.inr ⟨c, a, b, pw_timelike_causal hc, hca, hcb, hcR⟩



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



private theorem c2IFut_subset_c2JFut (A : Set X) : S.C2IFut A ⊆ S.C2JFut A :=
  fun _ ⟨x, hx, hxy⟩ => ⟨x, hx, hxy.caus⟩

/-- Nearby future points and mixed push-up approximate each actual causal future point. -/
private theorem c2JFut_subset_closure_c2IFut (A : Set X) :
    S.C2JFut A ⊆ closure (S.C2IFut A) := by
  rintro y ⟨x, hx, hxy⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z, hzU, hyz⟩ := S.exists_c2Chron_near_future y U hU
  exact ⟨z, hzU, x, hx, hxy.trans_chron hyz⟩

private theorem closure_c2JFut_eq_closure_c2IFut (A : Set X) :
    closure (S.C2JFut A) = closure (S.C2IFut A) := by
  apply le_antisymm
  · exact closure_minimal (S.c2JFut_subset_closure_c2IFut A) isClosed_closure
  · exact closure_mono (S.c2IFut_subset_c2JFut A)



/-- A strict chronological successor of a point in the closure is in the timelike future. -/
private theorem mem_c2IFut_of_closure_c2JFut_chron {A : Set X} {y z : X}
    (hy : y ∈ closure (S.C2JFut A)) (hyz : S.C2Chron y z) : z ∈ S.C2IFut A := by
  obtain ⟨y', hy'chron, a, ha, hay'⟩ :=
    mem_closure_iff_nhds.1 hy _ hyz.eventually_left
  exact ⟨a, ha, hay'.trans_chron hy'chron⟩

/-- The closure of a set's actual causal future is forward invariant under actual causality. -/
private theorem mem_closure_c2JFut_of_caus {A : Set X} {y z : X}
    (hy : y ∈ closure (S.C2JFut A)) (hyz : S.C2Caus y z) :
    z ∈ closure (S.C2JFut A) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z', hz'U, hzz'⟩ := S.exists_c2Chron_near_future z U hU
  exact ⟨z', hz'U, S.c2IFut_subset_c2JFut A
    (S.mem_c2IFut_of_closure_c2JFut_chron hy (hyz.trans_chron hzz'))⟩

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



/-- The non-reachable branch of a closed source's future boundary contains an actual
past causal ray with no topological past endpoint. All finite suffixes retain the
original future time orientation. This theorem makes no geodesic assertion. -/
private theorem __p2m_sourceProof_a6628421dfeb0a5e {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ β : ℝ → X, β 0 = z ∧ S.C2PastCausalRay β ∧ C2NoPastEnd β ∧
      (∀ s ≤ 0, β s ∈ frontier (S.C2IFut A)) ∧
      (∀ s ≤ 0, S.C2Caus (β s) z) := by
  classical
  have hzI : z ∈ closure (S.C2IFut A) := by
    rw [← S.closure_c2JFut_eq_closure_c2IFut A]
    exact hz
  obtain ⟨𝒰, h𝒰I, h𝒰z⟩ := mem_closure_iff_ultrafilter.1 hzI
  have hcurve : ∀ w : X, ∃ (c : ℝ → X) (a b : ℝ), w ∈ S.C2IFut A →
      S.IsPWFutureTimelikeC2 c a b ∧ c a ∈ A ∧ c b = w := by
    intro w
    by_cases hw : w ∈ S.C2IFut A
    · obtain ⟨x, hx, c, a, b, hc, hca, hcb, _⟩ := hw
      exact ⟨c, a, b, fun _ => ⟨hc, hca ▸ hx, hcb⟩⟩
    · exact ⟨fun _ => w, 0, 1, fun h => absurd h hw⟩
  choose c a b hc using hcurve
  have hcausal : ∀ᶠ w in 𝒰, S.IsPWFutureCausalC2 (c w) (a w) (b w) := by
    filter_upwards [h𝒰I] with w hw using pw_timelike_causal (hc w hw).1
  have hfinal : Tendsto (fun w => c w (b w)) 𝒰 (𝓝 z) := by
    have heq : (fun w => c w (b w)) =ᶠ[(𝒰 : Filter X)] id := by
      filter_upwards [h𝒰I] with w hw using (hc w hw).2.2
    exact (tendsto_id.mono_left h𝒰z).congr' heq.symm
  rcases pastQuasiLimit 𝒰 c a b hcausal hfinal with hfinite | hchain
  · obtain ⟨x, hx, hxz⟩ := hfinite
    have hxA : x ∈ A := hA.mem_of_tendsto hx (by
      filter_upwards [h𝒰I] with w hw using (hc w hw).2.1)
    exact (hzJ ⟨x, hxA, hxz⟩).elim
  · obtain ⟨y, t, q, L, r, hy0, _, _, hlim, hbd, hlinks, _, hno⟩ := hchain
    have hyJ : ∀ j, y j ∈ closure (S.C2JFut A) := by
      intro j
      refine mem_closure_of_tendsto (hlim j) ?_
      filter_upwards [h𝒰I, hbd j] with w hw hb
      have hprefix : S.C2Caus (c w (a w)) (c w (t j w)) := by
        rcases eq_or_lt_of_le (hb.1.trans hb.2.1.le) with heq | hlt
        · exact Or.inl (congrArg (c w) heq)
        · exact Or.inr ⟨c w, a w, t j w,
            (pw_timelike_causal (hc w hw).1).restrict le_rfl hlt hb.2.2.1,
            rfl, rfl, fun _ _ => mem_univ _⟩
      exact ⟨c w (a w), (hc w hw).2.1, hprefix⟩
    have hcaus : ∀ j, S.C2Caus (y (j + 1)) (y j) := by
      intro j
      rcases (hlinks j).2.2.1 with heq | ⟨d, u, v, hd, hdu, hdv, _⟩
      · exact Or.inl heq
      · exact Or.inr ⟨d, u, v, hd, hdu, hdv, fun _ _ => mem_univ _⟩
    obtain ⟨β, hβnat, hβray, hβend⟩ := exists_c2PastCausalRay_of_vertices y hcaus
      (fun j => (hlinks j).2.2.2) hno
    have hβ0 : β 0 = z := by simpa using (hβnat 0).trans hy0
    have hβz : ∀ s ≤ 0, S.C2Caus (β s) z := by
      intro s hs
      rcases eq_or_lt_of_le hs with heq | hlt
      · subst s
        exact Or.inl hβ0
      · exact Or.inr ⟨β, s, 0, hβray s hlt, rfl, hβ0, fun _ _ => mem_univ _⟩
    refine ⟨β, hβ0, hβray, hβend, ?_, hβz⟩
    intro s hs
    have hsJ : β s ∈ closure (S.C2JFut A) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (-s)
      have hns : -(n : ℝ) < s := by linarith
      have hn0 : -(n : ℝ) < 0 := hns.trans_le hs
      have hlink : S.C2Caus (y n) (β s) := by
        rw [← hβnat n]
        exact Or.inr ⟨β, -(n : ℝ), s, (hβray _ hn0).restrict le_rfl hns hs,
          rfl, rfl, fun _ _ => mem_univ _⟩
      exact S.mem_closure_c2JFut_of_caus (hyJ n) hlink
    rw [(S.isOpen_c2IFut A).frontier_eq]
    refine ⟨?_, ?_⟩
    · rw [← S.closure_c2JFut_eq_closure_c2IFut A]
      exact hsJ
    · rintro ⟨x, hxA, hxβ⟩
      exact hzJ (S.c2IFut_subset_c2JFut A ⟨x, hxA, hxβ.trans_caus (hβz s hs)⟩)

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_a6628421dfeb0a5e) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_a6628421dfeb0a5e
