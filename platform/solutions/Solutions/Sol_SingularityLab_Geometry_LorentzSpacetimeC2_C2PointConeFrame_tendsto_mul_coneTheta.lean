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
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeArea
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeVariation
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
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2PointConeFrame_coneJ_decomp
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2PointConeFrame_exists_frameAlong
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2PointConeFrame_tendsto_coneArea_div_sq
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_perp
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2PointConeAngularJ_jacobi
import Theorems.Thm_SingularityLab_MatrixODE_HasMDerivAt_det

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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PointConeFrame
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PointConeFrame
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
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
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set

variable {d : ℕ}





variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}









/-- `(det A)' = det A · θ` (Jacobi's formula on the branch `det A ≠ 0`). -/
private theorem hasDerivAt_det_theta (hA : HasMDerivAt A (P t) t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A t).det * theta (A t) (P t)) t := by
  refine hA.det.congr_deriv ?_
  have hadj : (A t).adjugate = (A t).det • (A t)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, theta, expTensor,
    Matrix.trace_mul_comm]











end SingularityLab.MatrixODE

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring



variable {M}





variable (M)







variable {M}







variable (M)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}























/-- **`A' = P`** along a space-time geodesic (product rule; parallel frame). -/
private theorem hasMDerivAt_jacobiMatA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, ∀ t ∈ I, AlongDiffAt γ (J j) t) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := by
  intro i j
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht)
  rw [show S.gA γ (S.covDA γ (e i)) (J j) t = 0 by simp [gA, (he i t ht).2], zero_add] at h
  exact h

/-- The derivative of `P_ij` is `−g(e_i, R(J_j,γ')γ')`. -/
private theorem hasDerivAt_jacobiMatA'_entry {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t : ℝ} (ht : t ∈ I) (i j : Fin d) :
    HasDerivAt (fun s => S.jacobiMatA' γ e J s i j)
      (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (e i t)
        ((S.met (γ t)).riem (chartAt E (γ t) (γ t)) (J j t) (vel γ t) (vel γ t))) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht).1.2
  rw [show S.gA γ (S.covDA γ (e i)) (S.covDA γ (J j)) t = 0 by simp [gA, (he i t ht).2],
    zero_add] at h
  refine h.congr_deriv ?_
  have heq := eq_neg_of_add_eq_zero_left (hJ j t ht).2
  simp only [gA, heq, map_neg, riemA]













end LorentzSpacetimeC2

end SingularityLab.Geometry

end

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

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}





/-- Point-source matrices at `a`: `A(a) = 0`, `A'(a) = 1`. -/
private theorem pointSource_mats {γ : ℝ → X} {e J : Fin d → ℝ → E} {a : ℝ}
    (hOrth : ∀ i j, S.gA γ (e i) (e j) a = if i = j then 1 else 0)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a) :
    S.jacobiMatA γ e J a = 0 ∧ S.jacobiMatA' γ e J a = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [jacobiMatA, gA, hJa, map_zero, Matrix.zero_apply]
  · ext i j
    simp only [jacobiMatA', gA, hDJa j]
    exact hOrth i j























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable [T2Space X] [SecondCountableTopology X]
variable (S : LorentzSpacetimeC2 E X)







end LorentzSpacetimeC2



namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

private theorem c2_gA_maxGeo_zero (V W : ℝ → E) :
    S.gA (S.maxGeo p k 0) V W 0 = (S.met p).g (chartAt E p p) (V 0) (W 0) := by
  simp only [gA, (S.maxGeo_spec p k 0).2.1]





private theorem C2PointConeFrame.coneJ_perp0 (hF : S.C2PointConeFrame p k l₀ f₀) (j : Fin 2) :
    S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0)) (S.c2PointConeAngularJ p k l₀ f₀ j) 0 = 0 ∧
      S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0))
        (S.covDA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ j)) 0 = 0 := by
  obtain ⟨-, hJ0, hDJ0⟩ := c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j
  rw [c2_gA_maxGeo_zero, c2_gA_maxGeo_zero, (S.maxGeo_spec p k 0).2.2.1, hJ0, hDJ0, map_zero]
  exact ⟨rfl, hF.perp_k j⟩

/-- **`J_j ⊥ G'`** on the whole maximal domain. -/
private theorem C2PointConeFrame.coneJ_perp (hF : S.C2PointConeFrame p k l₀ f₀) (j : Fin 2) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0)) (S.c2PointConeAngularJ p k l₀ f₀ j) t = 0 :=
  (IsJacobiAlong.perp S ((S.maxGeo_spec p k 0).2.2.2.1.1) (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1
    (S.maxGeo_spec p k 0).1 (hF.coneJ_perp0 j).1 (hF.coneJ_perp0 j).2 ht).1



/-- **`B = AᵀA`**: the Gram matrix of the actual angular derivatives in any parallel null frame. -/
private theorem C2PointConeFrame.coneGram_eq (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeGram p k l₀ f₀ t = (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)ᵀ *
      S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t := by
  ext i j
  have hdec := hF.coneJ_decomp hL ht i
  have hperp := hF.coneJ_perp j ht
  simp only [gA] at hperp
  simp only [c2PointConeGram, Matrix.mul_apply, Matrix.transpose_apply, gA]
  rw [hdec]
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, hperp, mul_zero, zero_add]
  rfl

/-- **`a = |det A|`.** -/
private theorem C2PointConeFrame.coneArea_eq_abs_det (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeArea p k l₀ f₀ t = |(S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t).det| := by
  rw [c2PointConeArea, hF.coneGram_eq hL ht, Matrix.det_mul, Matrix.det_transpose,
    Real.sqrt_mul_self_eq_abs]



private theorem C2PointConeFrame.matrix_data (_hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) :
    ∀ t ∈ S.maxDom p k 0, HasMDerivAt
      (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀))
      (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) t := by
  intro t ht
  exact S.hasMDerivAt_jacobiMatA hL.geod hL.parallel
    (fun j u hu => ((c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1 u hu).1.1) ht

private theorem C2PointConeFrame.coneArea_eventuallyEq (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeArea p k l₀ f₀ =ᶠ[𝓝 t]
      fun s => |(S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) s).det| :=
  Filter.mem_of_superset (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds ht) fun _ hs =>
    hF.coneArea_eq_abs_det hL hs



/-- **Genuine derivative of `log a` at a regular point**: `(log a)'(t) = θ(A(t),P(t))`. -/
private theorem C2PointConeFrame.hasDerivAt_log_coneArea (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s))
      (theta (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)
        (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)) t := by
  set A := S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  have hdet : (A t).det ≠ 0 := by
    intro h; rw [hF.coneArea_eq_abs_det hL ht, h, abs_zero] at hpos; exact lt_irrefl _ hpos
  have hd := (hasDerivAt_det_theta (hF.matrix_data hL t ht) hdet).log hdet
  rw [mul_div_cancel_left₀ _ hdet] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hF.coneArea_eventuallyEq hL ht] with s hs
  rw [hs, Real.log_abs]

/-- **`Θ = θ(A,P)`** at a regular point. -/
private theorem C2PointConeFrame.coneTheta_eq_theta (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    S.c2PointConeTheta p k l₀ f₀ t = theta (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)
      (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) :=
  (hF.hasDerivAt_log_coneArea hL ht hpos).deriv







private theorem C2PointConeFrame.point_source (_hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0))
    (h0 : ∀ j, f j 0 = f₀ j) :
    S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) 0 = 0 ∧
      S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) 0 = 1 :=
  S.pointSource_mats (hL.orthonormal 0 (S.maxGeo_spec p k 0).1)
    (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.1)
    (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.2.trans (h0 j).symm)

/-- **`A(t)/t → I`** as `t → 0⁺`. -/
private theorem C2PointConeFrame.tendsto_coneMatA_div (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0))
    (h0 : ∀ j, f j 0 = f₀ j) :
    Tendsto (fun t => t⁻¹ • S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) (𝓝[>] 0)
      (𝓝 1) := by
  obtain ⟨hA0, hP0⟩ := hF.point_source hL h0
  have hA := hF.matrix_data hL 0 (S.maxGeo_spec p k 0).1
  rw [hP0] at hA
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hA i j)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => ne_of_gt hx)
  refine hs.congr fun t => ?_
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Matrix.smul_apply]
  rw [hA0]
  simp



/-- **`tΘ(t) → 2`** as `t → 0⁺`. -/
private theorem C2PointConeFrame.__p2m_sourceProof_70fd8e47b5dcd288 (hF : S.C2PointConeFrame p k l₀ f₀) :
    Tendsto (fun t => t * S.c2PointConeTheta p k l₀ f₀ t) (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  set A := S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  obtain ⟨-, hP0⟩ := hF.point_source hL h0
  have hPc : Tendsto P (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt P 0 :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
        (S.hasDerivAt_jacobiMatA'_entry hL.geod hL.parallel
          (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1)
          (S.maxGeo_spec p k 0).1 i j).continuousAt
    rw [← hP0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℝ => M⁻¹) 1 :=
    continuousAt_matrix_inv 1 (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)
  have hlim : Tendsto (fun t => (P t * (t⁻¹ • A t)⁻¹).trace) (𝓝[>] 0)
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp
      (hPc.mul (hinv.tendsto.comp (hF.tendsto_coneMatA_div hL h0)))
  simp only [inv_one, mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at hlim
  refine hlim.congr' ?_
  have hD : S.maxDom p k 0 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds (S.maxGeo_spec p k 0).1)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < S.c2PointConeArea p k l₀ f₀ t / t ^ 2 :=
    hF.tendsto_coneArea_div_sq.eventually (lt_mem_nhds one_pos)
  filter_upwards [hD, self_mem_nhdsWithin, hpos] with t htD (ht : 0 < t) hat
  have ha : 0 < S.c2PointConeArea p k l₀ f₀ t := by
    have := mul_pos hat (pow_pos ht 2); rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at this
  have hdet : (A t).det ≠ 0 := by
    intro h; rw [hF.coneArea_eq_abs_det hL htD, h, abs_zero] at ha; exact lt_irrefl _ ha
  have hAinv : (t⁻¹ • A t)⁻¹ = t • (A t)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  rw [hF.coneTheta_eq_theta hL htD ha, hAinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    theta, expTensor]




end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.C2PointConeFrame.__p2m_sourceProof_70fd8e47b5dcd288) := @SingularityLab.Geometry.LorentzSpacetimeC2.C2PointConeFrame.__p2m_sourceProof_70fd8e47b5dcd288
