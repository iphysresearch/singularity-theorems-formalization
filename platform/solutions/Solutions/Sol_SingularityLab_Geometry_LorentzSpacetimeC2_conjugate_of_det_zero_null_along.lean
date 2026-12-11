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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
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
import Theorems.Thm_SingularityLab_Geometry_FormAlg_null_dual
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_perp
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_sum
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_tangent_jacobi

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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}





private theorem dualBasis_apply (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (a : Fin (m + 1)) : dualBasis hdual hdim a = b a := by
  simp [dualBasis]

private theorem dual_repr (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) (a : Fin (m + 1)) :
    (dualBasis hdual hdim).repr v a = B (b' a) v := by
  conv_rhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, dualBasis_apply, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Expansion in a frame with dual frame. -/
private theorem dual_expand (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) : v = ∑ a, B (b' a) v • b a := by
  conv_lhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [dual_repr, dualBasis_apply]



end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

















end Pointwise





























end LorentzMetric

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}







variable {T k l : E} {e : Fin d → E}







/-- Expansion of a vector orthogonal to the null `k` of a null frame `(k, l, e)`. -/
private theorem null_expand (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0)
    (hkl : b k l = -1) (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : b k v = 0) :
    v = -b l v • k + ∑ i, b (e i) v • e i := by
  have h := dual_expand (null_dual hs hk hl hkl hke hle hee) hdim v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [hv, neg_smul] using h

end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

private theorem isSymmForm_g (hx : x ∈ M.U) : IsSymmForm (M.g x) := (M.lorentz x hx).1







end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}





/-- **Degenerate point-source screen tensor ⇒ conjugate point with a screen-nontrivial field**
(null branch, actual `C²`): the tangential Jacobi field is subtracted; the screen components of
the initial covariant derivative of the conjugate field are the kernel vector `c ≠ 0`. -/
private theorem __p2m_sourceProof_2cbd83f78e24dcd3 {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hdet : (S.jacobiMatA γ e J b).det = 0) :
    ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧ S.covDA γ J' a ≠ 0 ∧
      (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧ ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a := by
  have hγ := hF.geod
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  set J₀ : ℝ → E := fun τ => ∑ j, c j • J j τ
  have hperp : S.gA γ (vel γ) J₀ b = 0 :=
    (IsJacobiAlong.perp S hγ hJs ha (by simp [J₀, gA, hJa]) (by
      rw [show S.gA γ (vel γ) (S.covDA γ J₀) a = ∑ j, c j * S.gA γ (vel γ) (e j) a by
        simp [J₀, gA, hDs a ha, hDJa, map_sum]]
      simp [hF.perp_k a ha]) hb).1
  have hon := hF.orthonormal b hb
  have hnull := hF.null b hb
  have hll := hF.null_l b hb
  have hkl := hF.cross b hb
  have hke := hF.perp_k b hb
  have hle := hF.perp_l b hb
  simp only [gA] at hperp hon hnull hll hkl hke hle
  have hscreen : ∀ i, (S.met (γ b)).g (chartAt E (γ b) (γ b)) (e i b) (J₀ b) = 0 := fun i => by
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
    simp only [J₀, map_sum, map_smul, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set β := -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b) (J₀ b)
  have hJb : J₀ b = β • vel γ b := by
    rw [FormAlg.null_expand ((S.met (γ b)).isSymmForm_g (S.met_mem_U (γ b))) hnull hll hkl hke
      hle hon hdim hperp, Finset.sum_eq_zero (fun i _ => by rw [hscreen i, zero_smul]), add_zero]
  -- subtract the tangential Jacobi field `μ (t − a) γ'`
  set μ := β / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  obtain ⟨hT, hDT⟩ := S.tangent_jacobi hγ μ a
  obtain ⟨hJt, hDt⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, -1]
    (J := ![J₀, fun t => (μ * (t - a)) • vel γ t]) (by
      intro j _; fin_cases j
      · exact hJs
      · exact hT)
  set J' : ℝ → E := fun τ => ∑ j : Fin 2, ![(1 : ℝ), -1] j •
    (![J₀, fun t => (μ * (t - a)) • vel γ t] : Fin 2 → ℝ → E) j τ
  have hJ'a : J' a = 0 := by simp [J', J₀, hJa]
  have hJ'b : J' b = 0 := by
    simp only [J', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_one_smul]
    rw [hJb, ← sub_eq_add_neg, ← sub_smul]
    have : β - μ * (b - a) = 0 := by simp only [μ]; rw [div_mul_cancel₀ β hba, sub_self]

    rw [this, zero_smul]
  have hcov : S.covDA γ J' a = ∑ j, c j • e j a - μ • vel γ a := by
    rw [hDt a ha]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_one_smul, hDT a ha, hDs a ha, hDJa]
    rw [← sub_eq_add_neg]
  have hscr : ∀ i, S.gA γ (e i) (S.covDA γ J') a = c i := by
    intro i
    have hon' := hF.orthonormal a ha i
    have hke' := hF.perp_k a ha i
    simp only [gA] at hon' hke' ⊢
    rw [(S.met (γ a)).symm (S.met_mem_U (γ a))] at hke'
    rw [hcov]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, hon', mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hke', sub_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hne : S.covDA γ J' a ≠ 0 := by
    intro h0
    apply hi₀
    rw [← hscr i₀]
    simp only [gA, h0, map_zero]
  refine ⟨J', hJt, hJ'a, hJ'b, hne, ⟨i₀, by rw [hscr i₀]; exact hi₀⟩, fun ν hν => ?_⟩
  apply hi₀
  have := hscr i₀
  have hke' := hF.perp_k a ha i₀
  simp only [gA] at hke' this
  rw [hν] at this
  rw [(S.met (γ a)).symm (S.met_mem_U (γ a))] at hke'
  simp only [map_smul, smul_eq_mul, hke', mul_zero] at this
  exact this.symm







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_2cbd83f78e24dcd3) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_2cbd83f78e24dcd3
