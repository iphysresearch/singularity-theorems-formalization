import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.Thm_SingularityLab_Geometry_LorentzMetricC2_compat_deriv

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
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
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
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}













variable [FiniteDimensional ℝ E]



















private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)







end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



private theorem riem_antisymm (u v w : E) : M.riem x u v w = -M.riem x v u w := by
  simp only [riem]
  abel



/-- `DΓ` is symmetric in its last two slots. -/
private theorem DΓ_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.Γ x z u v = fderiv ℝ M.Γ x z v u := by
  have h : (fun y => M.Γ y u v) =ᶠ[𝓝 x] (fun y => M.Γ y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.Γ_symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_Γ hx), fderiv_apply₂ (M.differentiableAt_Γ hx)] at h2

/-- **First Bianchi identity** for the actual `C²` curvature. -/
private theorem bianchi (hx : x ∈ M.U) (u v w : E) :
    M.riem x u v w + M.riem x v w u + M.riem x w u v = 0 := by
  simp only [riem]
  rw [M.DΓ_symm hx v w u, M.DΓ_symm hx w v u, M.DΓ_symm hx u w v, M.Γ_symm hx w u,
    M.Γ_symm hx v u, M.Γ_symm hx w v]
  abel



/-- **Metric antisymmetry**: `g(R(u,v)w,z) + g(w,R(u,v)z) = 0`. -/
private theorem g_riem_antisymm (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 := by
  have hsym : fderiv ℝ (fderiv ℝ M.g) x u v w z = fderiv ℝ (fderiv ℝ M.g) x v u w z := by
    rw [(M.contDiffAt_g hx).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]
  have cduv := M.compat_deriv hx u v w z
  have cdvu := M.compat_deriv hx v u w z
  have c1 := M.compat hx u (M.Γ x v w) z
  have c2 := M.compat hx u w (M.Γ x v z)
  have c3 := M.compat hx v (M.Γ x u w) z
  have c4 := M.compat hx v w (M.Γ x u z)
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linear_combination (-1 : ℝ) * cduv + cdvu + hsym - c1 - c2 + c3 + c4

/-- **Pair symmetry** `g(R(u,v)w,z) = g(R(w,z)u,v)`. -/
private theorem __p2m_sourceProof_282c0a3565d4bfcb (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z = M.g x (M.riem x w z u) v := by
  set R : E → E → E → E → ℝ := fun u v w z => M.g x (M.riem x u v w) z with hR
  have a1 : ∀ u v w z, R u v w z = -R v u w z := fun u v w z => by
    simp only [hR, M.riem_antisymm u v w, map_neg, _root_.neg_apply]
  have a2 : ∀ u v w z, R u v w z = -R u v z w := fun u v w z => by
    have h := M.g_riem_antisymm hx u v w z
    simp only [hR]
    rw [M.symm hx w] at h
    linarith
  have bi : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0 := fun u v w z => by
    have h := congrArg (fun y => M.g x y z) (M.bianchi hx u v w)
    simp only [map_add, _root_.add_apply, map_zero, _root_.zero_apply] at h
    simpa [hR] using h
  show R u v w z = R w z u v
  have b1 := bi u v w z
  have b2 := bi v w z u
  have b3 := bi w z u v
  have b4 := bi z u v w
  linarith [a1 v w u z, a1 w u v z, a1 z v w u, a1 w z v u, a1 z u w v, a1 u w z v,
    a1 u v z w, a1 v z u w, a2 v w z u, a2 w z v u, a2 z v w u, a2 z u w v, a2 u w z v,
    a2 w z u v, a2 u v z w, a2 v z u w, a2 u v w z, a1 u v w z, a2 z u v w, a2 w u v z,
    a1 v u w z, a2 v w u z, a1 z w u v]



















variable {M}



















variable (M)









end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_282c0a3565d4bfcb) := @SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_282c0a3565d4bfcb
