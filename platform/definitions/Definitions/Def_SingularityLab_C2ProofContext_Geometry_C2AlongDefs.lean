import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs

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
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- Jacobi fields of an actual `C²` chart metric along a chart curve `γ` on `I`. -/
def IsJacobiField (γ J : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ (M.covD γ J) t ∧
    M.covD γ (M.covD γ J) t + M.riem (γ t) (J t) (deriv γ t) (deriv γ t) = 0

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]



namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)





/-- `Ric(γ',γ')` along `γ` (preferred chart). -/
noncomputable def ricA (γ : ℝ → X) (t : ℝ) : ℝ :=
  (S.met (γ t)).ricci (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t)











variable {d : ℕ}

/-- **Timelike parallel orthonormal frame** along a space-time geodesic. -/
structure IsTimelikeFrameAlong (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  unit : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = -1
  perp : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0







/-- Full tidal matrix `K_ij = g(e_i, R(e_j,γ')γ')` along `γ` (same metric/connection/curvature). -/
noncomputable def tidalA (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.riemA γ (e j) (vel γ) (vel γ)) t

end LorentzSpacetimeC2

end SingularityLab.Geometry
