import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2Context_Geometry_C2FlowDefs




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





/-- (Construction) a maximal space-time geodesic with initial point `p`, preferred-chart
velocity `v` at `t₀` (choice from SG-19 `exists_maximal_spacetimeGeodesic`). -/
noncomputable def maxGeo (p : X) (v : E) (t₀ : ℝ) : ℝ → X :=
  Classical.choose (S.exists_maximal_spacetimeGeodesic p v t₀)

/-- (Construction) its maximal parameter domain. -/
noncomputable def maxDom (p : X) (v : E) (t₀ : ℝ) : Set ℝ :=
  Classical.choose (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))







end LorentzSpacetimeC2

end SingularityLab.Geometry
