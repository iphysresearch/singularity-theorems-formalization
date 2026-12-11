import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPConvention




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The original HP p539 unit-timelike premise, with NO orientation restriction.
The HP metric and HP Ricci are the actual constructions from C2HPConvention. -/
def C2HPUnitTimelikeRicci : Prop :=
  ∀ (p : X) (v : E), (S.met p).hpG (chartAt E p p) v v = 1 →
    (S.met p).hpRicci (chartAt E p p) v v ≤ 0























end LorentzSpacetimeC2
end SingularityLab.Geometry
