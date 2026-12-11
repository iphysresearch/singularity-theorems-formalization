import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A local actual C² causal curve with an explicitly recorded closed parameter segment. -/
def C2CausalCurveOn (c : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ S.IsPWFutureCausalC2 c a b



















end LorentzSpacetimeC2

end SingularityLab.Geometry
