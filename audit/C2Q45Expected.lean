import SingularityLab.Geometry.C2Q4Spec
import SingularityLab.Geometry.C2Q5Spec

/-! Positive and negative-semantics harness for the minimal Q4/Q5 layer. -/

open SingularityLab.Geometry

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-! The positive controls close only the proved compact-image and double-meet consumers. -/
example (D : C2Q4CompactnessData S) : C2Q4Compactness (S := S) D :=
  c2Q4Compactness_of_data S D

example (Q : C2Q5Data S) : ¬ S.C2IsCausallyComplete :=
  C2Q5Data.not_complete S Q

/-! The Q4 package alone has no Q5 projection field.  This declaration is intentionally absent;
the companion expected-failure file records the negative control. -/

end LorentzSpacetimeC2

end SingularityLab.Geometry
