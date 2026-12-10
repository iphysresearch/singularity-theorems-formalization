import SingularityLab.Geometry.C2Q5Spec

open SingularityLab.Geometry

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-! Expected failure: Q4 compactness data do not contain a Q5 projection core. -/
example (D : C2Q4CompactnessData S) : ¬ S.C2IsCausallyComplete := by
  exact C2Q5Data.not_complete S D

end LorentzSpacetimeC2

end SingularityLab.Geometry
