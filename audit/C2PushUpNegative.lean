import SingularityLab.Geometry.C2PushUp

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately replace the required timelike step by a merely causal step.
example {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Caus y z) : S.C2Chron x z := by
  exact LorentzSpacetimeC2.C2Caus.trans_chron h₁ h₂

end SingularityLab.Geometry
