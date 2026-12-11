import SingularityLab.Geometry.C2HPGlobalBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

example (B : LorentzSpacetimeC2.C2HPGlobalBridge S) :
    LorentzSpacetimeC2.C2HPGlobalCoreComplete S := by
  exact LorentzSpacetimeC2.C2HPGlobalBridge.toCoreComplete S B

#print axioms LorentzSpacetimeC2.C2HPGlobalBridge.toCoreComplete
#print axioms LorentzSpacetimeC2.c2_hawking_penrose_complete_of_global_bridge

end SingularityLab.Geometry
