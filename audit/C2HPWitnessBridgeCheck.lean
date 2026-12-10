import SingularityLab.Geometry.C2HPWitnessBridge

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (B : C2HPGlobalWitnessBridge (S := S)) : S.C2HPGlobalBridge := B.toGlobalBridge

#print axioms C2HPGlobalWitnessBridge.toGlobalBridge
#print axioms c2_hawking_penrose_complete_of_witness_bridge

end LorentzSpacetimeC2

end SingularityLab.Geometry
