import SingularityLab.Geometry.C2CausalDisconnectionWitness

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example {K : Set X} (W : C2CausalDisconnectionWitness (S := S) K) :
    S.C2CausalDisconnectionBy K := W.toDisconnectionBy

#print axioms C2CausalDisconnectionWitness.toDisconnectionBy

end LorentzSpacetimeC2

end SingularityLab.Geometry
