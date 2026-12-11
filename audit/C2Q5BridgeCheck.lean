import SingularityLab.Geometry.C2Q5Bridge

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

example {A : Set X} (W : C2CauchyDoubleMeetWitness (S := S) A) :
    S.C2CauchyProjectionObligation A := W.projection

example {A : Set X} (hA : S.C2CauchySurface A)
    (W : C2CauchyDoubleMeetWitness (S := S) A) :
    ¬ S.C2IsCausallyComplete := W.not_complete hA

#print axioms C2CauchyDoubleMeetWitness.projection
#print axioms C2CauchyDoubleMeetWitness.not_complete

end LorentzSpacetimeC2

end SingularityLab.Geometry
