import SingularityLab.Geometry.C2TrappedAffineBridge

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2TrappedAffineObstructionData
#check C2TrappedAffineObstructionData.not_complete
#check C2TrappedAffineObstructionData.toPointData
#check C2AffinePointObstruction
#check C2TrappedAffinePointObstructionData
#check C2TrappedAffinePointObstructionData.not_complete
#print axioms C2TrappedAffineObstructionData.not_complete
#print axioms C2TrappedAffineObstructionData.toPointData
#print axioms C2TrappedAffinePointObstructionData.not_complete

end LorentzSpacetimeC2

end SingularityLab.Geometry
