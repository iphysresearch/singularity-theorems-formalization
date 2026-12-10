import SingularityLab.Geometry.C2TrappedFocalSurfaceBridge

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2TrappedFocalSurfaceData
#check C2TrappedFocalSurfaceData.toDichotomy
#check C2JacobiRicciAt
#check C2TrappedFocalPointData
#check C2TrappedFocalSurfaceData.toPointData
#check C2TrappedFocalPointData.toDichotomy
#check C2TrappedFocalPointData.to_incomplete_or_focal
#print axioms C2TrappedFocalSurfaceData.toDichotomy
#print axioms C2TrappedFocalSurfaceData.toPointData
#print axioms C2TrappedFocalPointData.toDichotomy
#print axioms C2TrappedFocalPointData.to_incomplete_or_focal

end LorentzSpacetimeC2

end SingularityLab.Geometry
