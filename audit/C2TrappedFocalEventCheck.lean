import SingularityLab.Geometry.C2TrappedFocalEvent

set_option autoImplicit false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2FocalTimeCertificate
#check c2_trapped_focal_dichotomy
#print axioms c2_trapped_focal_dichotomy
#check c2_affine_obstruction_not_complete
#print axioms c2_affine_obstruction_not_complete
#check c2_affine_obstruction_not_complete_of_initial_future
#print axioms c2_affine_obstruction_not_complete_of_initial_future

end LorentzSpacetimeC2

end SingularityLab.Geometry
