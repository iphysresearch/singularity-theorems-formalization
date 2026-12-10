import SingularityLab.Geometry.C2Q3Q4Q5Bridge

set_option autoImplicit false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2Q3CauchyMeetProvider.toProjectionData
#check c2_q3_cauchy_meet_provider_not_complete
#print axioms C2Q3CauchyMeetProvider.toProjectionData
#print axioms c2_q3_cauchy_meet_provider_not_complete

end LorentzSpacetimeC2

end SingularityLab.Geometry
