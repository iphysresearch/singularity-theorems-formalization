import SingularityLab.Geometry.C2Q3AchronalCauchy

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2Q3AchronalCauchyProvider.toSurface
#check C2Q3CauchyMeetProvider.toAchronalMeet
#check C2Q3AchronalMeetProvider.toAchronalCauchyProvider
#check C2Q3CauchyMeetProvider.not_complete_of_achronal_provider
#print axioms C2Q3CauchyMeetProvider.not_complete_of_achronal_provider
#check c2_q3_focal_not_cauchy_pair
#print axioms c2_q3_focal_not_cauchy_pair
#check C2Q3AchronalMeetProvider.toProjectionData
#check C2Q3AchronalMeetProvider.toSelected
#check C2Q3AchronalMeetProvider.toSelected_toProjectionData
#check C2Q3SelectedAchronalMeetProvider.toProjectionData
#check C2Q3SelectedAchronalMeetProvider.toQ5Data
#check c2_q3_selected_achronal_meet_provider_not_complete
#check c2_q3_selected_achronal_meet_provider_focal_not_cauchy_pair
#check c2_q3_achronal_meet_provider_not_complete
#print axioms c2_q3_achronal_meet_provider_not_complete
#check C2Q3AchronalMeetProvider.toQ5Data
#check c2_q3_achronal_meet_provider_q5_not_complete
#print axioms c2_q3_achronal_meet_provider_q5_not_complete
#check c2_q3_achronal_meet_provider_focal_not_cauchy_pair
#print axioms c2_q3_achronal_meet_provider_focal_not_cauchy_pair

end LorentzSpacetimeC2

end SingularityLab.Geometry
