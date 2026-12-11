import SingularityLab.Geometry.C2FocalTimelikeBridge

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2FocalSG40Provider
#check C2FocalSG40Provider.to_corrected_timelike
#print axioms C2FocalSG40Provider.to_corrected_timelike
#check C2TimelikeCorrectionEstimate
#check C2TimelikeCorrectionEstimate.to_result
#check C2FocalTimelikeResult.to_correction_estimate
#print axioms C2FocalTimelikeResult.to_correction_estimate

end LorentzSpacetimeC2

end SingularityLab.Geometry
