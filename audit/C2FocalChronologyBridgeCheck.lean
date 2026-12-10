import SingularityLab.Geometry.C2FocalChronologyBridge

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2FocalTimelikeResult.to_global_chronology
#print axioms C2FocalTimelikeResult.to_global_chronology
#check C2FocalTimelikeResult.not_achronal_pair
#print axioms C2FocalTimelikeResult.not_achronal_pair

end LorentzSpacetimeC2

end SingularityLab.Geometry
