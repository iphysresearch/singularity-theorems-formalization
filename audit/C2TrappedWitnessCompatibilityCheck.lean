import SingularityLab.Geometry.C2TrappedWitnessCompatibility

set_option autoImplicit false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check C2TrappedFocalQ4Witness.toFocalSurfaceData
#check C2TrappedFocalQ4Witness.toCongruenceData
#check C2TrappedFocalQ4Witness.carrier_compatibility
#check C2TrappedFocalQ4Witness.nonempty_compatibility
#check C2TrappedFocalQ4Witness.toDichotomy
#check C2TrappedFocalQ4Witness.toQ4Data
#check C2TrappedFocalQ4Witness.q4_carrier_compatibility
#check c2_trapped_focal_q4_witness_compactness
#print axioms C2TrappedFocalQ4Witness.toDichotomy
#print axioms c2_trapped_focal_q4_witness_compactness
#check C2TrappedFocalQ3Q5Witness.trapped_carrier_compatibility
#check C2TrappedFocalQ3Q5Witness.nonempty_compatibility
#check C2TrappedFocalQ3Q5Witness.q4_carrier_compatibility
#check C2TrappedFocalQ3Q5Witness.toQ5Data
#check c2_trapped_focal_q3q5_witness_not_complete
#print axioms c2_trapped_focal_q3q5_witness_not_complete
#check C2TrappedFocalPointData.to_incomplete_or_cauchy_endpoint_obstruction
#print axioms C2TrappedFocalPointData.to_incomplete_or_cauchy_endpoint_obstruction
#check C2WeakPenroseData
#check C2WeakPenroseConclusion
#check c2_weak_penrose_conditional
#print axioms c2_weak_penrose_conditional

end LorentzSpacetimeC2

end SingularityLab.Geometry
