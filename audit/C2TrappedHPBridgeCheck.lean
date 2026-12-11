import SingularityLab.Geometry.C2TrappedHPBridge

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example (D : C2TrappedSurfaceHPData (S := S)) : S.C2HPTrappingData :=
  D.toHPTrappingData

#print axioms C2TrappedSurfaceHPData.toFutureTrapped
#print axioms C2TrappedSurfaceHPData.toHPTrappingData
#print axioms c2_hawking_penrose_of_trapped_surface_hp_data
#print axioms c2_hawking_penrose_complete_of_trapped_surface_hp_data
#print axioms c2_hawking_penrose_of_trapped_surface_and_global_bridge
#print axioms c2_hawking_penrose_of_trapped_surface_and_witness_bridge

end LorentzSpacetimeC2

end SingularityLab.Geometry
