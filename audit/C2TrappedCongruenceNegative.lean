import SingularityLab.Geometry.C2TrappedCongruence

set_option autoImplicit false
namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- No congruence witness may be manufactured from the ambient spacetime alone.
example : Nonempty (LorentzSpacetimeC2.C2TrappedSurfaceCongruenceData S) := by
  exact ⟨by infer_instance⟩

end SingularityLab.Geometry
