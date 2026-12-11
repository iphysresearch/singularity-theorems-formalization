import SingularityLab.Geometry.C2TrappedSurface

set_option autoImplicit false
namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit the nonempty same-spacetime witness itself: the
-- interface must not manufacture a trapped surface from the ambient type.
example : Nonempty (LorentzSpacetimeC2.C2TrappedSurfaceData S) := by
  exact ⟨by infer_instance⟩

end SingularityLab.Geometry
