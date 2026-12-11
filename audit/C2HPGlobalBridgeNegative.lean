import SingularityLab.Geometry.C2HPGlobalBridge

set_option autoImplicit false
namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- No actual global bridge instance is constructed by this module.
example : Nonempty (LorentzSpacetimeC2.C2HPGlobalBridge S) := by
  exact ⟨by infer_instance⟩

end SingularityLab.Geometry
