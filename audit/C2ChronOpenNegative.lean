import SingularityLab.Geometry.C2ChronOpen

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit chronology of the initial pair; True cannot provide that premise.
example {x y : X} (hxy : True) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V, S.C2Chron x' y' := by
  exact LorentzSpacetimeC2.c2_chron_open (S := S) (x := x) (y := y) hxy

end SingularityLab.Geometry
