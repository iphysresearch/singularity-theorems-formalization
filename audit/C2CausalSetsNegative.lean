import SingularityLab.Geometry.C2CausalSets

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately weaken the required strict timelike relation to a merely causal relation.
-- The closure conclusion is valid with this premise, but strict IFut membership is not supplied.
example {A : Set X} {y z : X} (hy : y ∈ closure (S.C2JFut A))
    (hyz : S.C2Caus y z) : z ∈ S.C2IFut A := by
  exact S.mem_c2IFut_of_closure_c2JFut_chron hy hyz

end SingularityLab.Geometry
