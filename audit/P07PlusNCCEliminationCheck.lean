import SingularityLab.Geometry.P07PlusNCCElimination

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open P07PlusSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

example (hncc : S.NullRicciConvergence) : ¬ P07PlusNullHalfLineCompensation S :=
  p07Plus_no_null_compensation_of_ncc S hncc

example (hpackage : P07PlusSameSpacetimePackage S) : ¬ S.NullRicciConvergence :=
  fun hncc => p07Plus_no_package_of_ncc S hncc hpackage

-- The potential and cosmological constant have no sign restrictions.
example {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) :
    ¬ P07PlusSameSpacetimePackage S :=
  p07Plus_scalar_elimination S hκ hefe

#print axioms p07Plus_no_null_compensation_of_ncc
#print axioms p07Plus_no_package_of_ncc
#print axioms p07Plus_scalar_elimination

end SingularityLab.Geometry
