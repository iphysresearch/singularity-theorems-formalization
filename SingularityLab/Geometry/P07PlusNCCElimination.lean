import SingularityLab.Geometry.P07PlusSpec
import SingularityLab.Geometry.ScalarConvergence

/-!
# Pointwise null convergence excludes the frozen P-07+ compensation package

The frozen package requires negative Ricci on a complete null test line, in addition to its
timelike compensation clause. Pointwise null convergence rules out that null clause. Thus
canonical scalar Einstein solutions with nonnegative coupling cannot supply this package,
irrespective of the potential, cosmological constant, or possible timelike negative Ricci.

This only excludes a candidate class. It neither constructs a witness nor proves that all
witnesses are impossible, and it does not change H, Old, New or the compensation definitions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
namespace P07PlusSpec
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- Pointwise null Ricci convergence prevents the required negative null test-line value. -/
theorem p07Plus_no_null_compensation_of_ncc
    (S : LorentzSpacetime E X) (hncc : S.NullRicciConvergence) :
    ¬ P07PlusNullHalfLineCompensation S := by
  rintro ⟨G, hG, ⟨t, ht⟩, -⟩
  have hnonneg : 0 ≤ S.ricA G t :=
    hncc (G t) (vel G t) (hG.2.1 t) (hG.2.2 t)
  exact (not_lt_of_ge hnonneg) ht

/-- Every pointwise-NCC space-time is excluded from the unchanged full P-07+ package. -/
theorem p07Plus_no_package_of_ncc
    (S : LorentzSpacetime E X) (hncc : S.NullRicciConvergence) :
    ¬ P07PlusSameSpacetimePackage S := by
  rintro ⟨-, -, -, -, -, -, -, hnull⟩
  exact p07Plus_no_null_compensation_of_ncc S hncc hnull

/-- Canonical scalar EFE with nonnegative coupling is excluded for arbitrary U and Λ. -/
theorem p07Plus_scalar_elimination
    (S : LorentzSpacetime E X)
    {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) :
    ¬ P07PlusSameSpacetimePackage S :=
  p07Plus_no_package_of_ncc S (S.scalar_nullRicciConvergence hκ hefe)

end P07PlusSpec
end SingularityLab.Geometry
