import SingularityLab.Geometry.C2TrappedSurface
import SingularityLab.Geometry.C2Q4Spec

/-!
# Conditional Q4 package: trapped surface plus supplied congruences

`C2TrappedSurfaceCongruenceData` keeps the trapped-surface input and the two
actual null congruence families in one same-spacetime package.  The congruence
fields are explicit hypotheses: this module does not derive them from negative
expansions.  Its consumer is exactly the already proved swept-image compactness
theorem, with all completeness, continuity, normal-anchor, and finite-segment
requirements remaining visible in `C2NullCongruenceFamily`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A trapped-surface witness together with two supplied same-spacetime null
congruence families on one common finite affine segment. -/
structure C2TrappedSurfaceCongruenceData where
  trapped : C2TrappedSurfaceData S
  τ : ℝ
  τ_pos : 0 < τ
  plus : C2NullCongruenceFamily S trapped.carrier τ
  minus : C2NullCongruenceFamily S trapped.carrier τ

/-- Forget the trapped-expansion bookkeeping and expose the exact Q4 data
expected by the swept-image compactness theorem. -/
def C2TrappedSurfaceCongruenceData.toQ4Data
    (D : C2TrappedSurfaceCongruenceData S) : C2Q4CompactnessData S where
  surface := D.trapped.toCompactSupport
  τ := D.τ
  τ_pos := D.τ_pos
  plus := D.plus
  minus := D.minus

theorem c2_trapped_surface_congruence_compactness
    (D : C2TrappedSurfaceCongruenceData S) :
    C2Q4Compactness (S := S) D.toQ4Data := by
  exact c2Q4Compactness_of_data (S := S) D.toQ4Data

/-- The local trapped-surface focal/index input remains available alongside the
compact congruence package; no normal-anchor identification is inferred. -/
theorem c2_trapped_surface_congruence_focal_input
    (D : C2TrappedSurfaceCongruenceData S) :
    ∀ x ∈ D.trapped.carrier,
      ∃ (σ : (Fin 2 → ℝ) → X)
        (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
        (u : Fin 2 → Fin 2 → ℝ),
        σ u₀ = x ∧
        SG32Spec.IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
        SG32Spec.IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
        SG32Spec.IsOrthonormalTangent S σ u₀ u ∧
        SG32Spec.nullExpansion S σ ellPlus u₀ u < 0 ∧
        SG32Spec.nullExpansion S σ ellMinus u₀ u < 0 ∧
        SG34Spec.SurfaceFocalScreen S ∧
        SG34Spec.SurfaceFocalIndex S ∧
        SG34Spec.TrappedFocalIndexPackage S := by
  intro x hx
  exact c2_trapped_surface_focal_input (S := S) D.trapped x hx

end LorentzSpacetimeC2

end SingularityLab.Geometry
