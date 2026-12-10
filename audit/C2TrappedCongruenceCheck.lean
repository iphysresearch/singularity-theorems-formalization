import SingularityLab.Geometry.C2TrappedCongruence

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

example (D : LorentzSpacetimeC2.C2TrappedSurfaceCongruenceData S) :
    LorentzSpacetimeC2.C2Q4Compactness (S := S) D.toQ4Data := by
  exact LorentzSpacetimeC2.c2_trapped_surface_congruence_compactness S D

example (D : LorentzSpacetimeC2.C2TrappedSurfaceCongruenceData S) :
    ∀ x ∈ D.trapped.carrier, ∃ (σ : (Fin 2 → ℝ) → X)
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
  exact LorentzSpacetimeC2.c2_trapped_surface_congruence_focal_input S D

#print axioms LorentzSpacetimeC2.C2TrappedSurfaceCongruenceData.toQ4Data
#print axioms LorentzSpacetimeC2.c2_trapped_surface_congruence_compactness
#print axioms LorentzSpacetimeC2.c2_trapped_surface_congruence_focal_input

end SingularityLab.Geometry
