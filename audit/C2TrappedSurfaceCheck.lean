import SingularityLab.Geometry.C2TrappedSurface

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

example (D : LorentzSpacetimeC2.C2TrappedSurfaceData S) :
    D.toCompactSupport.carrier = D.carrier ∧
      (D.toCompactSupport).carrier.Nonempty ∧
      IsClosed (D.toCompactSupport).carrier ∧
      IsCompact (D.toCompactSupport).carrier := by
  constructor
  · rfl
  constructor
  · exact D.nonempty
  constructor
  · exact D.closed
  · exact D.compact

example (D : LorentzSpacetimeC2.C2TrappedSurfaceData S) :
    ∀ x ∈ D.carrier, ∃ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ),
      σ u₀ = x ∧
      SG32Spec.IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
      SG32Spec.IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
      SG32Spec.IsOrthonormalTangent S σ u₀ u ∧
      SG32Spec.nullExpansion S σ ellPlus u₀ u < 0 ∧
      SG32Spec.nullExpansion S σ ellMinus u₀ u < 0 := by
  intro x hx
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, hePlus, heMinus⟩ :=
    D.local_trapped x hx
  exact ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, hePlus, heMinus⟩

#print axioms LorentzSpacetimeC2.C2TrappedSurfaceData.toCompactSupport
#print axioms LorentzSpacetimeC2.c2_trapped_surface_focal_input

end SingularityLab.Geometry
