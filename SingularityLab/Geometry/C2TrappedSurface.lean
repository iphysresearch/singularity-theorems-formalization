import SingularityLab.Geometry.C2Q4FocalBridge

/-!
# Explicit compact trapped-surface input for Q4

`C2TrappedSurfaceData` keeps the compact carrier, same-spacetime local surface
charts, two null normals, one orthonormal tangent frame, and both negative null
expansions in a single transparent witness.  It is an input contract: it does
not construct an embedded atlas or either null congruence.  The focal/index
theorems supplied by SG34 are consumed only after these local fields are
exhibited.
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

/-- A compact same-spacetime trapped-surface witness with both null expansions
negative in one local orthonormal tangent frame at every carrier point. -/
structure C2TrappedSurfaceData where
  carrier : Set X
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  compact : IsCompact carrier
  local_trapped : ∀ x ∈ carrier, ∃ (σ : (Fin 2 → ℝ) → X)
    (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
    (u : Fin 2 → Fin 2 → ℝ),
    σ u₀ = x ∧
    SG32Spec.IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
    SG32Spec.IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
    SG32Spec.IsOrthonormalTangent S σ u₀ u ∧
    SG32Spec.nullExpansion S σ ellPlus u₀ u < 0 ∧
    SG32Spec.nullExpansion S σ ellMinus u₀ u < 0

/-- The trapped witness supplies the weaker compact support expected by Q4. -/
def C2TrappedSurfaceData.toCompactSupport
    (D : C2TrappedSurfaceData S) : C2CompactSurfaceSupport S where
  carrier := D.carrier
  nonempty := D.nonempty
  closed := D.closed
  compact := D.compact
  local_surface := by
    intro x hx
    obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, hePlus, heMinus⟩ :=
      D.local_trapped x hx
    exact ⟨σ, ellPlus, u₀, hσ, hPlus⟩

/-- Every local trapped-surface witness can consume the already proved SG34
screen, index, and trapped-index interfaces in the same spacetime. -/
theorem c2_trapped_surface_focal_input (D : C2TrappedSurfaceData S) :
    ∀ x ∈ D.carrier, ∃ (σ : (Fin 2 → ℝ) → X)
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
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, hePlus, heMinus⟩ :=
    D.local_trapped x hx
  exact ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, hePlus, heMinus,
    SG34Spec.surfaceFocalScreen S, SG34Spec.surfaceFocalIndex S,
    SG34Spec.trappedFocalIndexPackage S⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
