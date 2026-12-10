import SingularityLab.Geometry.C2TrappedFocalEvent

/-!
# Trapped-surface affine obstruction to causal incompleteness

This module consumes an explicit affine branch witness at one point of a compact trapped
surface.  The compact carrier, both null normals, tangent frame, negative expansions, surface
Jacobi family, affine bound, and initial future orientation are all retained as fields.  The
theorem below uses only the plus normal and its affine obstruction; it does not construct that
branch from trappedness, choose a time orientation, or produce a congruence/Cauchy witness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The affine obstruction data required at one point of a trapped surface.

This predicate is deliberately independent of the carrier.  It records the same local
null-normal/Jacobi controls as the universal provider below, while allowing a consumer to state
the genuinely needed single-point witness explicitly.
-/
def C2AffinePointObstruction (x : X) : Prop :=
  ∃ (σ : (Fin 2 → ℝ) → X)
    (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
    (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E),
    σ u₀ = x ∧
    IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
    IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
    IsOrthonormalTangent S σ u₀ u ∧
    nullExpansion S σ ellPlus u₀ u < 0 ∧
    nullExpansion S σ ellMinus u₀ u < 0 ∧
    IsSurfaceJacobi S σ ellPlus u₀ u J ∧
    (∀ t ∈ normalDom S σ ellPlus u₀,
      t < (2 : ℝ) / -nullExpansion S σ ellPlus u₀ u) ∧
    S.IsFutureVecC2 (σ u₀) (ellPlus u₀)

/-- Same-spacetime trapped data with an explicitly supplied affine obstruction branch at every
carrier point.  The Jacobi family is retained as a focal-index control, even though the affine
consumer itself only needs the displayed affine bound and initial future orientation. -/
structure C2TrappedAffineObstructionData where
  trapped : C2TrappedSurfaceData S
  dim4 : Module.finrank ℝ E = 2 + 1 + 1
  affinePoint : ∀ x ∈ trapped.carrier, C2AffinePointObstruction (S := S) x

/-- Minimal same-spacetime affine witness: one nonempty trapped point carries the obstruction.

Unlike `C2TrappedAffineObstructionData`, this structure does not quantify the affine branch over
the whole carrier.  The conclusion only uses the displayed point, so this is the weakest witness
contract for the affine consumer.
-/
structure C2TrappedAffinePointObstructionData where
  trapped : C2TrappedSurfaceData S
  dim4 : Module.finrank ℝ E = 2 + 1 + 1
  point : X
  point_mem : point ∈ trapped.carrier
  affinePoint : C2AffinePointObstruction (S := S) point

/-- Forget the unnecessary universal quantifier in an existing affine provider by selecting one
nonempty trapped point. -/
noncomputable def C2TrappedAffineObstructionData.toPointData
    (D : C2TrappedAffineObstructionData (S := S)) :
    C2TrappedAffinePointObstructionData (S := S) := by
  classical
  let x : X := Classical.choose D.trapped.nonempty
  have hx : x ∈ D.trapped.carrier := Classical.choose_spec D.trapped.nonempty
  exact
    { trapped := D.trapped
      dim4 := D.dim4
      point := x
      point_mem := hx
      affinePoint := D.affinePoint x hx }

/-- An explicit affine obstruction branch at one nonempty trapped-surface point contradicts
causal completeness. -/
theorem C2TrappedAffineObstructionData.not_complete
    (D : C2TrappedAffineObstructionData (S := S)) :
    ¬ S.C2IsCausallyComplete := by
  rcases D.trapped.nonempty with ⟨x, hx⟩
  rcases D.affinePoint x hx with
    ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu, hθPlus, hθMinus,
      hJ, haffine, hfuture₀⟩
  exact c2_affine_obstruction_not_complete_of_initial_future
    (S := S) σ ellPlus u₀ u hPlus haffine hfuture₀

/-- A single explicit affine branch at one trapped point already contradicts causal completeness. -/
theorem C2TrappedAffinePointObstructionData.not_complete
    (D : C2TrappedAffinePointObstructionData (S := S)) :
    ¬ S.C2IsCausallyComplete := by
  rcases D.affinePoint with
    ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu, hθPlus, hθMinus,
      hJ, haffine, hfuture₀⟩
  exact c2_affine_obstruction_not_complete_of_initial_future
    (S := S) σ ellPlus u₀ u hPlus haffine hfuture₀

end LorentzSpacetimeC2

end SingularityLab.Geometry
