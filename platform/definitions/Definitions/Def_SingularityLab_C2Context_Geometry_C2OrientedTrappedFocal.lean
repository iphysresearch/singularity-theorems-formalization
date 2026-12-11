import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Q3Spec




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A choice of the two different future null normal rays at one local spacelike surface. -/
structure C2SelectedFutureNullPair where
  σ : (Fin 2 → ℝ) → X
  ellPlus : (Fin 2 → ℝ) → E
  ellMinus : (Fin 2 → ℝ) → E
  u₀ : Fin 2 → ℝ
  frame : Fin 2 → Fin 2 → ℝ
  plus_normal : IsNullNormalSurfaceAt S σ ellPlus u₀
  minus_normal : IsNullNormalSurfaceAt S σ ellMinus u₀
  orthonormal : IsOrthonormalTangent S σ u₀ frame
  plus_future : S.IsFutureVecC2 (σ u₀) (ellPlus u₀)
  minus_future : S.IsFutureVecC2 (σ u₀) (ellMinus u₀)
  different_rays : ∀ a : ℝ, 0 < a → ellMinus u₀ ≠ a • ellPlus u₀

/-- The two selected future expansions contract at the same local surface point. -/
structure C2SelectedFutureTrappedPoint extends C2SelectedFutureNullPair S where
  plus_contracting : nullExpansion S σ ellPlus u₀ frame < 0
  minus_contracting : nullExpansion S σ ellMinus u₀ frame < 0

variable {S}







end LorentzSpacetimeC2
end SingularityLab.Geometry
