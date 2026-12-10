import SingularityLab.Geometry.C2FocalChronologyBridge
import SingularityLab.Geometry.C2Q3Spec

/-!
# Corrected focal slices versus an achronal Cauchy surface

This module packages the minimal Cauchy-surface data needed by the focal chronology obstruction.
It proves endpoint exclusion for the corrected slices, while leaving the construction of a Cauchy
projection or a double-meet witness explicit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec SG35Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- An actual same-spacetime Cauchy surface together with the achronality needed for endpoint
exclusion.  A Cauchy surface predicate alone does not encode achronality in this development. -/
structure C2AchronalCauchySurface where
  carrier : Set X
  cauchy : S.C2CauchySurface carrier
  achronal : S.C2IsAchronal carrier

/-- Corrected focal slices cannot have both prescribed endpoints on one achronal Cauchy surface. -/
theorem C2FocalTimelikeResult.not_cauchy_pair
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider F)
    (hR : C2FocalTimelikeResult (S := S) F D)
    (CS : C2AchronalCauchySurface (S := S)) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈ CS.carrier ∧
        normalGeo S σ ℓ u₀ D.b ∈ CS.carrier) := by
  exact C2FocalTimelikeResult.not_achronal_pair F D hR CS.achronal

end LorentzSpacetimeC2

end SingularityLab.Geometry
