import SingularityLab.Geometry.C2HPGlobalCore
import SingularityLab.Geometry.SG32Spec

/-!
# Complete C² Hawking--Penrose branch interface

This module adds the compact spacelike hypersurface alternative to the actual C² HP package.  The
surface predicate is an explicit local C² chart adapter using the actual metric and derivative;
chart compatibility, embeddedness and the global causal contradiction remain fields of the core.
The resulting consumer is conditional on those fields and makes no smooth-to-C² identification.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Local actual C² spacelike chart data at a point of a candidate hypersurface. -/
def C2SpacelikeHypersurfaceAt (σ : (Fin 3 → ℝ) → X) (u₀ : Fin 3 → ℝ) : Prop :=
  (∀ᶠ u in 𝓝 u₀, σ u ∈ (chartAt E (σ u₀)).source) ∧
    ContDiffAt ℝ 2 (SG32Spec.surfRead (E := E) σ u₀) u₀ ∧
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      0 < SG32Spec.gBase S σ u₀ (SG32Spec.surfTan σ u₀ w) (SG32Spec.surfTan σ u₀ w))

/-- Compact, closed, nonempty actual C² spacelike hypersurface support.

The local witnesses are intentionally not called an embedded atlas: that compatibility is a
separate obligation in the global HP core.
-/
def C2CompactSpacelikeHypersurfaceLocal (Z : Set X) : Prop :=
  Z.Nonempty ∧ IsClosed Z ∧ IsCompact Z ∧
    ∀ x ∈ Z, ∃ (σ : (Fin 3 → ℝ) → X) (u₀ : Fin 3 → ℝ),
      σ u₀ = x ∧ S.C2SpacelikeHypersurfaceAt σ u₀

/-- The complete actual-C² HP trapping alternatives, including the compact hypersurface branch. -/
def C2HPTrappingDataComplete : Prop :=
  S.C2HPTrappingData ∨ ∃ Z : Set X, S.C2CompactSpacelikeHypersurfaceLocal Z

/-- Global contradiction obligations for the compact hypersurface branch. -/
structure C2HPGlobalCoreComplete : Prop where
  base : S.C2HPGlobalCore
  compact_spacelike : ∀ {Z : Set X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2CompactSpacelikeHypersurfaceLocal Z → False

/-- Conditional complete C² Hawking--Penrose consumer with all four registered alternatives. -/
theorem c2_hawking_penrose_complete_of_global_core
    [Fact (Module.finrank ℝ E = 4)]
    (hcore : S.C2HPGlobalCoreComplete) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric)
    (htrap : S.C2HPTrappingDataComplete) : ¬ S.C2IsCausallyComplete := by
  intro hcomp
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomp hR hgen
  rcases htrap with hbase | ⟨Z, hZ⟩
  · exact (S.c2_hawking_penrose_of_global_core hcore.base hchr hR hgen hbase) hcomp
  · exact hcore.compact_spacelike hchr hconj hZ

end LorentzSpacetimeC2

end SingularityLab.Geometry
