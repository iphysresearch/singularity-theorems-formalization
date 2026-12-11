import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_SG32Spec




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









end LorentzSpacetimeC2

end SingularityLab.Geometry
