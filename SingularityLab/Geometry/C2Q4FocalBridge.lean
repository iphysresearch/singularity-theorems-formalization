import SingularityLab.Geometry.C2Q4Spec
import SingularityLab.Geometry.SG34Bridge

/-!
# Q4 compact-support to SG34 focal-input bridge

Every local null-normal chart stored in `C2CompactSurfaceSupport` can be fed to the
already proved SG34 focal-screen theorem.  This is only a pointwise input bridge: it
does not add null expansions, trappedness, an embedded compatible atlas, or a global
congruence witness.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

theorem c2Q4_surface_focal_input (D : C2Q4CompactnessData S) :
    ∀ x ∈ D.surface.carrier,
      ∃ (σ : (Fin 2 → ℝ) → X) (ℓ : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ),
        σ u₀ = x ∧ SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀ ∧
          SG34Spec.SurfaceFocalScreen S := by
  intro x hx
  obtain ⟨σ, ℓ, u₀, hσx, hσ⟩ := D.surface.local_surface x hx
  exact ⟨σ, ℓ, u₀, hσx, hσ, SG34Spec.surfaceFocalScreen S⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
