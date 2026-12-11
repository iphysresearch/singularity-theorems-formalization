import SingularityLab

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) (D : LorentzSpacetimeC2.C2Q4CompactnessData S) :
    ∀ x ∈ D.surface.carrier,
      ∃ (σ : (Fin 2 → ℝ) → X) (ℓ : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ),
        σ u₀ = x ∧ SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀ ∧
          SG34Spec.SurfaceFocalScreen S :=
  S.c2Q4_surface_focal_input D

end SingularityLab.Geometry
