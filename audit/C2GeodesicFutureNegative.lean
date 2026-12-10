import SingularityLab.Geometry.C2GeodesicFuture

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Omitting the initial future-direction premise must not manufacture future
-- propagation from geodesic and causal data alone.
example {γ : ℝ → X} {I : Set ℝ}
    (hgeo : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hv₀ : vel (E := E) γ t₀ ≠ 0)
    (hcausal₀ : S.gA γ (vel γ) (vel γ) t₀ ≤ 0) :
    ∀ t ∈ I, S.IsFutureVecC2 (γ t) (vel γ t) := by
  exact fun t ht => (hgeo.future_causal_of_initial ht₀ hv₀ hcausal₀).2.2.2 t ht

end SingularityLab.Geometry
