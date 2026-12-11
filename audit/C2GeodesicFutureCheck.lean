import SingularityLab.Geometry.C2GeodesicFuture

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

example {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0, vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
        S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (S.maxGeo z v₀ 0) t) ∧
        S.gA (S.maxGeo z v₀ 0) (vel (S.maxGeo z v₀ 0))
          (vel (S.maxGeo z v₀ 0)) t = 0) ∧
      ∀ t ∈ S.maxDom z v₀ 0, t ≤ 0 → S.maxGeo z v₀ 0 t ∈ frontier (S.C2IFut A) := by
  obtain ⟨v₀, hvne, hvfuture, hmax, hprops, hfront⟩ :=
    LorentzSpacetimeC2.exists_c2PastNullBoundaryGenerator_of_closed hA hz hzJ
  refine ⟨v₀, hvne, hvfuture, hmax, ?_, hfront⟩
  intro t ht
  exact hprops t ht

#print axioms LorentzSpacetimeC2.IsSpacetimeGeodesic.vel_ne_zero_of_initial
#print axioms LorentzSpacetimeC2.IsSpacetimeGeodesic.future_causal_of_initial
#print axioms LorentzSpacetimeC2.IsSpacetimeGeodesic.ccPiece_of_initial
#print axioms LorentzSpacetimeC2.exists_c2PastNullBoundaryGenerator_of_closed

end SingularityLab.Geometry
