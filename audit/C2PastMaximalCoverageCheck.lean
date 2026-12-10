import SingularityLab.Geometry.C2PastMaximalCoverage

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- A closed actual source and a nonreachable boundary point now supply
-- an entire maximal past geodesic with no timelike pair on that past trace.
example {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        S.gA (S.maxGeo z v₀ 0) (vel (S.maxGeo z v₀ 0)) (vel (S.maxGeo z v₀ 0)) t = 0) ∧
      ∀ s ∈ S.maxDom z v₀ 0, s ≤ 0 → ∀ t ∈ S.maxDom z v₀ 0, t ≤ 0 →
        ¬ S.C2Chron (S.maxGeo z v₀ 0 s) (S.maxGeo z v₀ 0 t) := by
  obtain ⟨v₀, hvne, hvfuture, hmax, hnull, hfront⟩ :=
    exists_c2PastMaximalBoundaryTrace_of_closed hA hz hzJ
  exact ⟨v₀, hvne, hvfuture, hmax, hnull, fun s hs hs0 t ht ht0 =>
    not_c2Chron_of_mem_frontier (hfront s hs hs0) (hfront t ht ht0)⟩

-- The exact maximal past image means every actual maximal past parameter
-- is represented by an original past parameter, not only approached locally.
example {A : Set X} {c : ℝ → X}
    (hray : S.C2PastCausalRay c) (hno : C2NoPastEnd c)
    (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (v₀ : E) (Θ : ℝ → ℝ), ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧
      Θ 0 = 0 ∧ ∀ r ∈ S.maxDom (c 0) v₀ 0, r ≤ 0 → ∃ s ≤ 0, Θ s = r := by
  obtain ⟨v₀, Θ, hvne, hvfuture, hmax, hnull, hc, hm, h0, himg, heq, hf⟩ :=
    exists_c2_maximalPastBoundaryTrace hray hno hfront
  refine ⟨v₀, Θ, hc, hm, h0, ?_⟩
  intro r hr hr0
  have hrimg : r ∈ Θ '' Iic 0 := by rw [himg]; exact ⟨hr, hr0⟩
  exact hrimg

#print axioms LorentzSpacetimeC2.c2_past_development_maximal_image
#print axioms LorentzSpacetimeC2.exists_c2_maximalPastBoundaryTrace
#print axioms LorentzSpacetimeC2.exists_c2PastMaximalBoundaryTrace_of_closed
end SingularityLab.Geometry
