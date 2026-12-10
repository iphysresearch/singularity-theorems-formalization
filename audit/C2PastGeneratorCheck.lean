import SingularityLab.Geometry.C2PastGenerator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- A real consumer of the new production theorem and its boundary achronality:
-- every nonpositive point lies on the boundary, reaches z causally, and no two
-- nonpositive points can be joined chronologically in the original orientation.
example {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ β : ℝ → X, β 0 = z ∧ S.C2PastCausalRay β ∧
      LorentzSpacetimeC2.C2NoPastEnd β ∧
      (∀ s ≤ 0, β s ∈ frontier (S.C2IFut A) ∧ S.C2Caus (β s) z) ∧
      (∀ s ≤ 0, ∀ t ≤ 0, ¬ S.C2Chron (β s) (β t)) := by
  obtain ⟨β, h0, hray, hend, hfront, hcaus⟩ :=
    LorentzSpacetimeC2.exists_c2PastGenerator hA hz hzJ
  exact ⟨β, h0, hray, hend, fun s hs => ⟨hfront s hs, hcaus s hs⟩,
    fun s hs t ht => LorentzSpacetimeC2.not_c2Chron_of_mem_frontier
      (hfront s hs) (hfront t ht)⟩

#print axioms LorentzSpacetimeC2.not_c2Chron_of_mem_frontier
#print axioms LorentzSpacetimeC2.exists_c2PastGenerator
end SingularityLab.Geometry
