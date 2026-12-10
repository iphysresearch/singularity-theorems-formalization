import SingularityLab.Geometry.C2PastNullDevelopment

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Consume internally initialized global development and actual nonzero,
-- future, null initial velocity, with a genuinely negative past parameter.
example {A : Set X} {c : ℝ → X}
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (v₀ : E) (Θ : ℝ → ℝ), v₀ ≠ 0 ∧ S.IsFutureVecC2 (c 0) v₀ ∧
      (S.met (c 0)).g (chartAt E (c 0) (c 0)) v₀ v₀ = 0 ∧
      ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧ Θ (-1) < 0 ∧ Θ 0 = 0 ∧
      ∀ s ≤ 0, Θ s ∈ S.maxDom (c 0) v₀ 0 ∧ c s = S.maxGeo (c 0) v₀ 0 (Θ s) := by
  obtain ⟨q, v₀, Θ, h0q, hv₀, hcont, hmono, h0, htrace⟩ :=
    exists_c2_past_boundary_development hray hfront
  have hI := q.mem_interval h0q le_rfl
  have hgraph := q.graph 0 hI
  have hcausal := q.causal.2 (q.θ 0) hgraph.1
  refine ⟨v₀, Θ, ?_, ?_, ?_, hcont, hmono, ?_, h0, htrace⟩
  · rw [hv₀]
    exact hcausal.2.2.1
  · rw [hv₀, hgraph.2]
    exact hcausal.2.2.2.2
  · rw [hv₀, hgraph.2]
    exact q.null (q.θ 0) hgraph.1
  · simpa only [h0] using hmono (show (-1 : ℝ) ∈ Iic 0 by norm_num)
      (show (0 : ℝ) ≤ 0 by norm_num) (show (-1 : ℝ) < 0 by norm_num)

-- The generic exhaustion retains the original suffix exactly, including
-- its normalization, while extending into the same fixed maxGeo.
example {A : Set X} {c : ℝ → X} {p₀ : X} {v₀ : E}
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    (d₀ : C2BoundarySuffixDevelopment S A c p₀ v₀ (-1)) :
    ∃ Θ : ℝ → ℝ, ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧
      EqOn Θ d₀.f (Icc (-1) 0) ∧ Θ 0 = d₀.f 0 ∧
      ∀ s ≤ 0, Θ s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (Θ s) := by
  obtain ⟨Θ, hc, hm, heq, htrace⟩ := c2_boundary_development_exhaust hray hfront d₀
  exact ⟨Θ, hc, hm, heq, heq (by norm_num), htrace⟩

#print axioms LorentzSpacetimeC2.C2BoundarySuffixDevelopment.extend_left
#print axioms LorentzSpacetimeC2.c2_boundary_development_exhaust
#print axioms LorentzSpacetimeC2.exists_c2_past_boundary_development
end SingularityLab.Geometry
