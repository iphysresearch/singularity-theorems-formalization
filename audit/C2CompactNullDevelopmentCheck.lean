import SingularityLab.Geometry.C2CompactNullDevelopment

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Consume an internally initialized actual compact boundary development.
example {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    (hab : a < b) (hb0 : b ≤ 0) :
    ∃ (v₀ : E) (f : ℝ → ℝ), ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      f a < 0 ∧ f b = 0 ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom (c b) v₀ 0 ∧ c s = S.maxGeo (c b) v₀ 0 (f s)) := by
  obtain ⟨v₀, f, qL, RL, haL, hf, hm, hfb, htrace, hleft⟩ :=
    exists_c2_past_boundary_compact_development hray hfront hab.le hb0
  refine ⟨v₀, f, hf, hm, ?_, hfb, htrace⟩
  simpa only [hfb] using hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

-- Extend another compact prefix using the output actual left arc/germ.
example {A : Set X} {c : ℝ → X} {a b d : ℝ}
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    (hda : d ≤ a) (hab : a ≤ b) (hb0 : b ≤ 0) :
    ∃ (v₀ : E) (f g : ℝ → ℝ),
      ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧ f b = 0 ∧
      ContinuousOn g (Icc d a) ∧ StrictMonoOn g (Icc d a) ∧
      g a = f a ∧ ∀ s ∈ Icc d a, g s ∈ S.maxDom (c b) v₀ 0 ∧
        c s = S.maxGeo (c b) v₀ 0 (g s) := by
  obtain ⟨v₀, f, qL, RL, haL, hf, hm, hfb, htrace, hleft⟩ :=
    exists_c2_past_boundary_compact_development hray hfront hab hb0
  obtain ⟨g, qLL, RLL, hdL, hg, hmg, hgtrace, hgleft, hgright⟩ :=
    c2_past_boundary_compact_development hray hfront hda (hab.trans hb0) qL RL haL
  refine ⟨v₀, f, g, hf, hm, hfb, hg, hmg, ?_, hgtrace⟩
  exact (hgright.trans hleft.symm).eq_of_nhdsWithin (hab.trans hb0)

#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.window_open
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.mem_interval
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.interval_eventually
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.Realization.continuous
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.Realization.strictMono
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.Realization.trace
#print axioms LorentzSpacetimeC2.C2BoundaryArcChart.transport
#print axioms LorentzSpacetimeC2.c2_boundary_arc_chart_cover
#print axioms LorentzSpacetimeC2.c2_boundary_compact_development
#print axioms LorentzSpacetimeC2.c2_past_boundary_compact_development
#print axioms LorentzSpacetimeC2.exists_c2_past_boundary_compact_development
end SingularityLab.Geometry
