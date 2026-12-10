import SingularityLab.Geometry.C2SpacetimeBridgeDefs
import SingularityLab.Geometry.C2Bridge
import SingularityLab.Geometry.AlongODE

/-!
# SG-19 bridge: one-way consistency of the `C²` space-time layer with the frozen smooth layer

For every frozen smooth `S : LorentzSpacetime E X`, the lowered `S.toC2 : LorentzSpacetimeC2 E X`
has the same atlas, the same chart metric fields and time orientation, and on the same `γ`/`I`
the new space-time geodesic and maximal predicates are **equivalent** to the frozen ones; the
preferred-chart velocity `vel` is the same (metric-independent) object and the metric velocity norm
is the same.  This is a consistency check only: the SG-19 core theorems never take a smooth
space-time as input, and no `C²` space-time is turned back into a smooth one.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

theorem toC2_metric (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) :
    S.toC2.metric e he = (S.metric e he).toC2 := rfl

theorem toC2_isSpacetimeGeodesic_iff (γ : ℝ → X) (I : Set ℝ) :
    S.toC2.IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I := by
  simp only [LorentzSpacetimeC2.IsSpacetimeGeodesic, LorentzSpacetime.IsSpacetimeGeodesic,
    toC2_metric, LorentzMetric.isGeodesic_toC2_iff]

theorem toC2_isMaximal_iff (γ : ℝ → X) (I : Set ℝ) :
    S.toC2.IsMaximalSpacetimeGeodesic γ I ↔ S.IsMaximalSpacetimeGeodesic γ I := by
  simp only [LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    LorentzSpacetime.IsMaximalSpacetimeGeodesic, toC2_isSpacetimeGeodesic_iff]

theorem toC2_gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : S.toC2.gA γ V W t = S.gA γ V W t := rfl

/-- **One-way bridge** (all four statements). -/
theorem toC2_bridge :
    (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      (S.toC2.metric e he).U = (S.metric e he).U ∧ (S.toC2.metric e he).g = (S.metric e he).g ∧
        S.toC2.timeField e he = S.timeField e he) ∧
    (∀ (γ : ℝ → X) (I : Set ℝ), S.toC2.IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I) ∧
    (∀ (γ : ℝ → X) (I : Set ℝ),
      S.toC2.IsMaximalSpacetimeGeodesic γ I ↔ S.IsMaximalSpacetimeGeodesic γ I) ∧
    (∀ (γ : ℝ → X) (t : ℝ), S.toC2.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) t) :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, S.toC2_isSpacetimeGeodesic_iff, S.toC2_isMaximal_iff,
    fun γ t => S.toC2_gA γ _ _ t⟩

end LorentzSpacetime

end SingularityLab.Geometry
