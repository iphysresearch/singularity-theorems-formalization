import SingularityLab.Geometry.C2LocalCausalClosed

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)
variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

-- No dimension, smooth-source or global causality premise is supplied.
example (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri) :
    IsClosed {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} :=
  LorentzSpacetimeC2.isClosed_local_causIn hcmp hK hKU

-- Consumer is about actual segments, with the resulting connection explicitly in the outer ball.
example (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot] {c : ι → ℝ → X} {a b : ι → ℝ} {x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K) :
    x ∈ K ∧ y ∈ K ∧ S.CausIn (chartBallSet e (e p) ro) x y :=
  LorentzSpacetimeC2.local_causIn_of_segment_tendsto hcmp hK hKU hx hy hc

#print axioms LorentzSpacetimeC2.isClosed_logRel0
#print axioms LorentzSpacetimeC2.isClosed_local_causIn
#print axioms LorentzSpacetimeC2.local_causIn_of_tendsto
#print axioms LorentzSpacetimeC2.local_causIn_of_segment_tendsto
end SingularityLab.Geometry
