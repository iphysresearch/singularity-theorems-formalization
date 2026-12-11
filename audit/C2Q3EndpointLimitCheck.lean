import SingularityLab.Geometry.C2Q3EndpointLimit

set_option autoImplicit false

namespace SingularityLab.Geometry

open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check c2_global_causal_of_segment_limit
#print axioms c2_global_causal_of_segment_limit
#check c2_global_chronological_of_segment_limit_tail
#print axioms c2_global_chronological_of_segment_limit_tail
#check c2_global_chronological_of_segment_limit_head
#print axioms c2_global_chronological_of_segment_limit_head

example
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot]
    {c : ι → ℝ → X} {a b : ι → ℝ} {x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K) :
    S.C2Caus x y :=
  c2_global_causal_of_segment_limit hcmp hK hKU hx hy hc

end LorentzSpacetimeC2
end SingularityLab.Geometry
