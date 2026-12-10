import SingularityLab.Geometry.C2LocalCausalClosed
import SingularityLab.Geometry.C2Q3Continuation
import SingularityLab.Geometry.C2PushUp

/-!
# Q3 endpoint-limit to global causal continuation

This module closes one explicit interface in the local-to-global chain.  A filter family of
actual finite piecewise `C²` causal segments, whose endpoints converge inside one local
comparison chart and whose images stay in a closed inner set, yields a global `C2Caus`
relation between the endpoint limits.  The local chart and closedness hypotheses remain
explicit; no global `J⁺` closedness, limit-curve theorem, or global hyperbolicity is inferred.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Endpoint limits of actual locally causal segments give the corresponding global causal
relation.  The conclusion is global only in the sense of the existing `C2Caus` existential
definition; all geometric compactness and chart hypotheses remain local and explicit. -/
theorem c2_global_causal_of_segment_limit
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
    S.C2Caus x y := by
  have hlocal := local_causIn_of_segment_tendsto (S := S) hcmp hK hKU hx hy hc
  exact causIn_to_global S hlocal.2.2

/-- A strict chronological tail upgrades an endpoint-limit causal relation to chronology.

The endpoint-limit hypotheses remain exactly those of
`c2_global_causal_of_segment_limit`; the strict tail is an explicit global actual finite
timelike curve.  No openness or global-hyperbolicity assumption is hidden in this upgrade. -/
theorem c2_global_chronological_of_segment_limit_tail
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot]
    {c : ι → ℝ → X} {a b : ι → ℝ} {x y z : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K)
    (hyz : S.C2Chron y z) :
    S.C2Chron x z := by
  exact (c2_global_causal_of_segment_limit hcmp hK hKU hx hy hc).trans_chron hyz

/-- A strict chronological head upgrades an endpoint-limit causal relation to chronology. -/
theorem c2_global_chronological_of_segment_limit_head
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot]
    {c : ι → ℝ → X} {a b : ι → ℝ} {w x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K)
    (hwx : S.C2Chron w x) :
    S.C2Chron w y := by
  exact hwx.trans_caus (c2_global_causal_of_segment_limit hcmp hK hKU hx hy hc)

end LorentzSpacetimeC2
end SingularityLab.Geometry
