import SingularityLab.Geometry.C2LocalCausalClosed

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Interface control: True cannot replace the required closedness certificate for K.
example {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : True) (hKU : K ⊆ chartBallSet e (e p) ri) :
    IsClosed {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} := by
  exact LorentzSpacetimeC2.isClosed_local_causIn hcmp hK hKU
end SingularityLab.Geometry
