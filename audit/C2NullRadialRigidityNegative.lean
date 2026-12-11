import SingularityLab.Geometry.C2NullRadialRigidity

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Expected failure: a causal segment may have timelike endpoints.
-- The indispensable endpoint nonchronology premise is deliberately omitted.
example {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {p : X}
    {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri) :
    ∀ t ∈ Icc a b, S.logQ e he Φ (c a) (c t) = 0 :=
  LorentzSpacetimeC2.logQ_eq_zero_of_c2_nonchron hcmp hc hcR haU hbU
end SingularityLab.Geometry
