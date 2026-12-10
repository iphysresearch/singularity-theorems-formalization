import SingularityLab.Geometry.C2PWNullRadialImage

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Deliberately omit endpoint nonchronology: causal curves may bend between
-- timelike-related endpoints, so the straight radial image is not forced.
example {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {p : X}
    {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri) :
    c '' Icc a b = S.radialC e Φ (c a) (c b) '' Icc (0 : ℝ) 1 :=
  LorentzSpacetimeC2.c2_pw_null_radial_image hcmp hc hcR haU hbU
end SingularityLab.Geometry
