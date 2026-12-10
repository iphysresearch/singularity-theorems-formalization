import SingularityLab

/-!
# SG-28: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG28Spec.lean` / `SG28CtlSpec.lean`, which were written, type-checked and
committed at C1 = `c4923eb298057c1f97c31be409c6151cbcd5f21b` **before** any SG-28 main proof, and
each proposition is closed by a production theorem of exactly that stated type (no statement is
weakened and no conclusion is carried in a hypothesis).

* §3: `SpliceProps` (actual splice, both closed pieces, PW causal, endpoints, additive actual time).
* §4: `CornerStrictProps` (actual strict corner comparison + actual longer radial competitor) and
  `CornerEqualityProps` (the necessary equality condition).
* §6: `RadialChainProps` (direct consumption of the two actual radial curves).
* §6a: `CornerShrinkProps` (internal shortening at an arbitrary actual corner).
* Root: `LocalCornerComparison` (one common `ρ, κ, ro, ri, Φ` carrying every block).
* §7 controls: `ControlSHNullCorner`, `ControlSHTimelikeCorner`,
  `ControlSHProportionalEquality`, `ControlTwoChartStrict`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG28Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG28Spec.SpliceProps S :=
  LorentzSpacetimeC2.spliceProps S

example (S : LorentzSpacetimeC2 E X) : SG28Spec.CornerShrinkProps S :=
  LorentzSpacetimeC2.shrinkProps S

example (S : LorentzSpacetimeC2 E X) : SG28Spec.LocalCornerComparison S :=
  LorentzSpacetimeC2.localCornerComparison S

example {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hdata : SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : SG27Spec.PWCausalCompareProps S e he (e p) ro Φ)
    (hRM : SG27Spec.RadialMaxProps S e he (e p) ro ri Φ) :
    SG28Spec.CornerStrictProps S e he (e p) ro ri Φ :=
  LorentzSpacetimeC2.cornerStrictProps hdata hPWC hRM

example {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hdata : SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : SG27Spec.PWCausalCompareProps S e he (e p) ro Φ) :
    SG28Spec.CornerEqualityProps S e he (e p) ro ri Φ :=
  LorentzSpacetimeC2.cornerEqualityProps hdata hPWC

example {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hdata : SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : SG27Spec.PWCausalCompareProps S e he (e p) ro Φ)
    (hRM : SG27Spec.RadialMaxProps S e he (e p) ro ri Φ) :
    SG28Spec.RadialChainProps S e he (e p) ro ri Φ :=
  LorentzSpacetimeC2.radialChainProps hdata hPWC hRM

end General

example : SG28Spec.ControlSHNullCorner := HalfSpace.controlSHNullCorner
example : SG28Spec.ControlSHTimelikeCorner := HalfSpace.controlSHTimelikeCorner
example : SG28Spec.ControlSHProportionalEquality := HalfSpace.controlSHProportionalEquality
example : SG28Spec.ControlTwoChartStrict := TwoChart.controlTwoChartStrict

end SG28Expected

end SingularityLab
