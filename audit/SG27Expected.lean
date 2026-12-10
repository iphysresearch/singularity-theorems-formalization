import SingularityLab

/-!
# SG-27: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG27Spec.lean` / `SG27CtlSpec.lean`, which were written, type-checked
and committed at C1 = `c9a174a0c803c9f92a4c000874fe2e52a6b00469` **before** any SG-27 main proof
(`SG27Spec.lean`, `SG27CtlSpec.lean`, `C2CausalDefs.lean` must be byte-identical to their C1 blobs,
checked by `scripts/sg27_identity.py`).  No revision of any C1 proposition was made.  Each proof is
a production theorem applied directly.

* §4: `LocalCausalData`.
* §5: `LocalPieceComparison` (single causal/timelike pieces, null/zero boundary).
* §3: `PWProperTime` (actual finite piecewise proper time).
* §6: `LocalPWComparison`, and the main root `LocalCausalComparison` (same `ρ, κ, ro, ri, Φ`:
  data, single pieces, finite piecewise comparison, local connections on `U`, radial attainment).
* §7 controls: `ControlHalfCorner`, `ControlHalfBoundary`, `ControlTwoChartCompare`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG27Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG27Spec.LocalCausalData S :=
  LorentzSpacetimeC2.localCausalData S
example (S : LorentzSpacetimeC2 E X) : SG27Spec.LocalPieceComparison S :=
  LorentzSpacetimeC2.localPieceComparison S
example (S : LorentzSpacetimeC2 E X) : SG27Spec.PWProperTime S :=
  LorentzSpacetimeC2.pwProperTime S
example (S : LorentzSpacetimeC2 E X) : SG27Spec.LocalPWComparison S :=
  LorentzSpacetimeC2.localPWComparison S
example (S : LorentzSpacetimeC2 E X) : SG27Spec.LocalCausalComparison S :=
  LorentzSpacetimeC2.localCausalComparison S

end General

example : SG27Spec.ControlHalfCorner := HalfSpace.controlHalfCorner
example : SG27Spec.ControlHalfBoundary := HalfSpace.controlHalfBoundary
example : SG27Spec.ControlTwoChartCompare := TwoChart.controlTwoChartCompare

end SG27Expected

end SingularityLab
