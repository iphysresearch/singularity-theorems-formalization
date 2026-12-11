import SingularityLab

/-!
# SG-22: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG22Spec.lean`, which were written, type-checked and committed at
C1 = `d1e2f4356e86a300e25371d5b064e8eaefc62748` (2026-11-04 17:11 +08) **before** any SG-22 main
proof (`SG22Spec.lean` must be byte-identical to its C1 blob `d57c8bb6…`; the input construction
`C2HalfDefs.lean` likewise to its C1 blob `22106deb…`).  No revision of any C1 proposition was
made.  Each proof is a production theorem applied directly.

* §3–§5 general: `CompactSegment` (one family `C` with `FamilyProps`, `VariationProps`,
  `RealizationProps`, `EndpointProps`).
* §6 controls: `ControlCompactT`, `ControlCompactN`.
* §7 negative controls: `NegativeChartBoundary`, `NegativeHalfspace`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG22Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG22Spec.CompactSegment S :=
  LorentzSpacetimeC2.compact_segment S

end General

example : SG22Spec.ControlCompactT := TwoChart.control_compactT

example : SG22Spec.ControlCompactN := TwoChart.control_compactN

example : SG22Spec.NegativeChartBoundary := TwoChart.negative_chartBoundary

example : SG22Spec.NegativeHalfspace := HalfSpace.negative_halfspace

end SG22Expected

end SingularityLab
