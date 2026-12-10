import SingularityLab

/-!
# SG-21: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG21Spec.lean`, which were written, type-checked and committed at
C1 = `ad7a91db9630d4e81cab1f218359fa0f2688ff95` (2026-11-04 11:44 +08) **before** any SG-21 main
proof (`SG21Spec.lean` must be byte-identical to its C1 blob `816743ca…`).  No revision of any C1
proposition was made.  Each proof is a production theorem applied directly; the C1 definitions are
unfolded only definitionally, never weakened.

* §3–§5 general: `SprayDerivative`, `LocalPhaseFlow`, `ChartVariation`, `PhaseChart`,
  `VariationJacobi`, `JacobiRealization`.
* §6 controls: `ControlPosition`, `ControlCorrection`, `ControlVelocity`, `NegativeSpray`,
  `NegativeLinear`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG21Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

/-! ### §3–§5 general -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example : SG21Spec.SprayDerivative E := spray_derivative

example : SG21Spec.LocalPhaseFlow E := local_phase_flow

example : SG21Spec.ChartVariation E := chart_variation

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG21Spec.PhaseChart S := phase_chart S

example (S : LorentzSpacetimeC2 E X) : SG21Spec.VariationJacobi S := variation_jacobi S

example (S : LorentzSpacetimeC2 E X) : SG21Spec.JacobiRealization S := jacobi_realization S

end General

/-! ### §6 controls on the SG-19/20 strict two-chart space-time -/

section Control

example : SG21Spec.ControlPosition := TwoChart.control_position

example : SG21Spec.ControlCorrection := TwoChart.control_correction

example : SG21Spec.ControlVelocity := TwoChart.control_velocity

example : SG21Spec.NegativeSpray := TwoChart.negative_spray

example : SG21Spec.NegativeLinear := TwoChart.negative_linear

end Control

end SG21Expected

end SingularityLab
