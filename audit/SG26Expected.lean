import SingularityLab

/-!
# SG-26: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG26Spec.lean` / `SG26CtlSpec.lean`, which were written, type-checked
and committed at C1 = `a687b0076915c1444a2ecab439a39eab34ce1573` **before** any SG-26 main proof
(`SG26Spec.lean`, `SG26CtlSpec.lean`, `C2ExpDefs.lean` must be byte-identical to their C1 blobs,
checked by `scripts/sg26_identity.py`).  No revision of any C1 proposition was made.  Each proof is
a production theorem applied directly.

* §4: `ExpCommonDomain`, `ExpZeroSection`.
* §5: `ExpTwoPointLog`.
* §6: `ExpRadial`, `ExpGauss`, `UniformLocalExp` (general main root).
* §7.2 general: `ExpChartChange`.
* §7 controls: `ControlHalfExp`, `NegativeHalfExpDomain`, `ControlTwoChartExp`,
  `ControlPWExpKernel`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG26Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpCommonDomain S :=
  LorentzSpacetimeC2.expCommonDomain S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpZeroSection S :=
  LorentzSpacetimeC2.expZeroSection S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpTwoPointLog S :=
  LorentzSpacetimeC2.expTwoPointLog S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpRadial S :=
  LorentzSpacetimeC2.expRadial S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpGauss S :=
  LorentzSpacetimeC2.expGauss S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.UniformLocalExp S :=
  LorentzSpacetimeC2.uniformLocalExp S
example (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpChartChange S :=
  LorentzSpacetimeC2.expChartChange S

end General

example : SG26Spec.ControlHalfExp := HalfSpace.controlHalfExp
example : SG26Spec.NegativeHalfExpDomain := HalfSpace.negativeHalfExpDomain
example : SG26Spec.ControlTwoChartExp := TwoChart.controlTwoChartExp
example : SG26Spec.ControlPWExpKernel := PlaneWave.controlPWExpKernel

end SG26Expected

end SingularityLab
