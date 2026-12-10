import SingularityLab

/-!
# SG-29R: expected targets fixed before the proofs

This harness registers the **exact** types of the SG-29R named propositions.  The strong rigidity
target and the four strong control targets were written and type-checked before their proofs
(`f6c34f9`, `673d420`), and each entry is closed by a production theorem of exactly that type
(`SG29RStrong.rigidityStrongProps`, `SG29RCtl.controlSHNonlinStrong`, `controlSHTLStrong`,
`controlSHNullStrong`, `controlTwoChartStrong`).
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG29RExpected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Rigidity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG29RSpec.RigidityStrongProps S :=
  LorentzSpacetimeC2.rigidityStrongProps S

end

end Rigidity

section Controls

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.StrictC2

example : SG29RSpec.ControlSHNonlinStrong := SG29RSpec.controlSHNonlinStrong

example : SG29RSpec.ControlSHTLStrong := SG29RSpec.controlSHTLStrong

example : SG29RSpec.ControlSHNullStrong := SG29RSpec.controlSHNullStrong

example : SG29RSpec.ControlTwoChartStrong := SG29RSpec.controlTwoChartStrong

end Controls

end SG29RExpected

end SingularityLab
