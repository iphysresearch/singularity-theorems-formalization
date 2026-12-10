import SingularityLab

/-!
# SG-23: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG23Spec.lean` / `SG23CtlSpec.lean`, which were written, type-checked
and committed at C1 = `bc5d02c9874ab4784f126fa90e0b26cf7fdea973` **before** any SG-23 main proof
(`SG23Spec.lean`, `SG23CtlSpec.lean`, `C2RadialDefs.lean` must be byte-identical to their C1
blobs `f3539c84…`, `9662ea06…`, `9b730d8c…`).  No revision of any C1 proposition was made.
Each proof is a production theorem applied directly.

* §3–§4 general: `RadialSecondVariation`; §5 general: `TimelikeSecondVariation`.
* §6 controls: `ControlTwoChart`, `ControlTwoChartSharp`, `ControlPlaneWave`.
* §7 negative controls: `NegativeEndpointDrift`, `NegativeTangential`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG23Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example : SG23Spec.RadialSecondVariation (E := E) (X := X) := radialSecondVariation

example : SG23Spec.TimelikeSecondVariation (E := E) (X := X) := timelikeSecondVariation

end General

example : SG23Spec.ControlTwoChart := control_twoChart

example : SG23Spec.ControlTwoChartSharp := control_twoChartSharp

example : SG23Spec.ControlPlaneWave := control_planeWave

example : SG23Spec.NegativeEndpointDrift := negative_endpointDrift

example : SG23Spec.NegativeTangential := negative_tangential

end SG23Expected

end SingularityLab
