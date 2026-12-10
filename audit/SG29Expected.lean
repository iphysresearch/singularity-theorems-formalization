import SingularityLab

/-!
# SG-29: expected targets fixed before the proofs

`§0 (P0)` entries have the **exact** types of the named propositions of
`SingularityLab/Geometry/SG29P0Spec.lean`, written, type-checked and committed at C1 = `d84c7ff`
**before** the P0 proof (`3ac85e1`).  Each is closed by a production theorem of exactly that type.

The SG-29 main titles are added here as further C1 blocks of this round, each before its proof.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG29Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section P0Half

noncomputable section
open _root_.SingularityLab.Geometry.HalfSpace

example : SG29Spec.SHNullRadialChainConsumption := SG29Spec.shNullRadialChainConsumption

example : SG29Spec.SHNullChainReadings := SG29Spec.shNullChainReadings

end

end P0Half

/-! ### §7 controls (registered after the general root; deviation disclosed in `notes/SG29_C1.md`)

Each entry has the **exact** type of the named control proposition of `SG29CtlSpec`, and is closed by
a production theorem whose statement is literally that proposition. -/

section Controls29

open _root_.SingularityLab.Geometry.SG29Spec

example : SG29Spec.ControlSHTLSplice := SG29Spec.controlSHTLSplice

example : SG29Spec.ControlSHNullSplice := SG29Spec.controlSHNullSplice

example : SG29Spec.ControlSHNullCornerSurgery := SG29Spec.controlSHNullCornerSurgery

example : SG29Spec.ControlSHNonlinearParam := SG29Spec.controlSHNonlinearParam

example : SG29Spec.ControlTwoChartStrict29 := SG29Spec.controlTwoChartStrict29

end Controls29

end SG29Expected

end SingularityLab
