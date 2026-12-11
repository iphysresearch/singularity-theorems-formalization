import SingularityLab.Geometry.SG38P07Spec
import SingularityLab.Geometry.P07PlusMain
import SingularityLab.Geometry.C2Example
import SingularityLab.Geometry.C2TwoChart

/-!
# SG-38 P-07+ track (separate from P-03): proofs of the search records

* `planeWaveFamilyNotPackage`: no plane wave carries the same-spacetime package — consumer of the
  frozen elimination `p07Plus_planeWave_elimination` (plane waves are not causally generic).  This
  covers the SG-37 objects `q ≡ 2`, `q ≡ −2` and every sign-changing profile.
* `twoChartNotSmooth`: the `eMinus` chart metric of the SG-38 P-03 control object is the strict SG-17
  metric, not `C³` on any neighbourhood of `0` (frozen `StrictC2.not_contDiffOn_three_g`).

No P-07+ witness is asserted: `P07PlusWitness` stays open (`OPEN_WITH_CONTROLS`).  This module is not
imported by any SG-38 P-03 module.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38P07Spec

open Filter Topology P07PlusSpec

/-- **P07-S1.** -/
theorem planeWaveFamilyNotPackage : PlaneWaveFamilyNotPackage := by
  intro q hq hpkg
  exact p07Plus_planeWave_elimination q hq hpkg.1.2.1

/-- **P07-S2.** -/
theorem twoChartNotSmooth : TwoChartNotSmooth := by
  intro V hV
  rw [TwoChart.metric_eMinus_g]
  exact StrictC2.not_contDiffOn_three_g V hV

/-- All SG-38 P-07+ search records. -/
theorem sg38P07Records : SG38P07Records := ⟨planeWaveFamilyNotPackage, twoChartNotSmooth⟩

end SG38P07Spec

end SingularityLab.Geometry
