import SingularityLab.Geometry.P07PlusSpec
import SingularityLab.Geometry.C2TwoChartDefs

/-!
# SG-38 C1, P-07+ track (separate from P-03): independent witness search records

Registered **before** any SG-38 P-07+ proof.  The P-07+ track keeps its frozen definitions
(`P07PlusSpec`: `HFixed`, `NewFixed`, `OldFixed`, `P07PlusSameSpacetimePackage`, `P07PlusWitness`) and
is **not** imported by any SG-38 P-03 module.  No witness is asserted here; `P07PlusWitness` stays
open (`OPEN_WITH_CONTROLS`).

* `PlaneWaveFamilyNotPackage`: no plane wave `PlaneWave.spacetime q` (any smooth profile, including
  sign-changing `q` along which negative Ricci is compensated by averaging, and the SG-37 objects
  `q ≡ 2`, `q ≡ −2`) carries the same-spacetime package (consumer of the frozen elimination: plane
  waves are not causally generic).
* `TwoChartNotSmooth`: the chart metric of the SG-38 P-03 control object `TwoChart.S` is not `C³` on any
  neighbourhood of the origin of the `eMinus` chart, so that object is not the `C²` reading of a smooth
  (`LorentzSpacetime`) space-time in that chart; the smooth-layer P-07+ predicates do not apply to it.

No weakening or novelty is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38P07Spec

open Filter Topology P07PlusSpec

/-- **P07-S1: the plane-wave family carries no same-spacetime package.** -/
def PlaneWaveFamilyNotPackage : Prop :=
  ∀ (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q),
    ¬ P07PlusSameSpacetimePackage (PlaneWave.spacetime q hq)

/-- **P07-S2: the SG-38 P-03 control object is not smooth near the origin of `eMinus`.** -/
def TwoChartNotSmooth : Prop :=
  ∀ V ∈ 𝓝 (0 : StrictC2.E4),
    ¬ ContDiffOn ℝ 3 (TwoChart.S.metric TwoChart.eMinus TwoChart.eMinus_mem).g V

/-- All SG-38 P-07+ search records. -/
def SG38P07Records : Prop := PlaneWaveFamilyNotPackage ∧ TwoChartNotSmooth

end SG38P07Spec

end SingularityLab.Geometry
