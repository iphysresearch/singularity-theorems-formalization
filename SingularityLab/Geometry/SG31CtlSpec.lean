import SingularityLab.Geometry.SG31Spec
import SingularityLab.Geometry.SG23CtlSpec

/-!
# SG-31 C1 (control part): the frozen plane-wave model `Spw` consumed by the SG-31 roots

Written and type-checked before any SG-31 proof, together with `SG31Spec`.  Only `SG23Spec.Spw`
(the actual `C²` plane wave with `q ≡ 2`) and its axes are used.

* `CtlPWTimelike30PK` — the unit timelike axis `PlaneWave.gamT` is a complete, **maximal** actual
  geodesic, `Ric(γ',γ') = 2 ≥ 0` (hence `PlateauAverageNonneg`), and it has the actual conjugate
  pair `(0, π)`.
* `CtlPWNull30PK` — the null axis `PlaneWave.gamN` is a complete, maximal actual non-zero null
  geodesic, `Ric = 2`, and it has the actual conjugate pair `(0, π)` (screen field `sin t • e₂`).
* `CtlNonGenericK` — the `∂_v` axis `PlaneWave.gamK` is **not** generic (its tidal form vanishes
  identically), so the M2 root's genericity hypothesis genuinely fails on an actual geodesic.
* `CtlRootsOnSpw` — the SG-31 main root instantiated at the actual space-time `Spw` (an actual
  `C²` geometry, not an abstract interface).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG31Spec

open ContinuousLinearMap Filter Topology Set Manifold MatrixODE
open Minkowski (E4 ev)

/-- (Control) the unit timelike axis of `Spw`. -/
def CtlPWTimelike30PK : Prop :=
  SG23Spec.Spw.IsMaximalSpacetimeGeodesic PlaneWave.gamT univ ∧
    (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamT (vel PlaneWave.gamT) (vel PlaneWave.gamT) t = -1) ∧
    (∀ t : ℝ, SG23Spec.Spw.ricA PlaneWave.gamT t = 2) ∧
    PlateauAverageNonneg (SG23Spec.Spw.ricA PlaneWave.gamT) ∧
    SG23Spec.Spw.IsConjugateAlong PlaneWave.gamT univ 0 Real.pi

/-- (Control) the null axis of `Spw`. -/
def CtlPWNull30PK : Prop :=
  SG23Spec.Spw.IsMaximalSpacetimeGeodesic PlaneWave.gamN univ ∧
    (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (vel PlaneWave.gamN) t = 0) ∧
    (∀ t : ℝ, vel (E := E4) PlaneWave.gamN t ≠ 0) ∧
    (∀ t : ℝ, SG23Spec.Spw.ricA PlaneWave.gamN t = 2) ∧
    PlateauAverageNonneg (SG23Spec.Spw.ricA PlaneWave.gamN) ∧
    SG23Spec.Spw.IsConjugateAlong PlaneWave.gamN univ 0 Real.pi

/-- (Negative control) the `∂_v` direction of `Spw` is nowhere generic. -/
def CtlNonGenericK : Prop :=
  ∀ x : E4, ¬ IsGenericAtC2 SG23Spec.Spw x (ev 1)

/-- (Control) the SG-31 main root at the actual space-time `Spw`. -/
def CtlRootsOnSpw : Prop :=
  SG31MainRoot SG23Spec.Spw

end SG31Spec

end SingularityLab.Geometry
