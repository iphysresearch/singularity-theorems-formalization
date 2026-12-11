import SingularityLab.Geometry.SG37Spec

/-!
# SG-37 C1b (registered after the independent review, before its proof): a curvature-decisive control

Review finding M2 (`review/sg37/SEMANTIC_REVIEW.md`): in the C1 control `Spw` (`q ≡ 2`) the plane-wave
curvature enters the chord density (`−s²(1 − t/b)²`) but never decides the G26 outcome, because the
binding second-order coefficient sits at `t = b` (on the axis, where `H = 0`) and equals the flat one.

This file registers, **before any proof**, a control in which curvature does decide it: the actual
`C²` plane wave with `q ≡ −2` (defocusing; `Ric(γ′, γ′) = −2 < 0`, the null energy condition fails),
the **same** surface `sigPW`, the null normal `ellNeg(p,q) = (1, p² + q², −p, −q)` (null and normal
for `q ≡ −2`), the same null geodesic `γ(t) = (t,0,0,0)` and the **same coordinate chord** as in
`Spw`.  Its density is `s²(1/b² − 1/b + (1 − t/b)²)`: at `b = 2`, `t = 0` it is `(3/4)s² > 0`
(spacelike start), whereas in `Spw` it is `−(5/4)s² < 0`.  So the G26 second-order hypothesis fails
at `t = 0` because of the sign of the curvature, and the chord is not pointwise timelike.

Not claimed: anything about other curves from `σ` to `γ(2)` in the defocusing wave.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec
open Minkowski (E4 ev)

/-- (Input) the actual `C²` defocusing plane wave `q ≡ −2` (same atlas/metric family as `Spw`). -/
noncomputable def SpwNeg : LorentzSpacetimeC2 E4 E4 :=
  (PlaneWave.spacetime (fun _ => (-2 : ℝ)) contDiff_const).toC2

/-- (Input) the null normal field `ℓ(p,q) = (1, p² + q², −p, −q)` of `sigPW` in `SpwNeg`. -/
noncomputable def ellNeg (u : Fin 2 → ℝ) : E4 := ![1, u 0 ^ 2 + u 1 ^ 2, -u 0, -u 1]

/-- **Ctl-E (curvature-decisive control).**  In the defocusing wave: premises of the surface,
`γ(t) = (t,0,0,0)`, `Ric(γ′,γ′) = −2`; the chord read coincides with the `Spw` chord read at `b = 2`;
density `s²(1/4 − 1/2 + (1 − t/2)²)`; for `s ≠ 0` the slice is spacelike at `t = 0`, hence not
pointwise timelike; the G26 second-order coefficient at `t = 0` is positive. -/
def PWDefocusFlip : Prop :=
  IsNullNormalSurfaceAt SpwNeg sigPW ellNeg 0 ∧
  (∀ t : ℝ, normalGeo SpwNeg sigPW ellNeg 0 t = ![t, 0, 0, 0]) ∧
  (∀ t : ℝ, SpwNeg.ricA (normalGeo SpwNeg sigPW ellNeg 0) t = -2) ∧
  (∀ s t : ℝ, chordRead SpwNeg sigPW ellNeg 0 (uStd 0) 2 s t =
    chordRead SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t) ∧
  (∀ s t : ℝ, chordDensity SpwNeg sigPW ellNeg 0 (uStd 0) 2 s t =
    s ^ 2 * (1 / 2 ^ 2 - 1 / 2 + (1 - t / 2) ^ 2)) ∧
  (∀ s : ℝ, s ≠ 0 →
    0 < SpwNeg.gA (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) 2 s)
      (vel (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) 2 s))
      (vel (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) 2 s)) 0 ∧
    ¬ IsPointwiseTimelikeOn SpwNeg (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) 2 s) 0 2) ∧
  0 < deriv (deriv (fun s => chordDensity SpwNeg sigPW ellNeg 0 (uStd 0) 2 s 0)) 0

end SG37Spec

end SingularityLab.Geometry
