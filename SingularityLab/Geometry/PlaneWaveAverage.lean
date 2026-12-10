import SingularityLab.Geometry.PlaneWaveGeodesic
import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.MatrixODE.HalfLineControls

/-!
# SG-07 C: the two averaged curvature conditions on the actual plane wave

For a smooth profile `q` satisfying the scalar two-sided half-line condition, **every** complete
affinely parametrised geodesic `G` of the actual space-time `S_q` (no restriction to chosen curves
or to a parameter family) has `S_q.ricA G = fun s => c² q(c s + b)` (`ricA_affine`), and

* `c ≠ 0`: the SG-06 affine bridge `twoSidedHalfPlateauAverage_comp_affine_iff` transports the
  condition from `q`;
* `c = 0` (e.g. the parallel null lines `u = const`): the actual integrand vanishes identically and
  the pointwise-non-negative case applies;

so `ricA G` satisfies `TwoSidedHalfPlateauAverage` (`twoSidedHalf_ricA`), hence also the SG-05
full-line `PlateauAverageNonneg` (continuity + SG-06 two-sided ⇒ full-line bridge).  This gives the
library predicates `S_q.TimelikePlateauAverage` and `S_q.NullHalfLinePlateauAverage` in their
original types; the causal-cone hypotheses of those predicates are not even needed.

For `q = MatrixODE.controlP = 1 − 2·plateau` (SG-06, smooth, `controlP 0 = −1`):
`controlP_timelikePlateauAverage`, `controlP_nullHalfLinePlateauAverage`.

No pointwise convergence condition is used: the concrete space-time violates them
(`PlaneWaveControls`).
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace PlaneWave

open Set MatrixODE
open Minkowski (E4)

variable {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)

/-- **Every complete geodesic** of `S_q` has the two-sided half-line condition, if `q` has it. -/
theorem twoSidedHalf_ricA (hP : TwoSidedHalfPlateauAverage q) {G : ℝ → E4}
    (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    TwoSidedHalfPlateauAverage ((spacetime q hq).ricA G) := by
  obtain ⟨c, b, -, -, hr⟩ := ricA_affine hq hG
  rw [hr]
  by_cases hc : c = 0
  · subst hc
    exact twoSidedHalfPlateauAverage_of_nonneg fun s => by simp
  · exact (twoSidedHalfPlateauAverage_comp_affine_iff q hc b).2 hP

theorem continuous_ricA {G : ℝ → E4} (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    Continuous ((spacetime q hq).ricA G) := by
  obtain ⟨c, b, -, -, hr⟩ := ricA_affine hq hG
  rw [hr]
  exact continuous_const.mul (hq.continuous.comp ((continuous_const.mul continuous_id).add
    continuous_const))

/-- **Every complete geodesic** of `S_q` has the SG-05 full-line condition, if `q` has the
two-sided half-line condition. -/
theorem plateauAverage_ricA (hP : TwoSidedHalfPlateauAverage q) {G : ℝ → E4}
    (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    PlateauAverageNonneg ((spacetime q hq).ricA G) :=
  (twoSidedHalf_ricA hq hP hG).plateauAverageNonneg_of_continuous (continuous_ricA hq hG)

theorem timelikePlateauAverage (hP : TwoSidedHalfPlateauAverage q) :
    (spacetime q hq).TimelikePlateauAverage := fun _ hG _ => plateauAverage_ricA hq hP hG

theorem nullHalfLinePlateauAverage (hP : TwoSidedHalfPlateauAverage q) :
    (spacetime q hq).NullHalfLinePlateauAverage := fun _ hG _ _ => twoSidedHalf_ricA hq hP hG

/-- **Timelike plateau-average condition on the actual `controlP` plane wave.** -/
theorem controlP_timelikePlateauAverage :
    (spacetime controlP contDiff_controlP).TimelikePlateauAverage :=
  timelikePlateauAverage contDiff_controlP twoSidedHalf_controlP

/-- **Null two-sided half-line condition on the actual `controlP` plane wave.** -/
theorem controlP_nullHalfLinePlateauAverage :
    (spacetime controlP contDiff_controlP).NullHalfLinePlateauAverage :=
  nullHalfLinePlateauAverage contDiff_controlP twoSidedHalf_controlP

end PlaneWave

end SingularityLab.Geometry
