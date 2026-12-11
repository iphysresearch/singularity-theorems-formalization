import SingularityLab.Geometry.AverageHP
import SingularityLab.Geometry.ClassicalHPControls

/-!
# SG-05 D: space-time level checks for the averaged hypotheses (satisfiability only)

* `minkowski_nullRicciConvergence`, `minkowski_timelikePlateauAverage`: Minkowski space (curvature
  zero) satisfies both new curvature conditions (via `RicciConvergence.null_and_average`), so they
  are not contradictory on an actual space-time.  Minkowski is **not** causally generic
  (`minkowski_not_causalGeneric`), and its chronology/trapping data are not formalised, so this is
  neither an instance of the full SG-05 hypothesis package nor a strictness witness.

**Not constructed (open, recorded in the review packet):** an actual Lorentzian space-time that
satisfies NCC, the timelike plateau-average condition (with at least one complete timelike
geodesic, so that the condition is not vacuous) and the declared genericity, but violates the
timelike convergence condition somewhere (full space-time curvature-package strictness); and one
that in addition satisfies chronology and `HPTrappingCondition` (strictness of the full
singularity hypothesis package).  The scalar/matrix strictness controls are
`MatrixODE.scalar_strictness` and `MatrixODE.matrix_strictness`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

/-- Minkowski space satisfies the null convergence condition. -/
theorem minkowski_nullRicciConvergence : minkowskiSpacetime.NullRicciConvergence :=
  minkowski_ricciConvergence.null_and_average.1

/-- Minkowski space satisfies the timelike plateau-average condition. -/
theorem minkowski_timelikePlateauAverage : minkowskiSpacetime.TimelikePlateauAverage :=
  minkowski_ricciConvergence.null_and_average.2

end SingularityLab.Geometry
