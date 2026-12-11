import SingularityLab.Geometry.HalfLineHP
import SingularityLab.Geometry.AverageHPControls

/-!
# SG-06 D: space-time level checks for the half-line hypotheses (satisfiability only)

* `minkowski_nullHalfLinePlateauAverage`, `minkowski_nullPlateauAverage`: Minkowski space
  (curvature zero) satisfies the null half-line and null full-line conditions (via NCC), and
  `minkowski_halfline_curvature` records that it satisfies both SG-06 curvature conditions but is
  **not** causally generic.  Its chronology/trapping data are not formalised, and the existence of
  complete null geodesics of `minkowskiSpacetime` is not formalised here, so this is only a
  consistency check of the curvature conditions on an actual space-time — neither an instance of
  the full SG-06 hypothesis package nor a strictness witness.

**Not constructed (open, recorded in the review packet):** an actual Lorentzian space-time that
satisfies the timelike plateau average, the null half-line condition (with complete null
geodesics, so that it is not vacuous) and genericity but violates NCC somewhere (full space-time
curvature-package strictness), and one that in addition satisfies chronology and
`HPTrappingCondition` (full singularity hypothesis package).  The proved strictness controls are
scalar/matrix level: `MatrixODE.halfline_scalar_strictness`, `MatrixODE.halfline_matrix_strictness`
and the non-implication `MatrixODE.fullLine_not_forwardHalf`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

/-- Minkowski space satisfies the null half-line plateau-average condition. -/
theorem minkowski_nullHalfLinePlateauAverage :
    minkowskiSpacetime.NullHalfLinePlateauAverage :=
  minkowski_nullRicciConvergence.nullHalfLinePlateauAverage

/-- Minkowski space satisfies the null full-line plateau-average condition. -/
theorem minkowski_nullPlateauAverage : minkowskiSpacetime.NullPlateauAverage :=
  minkowski_nullHalfLinePlateauAverage.nullPlateauAverage

/-- Minkowski space satisfies both SG-06 curvature conditions and is not causally generic. -/
theorem minkowski_halfline_curvature :
    minkowskiSpacetime.TimelikePlateauAverage ∧ minkowskiSpacetime.NullHalfLinePlateauAverage ∧
      ¬ minkowskiSpacetime.CausalGeneric :=
  ⟨minkowski_timelikePlateauAverage, minkowski_nullHalfLinePlateauAverage,
    minkowski_not_causalGeneric⟩

end SingularityLab.Geometry
