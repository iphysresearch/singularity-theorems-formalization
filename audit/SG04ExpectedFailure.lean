import SingularityLab

/-!
# SG-04 expected failure (must NOT compile)

Minkowski space satisfies Ricci convergence (`minkowski_ricciConvergence`) but is not causally
generic (`minkowski_not_causalGeneric`).  Instantiating the classical theorem for it must
therefore get stuck exactly at the genericity hypothesis: the only error expected is the
unprovable goal `minkowskiSpacetime.CausalGeneric`.  `scripts/sg04_verify.sh` requires exit
status 1, exactly one error, and that error to name this goal.
-/

open SingularityLab.Geometry LorentzSpacetime

example (hchr : minkowskiSpacetime.IsChronological)
    (htrap : minkowskiSpacetime.HPTrappingCondition) : ¬ minkowskiSpacetime.IsCausallyComplete :=
  hawking_penrose_classical hchr minkowski_ricciConvergence (by assumption) htrap
