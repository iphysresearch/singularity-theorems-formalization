import SingularityLab.MatrixODE.HalfLineAverage

/-!
# SG-16 A (scalar layer): the real-line integral objects of the plateau conditions

The common domain of SG-16 is `r : ℝ → ℝ` with `Continuous r` and `Integrable r volume`.
On that domain we compare the original quantifier conditions `PlateauAverageNonneg`,
`ForwardHalfPlateauAverage`, `TwoSidedHalfPlateauAverage` (SG-05/SG-06, unchanged in this file)
with the honest Lebesgue integrals

* `total r = ∫ t, r t` over `Set.univ`,
* `pastPart r a = ∫ t in Set.Iic a, r t`,
* `futurePart r a = ∫ t in Set.Ioi a, r t`.

These are transparent definitions: nothing here inputs a limit, an integral inequality, or an
average conclusion.  The split is at `Iic`/`Ioi`; the equivalence of reflected `Iio`/`Ici` forms is
proved later from the singleton having measure zero, never by a formal variable swap.

The integrability hypotheses are **not** part of the original conditions: every theorem that uses
`total`/`prefix`/`tail` for a mathematical judgement must carry the corresponding `Integrable`
assumption explicitly in its own statement (Bochner's default value `0` on non-integrable
functions is never used as evidence).
-/

namespace SingularityLab.MatrixODE

open MeasureTheory

/-- `total r = ∫_ℝ r(t) dt`: the unweighted full-line integral. -/
noncomputable def total (r : ℝ → ℝ) : ℝ := ∫ t, r t

/-- `pastPart r a = ∫_{(-∞,a]} r(t) dt`: the unweighted past half-line integral. -/
noncomputable def pastPart (r : ℝ → ℝ) (a : ℝ) : ℝ := ∫ t in Set.Iic a, r t

/-- `futurePart r a = ∫_{(a,∞)} r(t) dt`: the unweighted future half-line integral. -/
noncomputable def futurePart (r : ℝ → ℝ) (a : ℝ) : ℝ := ∫ t in Set.Ioi a, r t

/-- The common domain of SG-16 for a scalar integrand. -/
def IsL1 (r : ℝ → ℝ) : Prop := Continuous r ∧ Integrable r volume

end SingularityLab.MatrixODE
