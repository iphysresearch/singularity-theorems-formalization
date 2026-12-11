import SingularityLab.Geometry.HalfLineHP
import SingularityLab.Geometry.CosmicFlrwMetric
import SingularityLab.Geometry.PlaneWaveMetric

/-!
# P-07+ C1: transparent targets of the independent non-empty-witness track

Written and type-checked **before** any P-07+ proof.  The three fixed packages are the frozen
smooth-layer notions, unchanged since SG-13:

* `HFixed S = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`,
* `OldFixed S = RicciConvergence`,
* `NewFixed S = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`.

A **P-07+ witness** is one actual space-time `S` with `HFixed S ∧ NewFixed S ∧ ¬ OldFixed S` whose
test families are non-empty: at least one complete (`I = ℝ`, affinely parametrised) future timelike
geodesic and one complete non-zero future null geodesic, with `Ric(G',G')` actually negative at some
parameter of such a test line and compensated **on the same line** by the plateau / two-sided
half-line averages.  Nothing is spliced between different models, metrics or test lines, and no
vacuous universal statement counts.

Targets (transparent `Prop`s):

* `P07PlusNonemptyTimelike`, `P07PlusNonemptyNull`: the test families of `S` are non-empty.
* `P07PlusNegativeRicciOnTestLine`: `Ric(G',G') < 0` at some parameter of a complete test line.
* `P07PlusTimelikeCompensation` / `P07PlusNullHalfLineCompensation`: one complete timelike / null
  test line with an actual negative value and the frozen averaged condition along that same line.
* `P07PlusSameSpacetimePackage S`: the whole package on one `S`.
* `P07PlusWitness`: some actual `S` on a 4-dimensional model (`Minkowski.E4`) carries the package.
* `P07PlusWitnessIncomplete E X`: every package carrier is causally incomplete (consequence of the
  frozen SG-06 theorem `hawking_penrose_halfline`; a structural constraint, not a witness).
* `P07PlusCandidateElimination E X`: the eliminations proved this round — every causally complete
  `S` fails `HFixed ∧ NewFixed`; every actual plane wave `PlaneWave.spacetime q` (any smooth
  profile) fails `CausalGeneric`; every full-cosmic-time flat FLRW `CosmicFlrw.spacetime a` fails
  `TimelikePlateauAverage ∧ CausalGeneric`.

No target asserts that a witness exists; the registration of `P07PlusWitness` fixes its type only.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace P07PlusSpec

open Set Filter Topology MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- The fixed hypothesis package `H`. -/
def HFixed (S : LorentzSpacetime E X) : Prop :=
  S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition

/-- The fixed `Old` (pointwise Ricci convergence). -/
def OldFixed (S : LorentzSpacetime E X) : Prop := S.RicciConvergence

/-- The fixed `New` (timelike plateau average and null two-sided half-line plateau average). -/
def NewFixed (S : LorentzSpacetime E X) : Prop :=
  S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage

/-- A complete future timelike test line. -/
def IsCompleteTimelikeLine (S : LorentzSpacetime E X) (G : ℝ → X) : Prop :=
  S.IsSpacetimeGeodesic G univ ∧ ∀ t, S.TCone (G t) (vel G t)

/-- A complete non-zero future null test line. -/
def IsCompleteNullLine (S : LorentzSpacetime E X) (G : ℝ → X) : Prop :=
  S.IsSpacetimeGeodesic G univ ∧ (∀ t, S.CCone (G t) (vel G t)) ∧
    ∀ t, S.gA G (vel G) (vel G) t = 0

/-- **Non-empty timelike test family.** -/
def P07PlusNonemptyTimelike (S : LorentzSpacetime E X) : Prop :=
  ∃ G : ℝ → X, IsCompleteTimelikeLine S G

/-- **Non-empty null test family.** -/
def P07PlusNonemptyNull (S : LorentzSpacetime E X) : Prop :=
  ∃ G : ℝ → X, IsCompleteNullLine S G

/-- **Actual negative Ricci contraction on a complete test line.** -/
def P07PlusNegativeRicciOnTestLine (S : LorentzSpacetime E X) : Prop :=
  ∃ G : ℝ → X, (IsCompleteTimelikeLine S G ∨ IsCompleteNullLine S G) ∧ ∃ t, S.ricA G t < 0

/-- **Timelike compensation on one line**: a complete timelike test line with an actual negative
value and the frozen plateau-average condition along it. -/
def P07PlusTimelikeCompensation (S : LorentzSpacetime E X) : Prop :=
  ∃ G : ℝ → X, IsCompleteTimelikeLine S G ∧ (∃ t, S.ricA G t < 0) ∧
    PlateauAverageNonneg (S.ricA G)

/-- **Null half-line compensation on one line**: a complete null test line with an actual negative
value and the frozen two-sided half-line condition (every start, both directions) along it. -/
def P07PlusNullHalfLineCompensation (S : LorentzSpacetime E X) : Prop :=
  ∃ G : ℝ → X, IsCompleteNullLine S G ∧ (∃ t, S.ricA G t < 0) ∧
    TwoSidedHalfPlateauAverage (S.ricA G)

/-- **The whole package on one actual space-time.** -/
def P07PlusSameSpacetimePackage (S : LorentzSpacetime E X) : Prop :=
  HFixed S ∧ NewFixed S ∧ ¬ OldFixed S ∧ P07PlusNonemptyTimelike S ∧ P07PlusNonemptyNull S ∧
    P07PlusNegativeRicciOnTestLine S ∧ P07PlusTimelikeCompensation S ∧
    P07PlusNullHalfLineCompensation S

/-- **P-07+ witness** (type only): some actual space-time modelled on `Minkowski.E4` carries the
package. -/
def P07PlusWitness : Prop :=
  ∃ (X : Type) (iT : TopologicalSpace X), letI := iT; ∃ (iH : T2Space X), letI := iH;
    ∃ (iS : SecondCountableTopology X), letI := iS; ∃ (iC : ChartedSpace Minkowski.E4 X), letI := iC;
    ∃ (iG : HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ Minkowski.E4))),
      letI := iG; ∃ S : LorentzSpacetime Minkowski.E4 X, P07PlusSameSpacetimePackage S

variable (E X) in
/-- **Every package carrier is causally incomplete.** -/
def P07PlusWitnessIncomplete : Prop :=
  ∀ S : LorentzSpacetime E X, P07PlusSameSpacetimePackage S → ¬ S.IsCausallyComplete

variable (E X) in
/-- **Candidate eliminations** proved this round (no witness asserted). -/
def P07PlusCandidateElimination : Prop :=
  (∀ S : LorentzSpacetime E X, S.IsCausallyComplete → ¬ (HFixed S ∧ NewFixed S)) ∧
  (∀ (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q), ¬ (PlaneWave.spacetime q hq).CausalGeneric) ∧
  (∀ (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t),
    ¬ ((CosmicFlrw.spacetime a ha hpos).TimelikePlateauAverage ∧
      (CosmicFlrw.spacetime a ha hpos).CausalGeneric))

end P07PlusSpec

end SingularityLab.Geometry
