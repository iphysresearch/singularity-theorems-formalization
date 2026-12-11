import SingularityLab.Geometry.ClassicalHP

/-!
# SG-05 C: Hawking–Penrose under NCC and the timelike plateau-average condition

On the same smooth (`C^∞`) four-dimensional time-oriented Lorentzian space-time
(`LorentzSpacetime`, Hausdorff, second countable) as SG-04:

**Chronology + null convergence (pointwise, null vectors only) + timelike plateau-average
condition + causal genericity + `HPTrappingCondition` (the same SG-04 trapping predicate: closed
trapped surface ∨ point with reconverging past light cone ∨ compact spacelike hypersurface)
⟹ causal geodesic incompleteness** (`hawking_penrose_average`), with a finite maximal affine
endpoint witness (`hawking_penrose_average_witness`), separate branch theorems, and the time-dual
version.

* `NullRicciConvergence`: `Ric(v,v) ≥ 0` for non-zero future null `v` only.
* `TimelikePlateauAverage`: along every complete affinely parametrised future-timelike geodesic,
  `∀ t₀ ∀ ε > 0 ∃ R₀ ≥ 1 ∀ R ≥ R₀, ∫_{t₀−2R}^{t₀+2R} plateau((t−t₀)/R)² Ric(G',G') dt ≥ −ε`
  (no division by `R`; pointwise timelike Ricci may be negative).
* `CausalGeneric`, `IsChronological`, `HPTrappingCondition`: unchanged SG-04 predicates.

No full `RicciConvergence` (nor `TimelikeRicciConvergence`) enters these statements or their
proofs: the timelike branch of full-line focusing uses the averaged matrix theorem, the null
branch and all null exits (trapped surface, reconverging cone, both time orientations) use NCC
(`*_ncc` interfaces), and the compact-hypersurface branch uses only strong causality, which is
itself derived (SG-03 (2.10)) from chronology and the conjugate pairs.

Comparison: `RicciConvergence.null_and_average` shows the SG-04 curvature hypothesis implies the
new pair, so `hawking_penrose_classical_via_average` re-derives the SG-04 theorem from the new
one.  Strictness at the scalar/matrix level is `MatrixODE.scalar_strictness`,
`MatrixODE.matrix_strictness`; **strictness of the full space-time curvature package and of the
full singularity hypothesis package is not proved** (no space-time satisfying NCC, the averaged
condition and genericity but violating timelike convergence has been constructed here; the
averaged condition is vacuous on space-times without complete timelike geodesics and is not used
as such a witness).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-- Under the averaged hypotheses, completeness yields conjugate pairs and strong causality. -/
theorem average_core (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric) :
    S.AllCausalGeodesicsConjugate ∧ ∀ x, S.StronglyCausalAt x := by
  have hconj := allCausalGeodesicsConjugate_of_avg hcomp hncc havg hgen
  exact ⟨hconj, stronglyCausal_of_HP hchr hconj⟩

/-- **Branch (i): a closed trapped surface** (NCC + timelike plateau average). -/
theorem incomplete_of_trappedSurface_avg (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := average_core hchr hcomp hncc havg hgen
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_trappedSurface_ncc hcomp hncc hsc hSg))

/-- **Branch (ii): a point with reconverging past light cone** (NCC + timelike plateau
average). -/
theorem incomplete_of_pastReconvergingCone_avg (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hp : S.IsPastReconvergingCone p) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := average_core hchr hcomp hncc havg hgen
  exact hawking_penrose hchr hconj (Or.inr (isPastTrapped_point_ncc hchr hcomp hncc hsc hp))

/-- **Branch (iii): a compact spacelike hypersurface** (NCC + timelike plateau average). -/
theorem incomplete_of_compactHypersurface_avg (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsCompactSpacelikeHypersurface Sg) : ¬ S.IsCausallyComplete :=
  fun hcomp => by
  obtain ⟨hconj, hsc⟩ := average_core hchr hcomp hncc havg hgen
  exact hawking_penrose hchr hconj (Or.inl (isFutureTrapped_hypersurface hsc hSg))

/-- **Time-dual branch: a closed past trapped surface** (NCC + timelike plateau average). -/
theorem incomplete_of_pastTrappedSurface_avg (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg) : ¬ S.IsCausallyComplete :=
  fun hcomp => by
  obtain ⟨hconj, hsc⟩ := average_core hchr hcomp hncc havg hgen
  exact hawking_penrose hchr hconj
    (Or.inr (isPastTrapped_trappedSurface_ncc hcomp hncc hsc hSg))

/-- **Time-dual branch: a point with reconverging future light cone** (NCC + timelike plateau
average). -/
theorem incomplete_of_futureReconvergingCone_avg (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hp : S.IsFutureReconvergingCone p) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := average_core hchr hcomp hncc havg hgen
  exact hawking_penrose hchr hconj (Or.inl (isFutureTrapped_point_ncc hchr hcomp hncc hsc hp))

/-- **SG-05 main theorem (three-branch form)**: chronology, the null convergence condition, the
timelike plateau-average condition, causal genericity and the SG-04 trapping alternative
`HPTrappingCondition` imply causal geodesic incompleteness. -/
theorem hawking_penrose_average (hchr : S.IsChronological) (hncc : S.NullRicciConvergence)
    (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩ | ⟨Sg, hSg⟩
  · exact incomplete_of_trappedSurface_avg hchr hncc havg hgen hSg
  · exact incomplete_of_pastReconvergingCone_avg hchr hncc havg hgen hp
  · exact incomplete_of_compactHypersurface_avg hchr hncc havg hgen hSg

/-- The SG-05 theorem with the time-dual trapping data. -/
theorem hawking_penrose_average_dual (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩
  · exact incomplete_of_pastTrappedSurface_avg hchr hncc havg hgen hSg
  · exact incomplete_of_futureReconvergingCone_avg hchr hncc havg hgen hp

/-- **Finite maximal affine endpoint witness** for the SG-05 theorem: a maximal geodesic with
future causal velocity whose maximal domain `D` has a finite supremum (or infimum) `T`, not
attained. -/
theorem hawking_penrose_average_witness (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_average hchr hncc havg hgen htrap)

/-- **Comparison**: the SG-04 theorem `hawking_penrose_classical` (full Ricci convergence) is
re-derived from the SG-05 theorem through `RicciConvergence.null_and_average`. -/
theorem hawking_penrose_classical_via_average (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_average hchr hric.null_and_average.1 hric.null_and_average.2 hgen htrap

end LorentzSpacetime

end SingularityLab.Geometry
