import SingularityLab.Geometry.PointPlateauBudget
import SingularityLab.Geometry.SurfaceBudgetHP
import SingularityLab.Geometry.CompactHypersurface

/-!
# SG-09 C: the unified finite-budget trapping alternative and its main root

`HPFiniteBudgetTrappingCondition` is an explicit **three-way** alternative:

1. a closed trapped surface carrying the finite normal budget of SG-08;
2. a point whose past light cone reconverges and whose **time-reversed** point-source budget holds;
3. a compact spacelike hypersurface (no budget is attached — that branch only needs the null
   full-line condition).

The main root combines chronology, the timelike plateau average, the null **full-line** plateau
average, causal genericity and this alternative to give causal geodesic incompleteness.  It is a
**joint geometric-and-curvature-budget** hypothesis: it is *not* literally the old
`HPTrappingCondition`, and it is not obtained from it by merely deleting a null half-line
condition.  The old condition still implies it (the comparisons below supply the budgets from the
SG-06 half-line condition), so the SG-06 roots are re-derived here under new names while their own
proof bodies stay frozen.

The time-dual alternative `HPFiniteBudgetTrappingConditionDual` keeps the original two-branch
structure (closed past trapped surface with the past budget, or a future reconverging cone with the
present point-source budget).  Both roots carry the exact `exists_incomplete_end` witness: a
maximal causal geodesic whose maximal affine domain has a finite, non-attained supremum **or**
infimum — which end is finite is not asserted.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **The finite-budget trapping alternative** (SG-09 contract §3): closed trapped surface with its
finite normal budget, or past reconverging cone with the time-reversed point-source budget, or a
compact spacelike hypersurface. -/
def HPFiniteBudgetTrappingCondition : Prop :=
  (∃ Sg : Set X, S.IsClosedTrappedSurface Sg ∧ S.TrappedSurfaceFiniteBudget Sg) ∨
    (∃ p : X, S.IsPastReconvergingCone p ∧ S.rev.ReconvergingFiniteBudget p) ∨
      ∃ Sg : Set X, S.IsCompactSpacelikeHypersurface Sg

/-- **The time-dual finite-budget alternative**: closed past trapped surface with the past budget,
or a future reconverging cone with the present point-source budget. -/
def HPFiniteBudgetTrappingConditionDual : Prop :=
  (∃ Sg : Set X, S.IsClosedPastTrappedSurface Sg ∧ S.rev.TrappedSurfaceFiniteBudget Sg) ∨
    ∃ p : X, S.IsFutureReconvergingCone p ∧ S.ReconvergingFiniteBudget p

variable {S}

/-! ### The main root -/

/-- **SG-09 C main root**: chronology, the timelike plateau average, the null full-line plateau
average, causal genericity and the finite-budget trapping alternative imply causal geodesic
incompleteness.  No null half-line condition, NCC, TCC, strong causality, conjugate/focal point or
exit hypothesis is assumed. -/
theorem hawking_penrose_finiteBudget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPFiniteBudgetTrappingCondition) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg, hbud⟩ | ⟨p, hp, hbud⟩ | ⟨Sg, hSg⟩
  · exact incomplete_of_trappedSurface_budget hchr havg hnull hgen hSg hbud
  · exact incomplete_of_pastReconvergingCone_budget hchr havg hnull hgen hp hbud
  · exact incomplete_of_compactHypersurface_fullavg hchr havg hnull hgen hSg

/-- **SG-09 C dual root**: the same with the time-dual trapping data. -/
theorem hawking_penrose_finiteBudget_dual (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPFiniteBudgetTrappingConditionDual) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg, hbud⟩ | ⟨p, hp, hbud⟩
  · exact incomplete_of_pastTrappedSurface_budget hchr havg hnull hgen hSg hbud
  · exact incomplete_of_futureReconvergingCone_budget hchr havg hnull hgen hp hbud

/-- **Finite maximal affine endpoint witness** for the main root: an actual maximal causal
geodesic whose maximal domain has a finite supremum (not attained) **or** infimum (not attained).
Which end is finite is not determined, and no local window bound is presented as a global endpoint
bound. -/
theorem hawking_penrose_finiteBudget_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPFiniteBudgetTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_finiteBudget hchr havg hnull hgen htrap)

/-- Finite maximal affine endpoint witness for the dual root. -/
theorem hawking_penrose_finiteBudget_dual_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPFiniteBudgetTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_finiteBudget_dual hchr havg hnull hgen htrap)

/-! ### Comparison with the SG-06 half-line condition -/

/-- **Comparison**: under the null half-line condition the old `HPTrappingCondition` implies the
finite-budget alternative — trapped surfaces get their budget from the half-line condition, past
reconverging cones get the time-reversed point-source budget from the same condition on `S.rev`,
and the compact hypersurface branch is unchanged.  The new trigger adds no contraction condition
beyond what the old theory already had. -/
theorem hpTrappingCondition_of_halfavg (hhalf : S.NullHalfLinePlateauAverage)
    (htrap : S.HPTrappingCondition) : S.HPFiniteBudgetTrappingCondition := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩ | ⟨Sg, hSg⟩
  · exact Or.inl ⟨Sg, hSg, trappedSurfaceFiniteBudget_of_halfavg hhalf Sg⟩
  · exact Or.inr (Or.inl ⟨p, hp,
      nullHalfLinePlateauAverage.reconvergingFiniteBudget (S := S.rev) hhalf.rev p⟩)
  · exact Or.inr (Or.inr ⟨Sg, hSg⟩)

/-- **Comparison** for the time-dual alternative. -/
theorem hpTrappingConditionDual_of_halfavg (hhalf : S.NullHalfLinePlateauAverage)
    (htrap : S.HPTrappingConditionDual) : S.HPFiniteBudgetTrappingConditionDual := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩
  · exact Or.inl ⟨Sg, hSg, trappedSurfaceFiniteBudget_of_halfavg (S := S.rev) hhalf.rev Sg⟩
  · exact Or.inr ⟨p, hp, nullHalfLinePlateauAverage.reconvergingFiniteBudget hhalf p⟩

/-- **Comparison**: the SG-06 three-branch root is re-derived from the new main root through
`hpTrappingCondition_of_halfavg`.  The SG-06 proof body of `hawking_penrose_halfline` is frozen and
unchanged; this is a second route with a new name. -/
theorem hawking_penrose_halfline_via_finiteBudget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_finiteBudget hchr havg hhalf.nullPlateauAverage hgen
    (hpTrappingCondition_of_halfavg hhalf htrap)

/-- **Comparison**: the SG-06 dual root is re-derived from the new dual root. -/
theorem hawking_penrose_halfline_dual_via_finiteBudget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  hawking_penrose_finiteBudget_dual hchr havg hhalf.nullPlateauAverage hgen
    (hpTrappingConditionDual_of_halfavg hhalf htrap)

end LorentzSpacetime

end SingularityLab.Geometry
