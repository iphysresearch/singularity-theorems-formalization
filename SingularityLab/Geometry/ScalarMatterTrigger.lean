import SingularityLab.Geometry.ScalarHP
import SingularityLab.Geometry.MatterBudgetHP
import SingularityLab.Geometry.FiniteBudgetHP

/-!
# SG-11 R1: the original trapping trigger turns into the scalar matter trigger

The SG-11 minimal root consumed the original `HPTrappingCondition` directly, and the earlier
second route (`hawking_penrose_scalar_matter`) still required the matter-budget trigger as an
**input**.  This file closes that gap: from the full scalar Einstein equation and `κ > 0` the
original three-branch trigger *implies* the matter-budget trigger for the actual stress
`S.scalarStress φ U`, with no chronology, average, genericity or completeness hypothesis, because
the budget is supplied by the **proved** scalar null convergence condition pushed through the
existing half-line bridge and the existing budget equivalences.

Nothing new is assumed: `ScalarEinsteinEquation φ U κ Λ` is the SG-10 full Einstein equation for the
independently defined `S.scalarStress φ U`, and the four budget implications below already hold
under it.  `S.rev` shares metric, `T`, `κ` and `Λ` with `S`, so the past branches need no sign flip.

`hawking_penrose_scalar_via_matter` / `_dual` then carry the **original** trigger (not the matter
one) and really call SG-10's `hawking_penrose_matterBudget` / `_dual`, through this conversion.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)
variable {S}

/-- The scalar null convergence condition feeds the null half-line average condition; this is the
only null input used by the trigger conversions below, and it is a theorem, not a hypothesis. -/
theorem scalar_nullHalfLine {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) :
    S.NullHalfLinePlateauAverage :=
  (S.scalar_nullRicciConvergence hκ.le hefe).nullHalfLinePlateauAverage

/-- **R1 (main trigger)**: under the full scalar EFE and `κ > 0`, the original HP trapping
alternative implies the matter-budget alternative for the actual scalar stress.  No chronology,
average, genericity or completeness assumption enters. -/
theorem originalTrigger_implies_matterBudget {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (htrap : S.HPTrappingCondition) :
    S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ := by
  have hhalf : S.NullHalfLinePlateauAverage := S.scalar_nullHalfLine hκ hefe
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩ | ⟨Sg, hSg⟩
  · exact Or.inl ⟨Sg, hSg,
      (S.trappedSurfaceMatterBudget_iff hκ hefe Sg).2
        (trappedSurfaceFiniteBudget_of_halfavg hhalf Sg)⟩
  · exact Or.inr (Or.inl ⟨p, hp,
      (S.rev.reconvergingMatterBudget_iff hκ (T := S.scalarStress φ U) hefe p).2
        (nullHalfLinePlateauAverage.reconvergingFiniteBudget (S := S.rev) hhalf.rev p)⟩)
  · exact Or.inr (Or.inr ⟨Sg, hSg⟩)

/-- **R1 (time-dual trigger)**: the same conversion for the dual alternative. -/
theorem originalTriggerDual_implies_matterBudget {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (htrap : S.HPTrappingConditionDual) :
    S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ := by
  have hhalf : S.NullHalfLinePlateauAverage := S.scalar_nullHalfLine hκ hefe
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩
  · exact Or.inl ⟨Sg, hSg,
      (S.rev.trappedSurfaceMatterBudget_iff hκ (T := S.scalarStress φ U) hefe Sg).2
        (trappedSurfaceFiniteBudget_of_halfavg (S := S.rev) hhalf.rev Sg)⟩
  · exact Or.inr ⟨p, hp,
      (S.reconvergingMatterBudget_iff hκ hefe p).2
        (nullHalfLinePlateauAverage.reconvergingFiniteBudget hhalf p)⟩

/-- **R1 root**: the SG-11 minimal-root hypotheses with the **original** trigger, proved through
SG-10's matter root after the conversion above.  The type is the same as
`hawking_penrose_scalar_matter` except that it takes `HPTrappingCondition`, not the matter trigger. -/
theorem hawking_penrose_scalar_via_matter {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_matterBudget (T := S.scalarStress φ U) hκ hefe hchr
    (S.TimelikeMatterPlateauAverage_scalarStress hefe havg)
    (S.nullMatterPlateauAverage_scalarStress φ U) hgen
    (S.originalTrigger_implies_matterBudget hκ hefe htrap)

/-- **R1 dual root**. -/
theorem hawking_penrose_scalar_via_matter_dual {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  hawking_penrose_matterBudget_dual (T := S.scalarStress φ U) hκ hefe hchr
    (S.TimelikeMatterPlateauAverage_scalarStress hefe havg)
    (S.nullMatterPlateauAverage_scalarStress φ U) hgen
    (S.originalTriggerDual_implies_matterBudget hκ hefe htrap)

/-- **R1 finite maximal affine endpoint witness** for the original-trigger matter route. -/
theorem hawking_penrose_scalar_via_matter_witness {φ : ScalarField (E := E) (X := X)}
    {U : ℝ → ℝ} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar_via_matter hκ hefe hchr havg hgen htrap)

/-- **R1 dual witness**. -/
theorem hawking_penrose_scalar_via_matter_dual_witness {φ : ScalarField (E := E) (X := X)}
    {U : ℝ → ℝ} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar_via_matter_dual hκ hefe hchr havg hgen htrap)

end LorentzSpacetime

end SingularityLab.Geometry
