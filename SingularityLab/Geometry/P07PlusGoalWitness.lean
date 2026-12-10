import SingularityLab.Geometry.P07PlusNCCElimination

/-!
# A nonvacuous witness certificate matching the general research goal

The general goal needs both complete test families nonempty, with negative Ricci compensated
on the same timelike or null line. The unchanged legacy package additionally asks for negative
compensation on both types of line. Keep those stronger fields intact and record the general
goal separately. Neither existence proposition is asserted here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
namespace P07PlusSpec
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- Both complete test families exist; one type has actual negative Ricci and same-line
compensation. H, Old and New are the unchanged frozen conditions on this same space-time. -/
def P07PlusGoalPackage (S : LorentzSpacetime E X) : Prop :=
  HFixed S ∧ NewFixed S ∧ ¬ OldFixed S ∧
    P07PlusNonemptyTimelike S ∧ P07PlusNonemptyNull S ∧
    (P07PlusTimelikeCompensation S ∨ P07PlusNullHalfLineCompensation S)

/-- Actual smooth four-dimensional witness existence, registered as a proposition only. -/
def P07PlusGoalWitness : Prop :=
  ∃ (X : Type) (iT : TopologicalSpace X), letI := iT; ∃ (iH : T2Space X), letI := iH;
    ∃ (iS : SecondCountableTopology X), letI := iS; ∃ (iC : ChartedSpace Minkowski.E4 X), letI := iC;
    ∃ (iG : HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ Minkowski.E4))),
      letI := iG; ∃ S : LorentzSpacetime Minkowski.E4 X, P07PlusGoalPackage S

/-- The frozen Old condition implies the frozen New condition on every applicable smooth
space-time.  This implication alone does not assert full-H strictness or witness existence. -/
theorem p07Plus_old_to_new (S : LorentzSpacetime E X) (h : OldFixed S) : NewFixed S :=
  ⟨h.timelikePlateauAverage, h.nullRicciConvergence.nullHalfLinePlateauAverage⟩

/-- The unchanged stronger certificate supplies the general goal certificate. -/
theorem p07Plus_strong_to_goal (S : LorentzSpacetime E X)
    (h : P07PlusSameSpacetimePackage S) : P07PlusGoalPackage S := by
  obtain ⟨hH, hN, hOld, hT, hNull, -, hTC, -⟩ := h
  exact ⟨hH, hN, hOld, hT, hNull, Or.inl hTC⟩

/-- Compensation in either branch includes a negative Ricci value on that same complete line. -/
theorem p07Plus_goal_negative_testline (S : LorentzSpacetime E X)
    (h : P07PlusGoalPackage S) : P07PlusNegativeRicciOnTestLine S := by
  obtain ⟨-, -, -, -, -, hComp⟩ := h
  rcases hComp with ⟨G, hG, hneg, -⟩ | ⟨G, hG, hneg, -⟩
  · exact ⟨G, Or.inl hG, hneg⟩
  · exact ⟨G, Or.inr hG, hneg⟩

/-- The existing generalized HP theorem applies to every general goal certificate. -/
theorem p07Plus_goal_incomplete (S : LorentzSpacetime E X)
    (h : P07PlusGoalPackage S) : ¬ S.IsCausallyComplete := by
  obtain ⟨hH, hN, -, -, -, -⟩ := h
  exact LorentzSpacetime.hawking_penrose_halfline hH.1 hN.1 hN.2 hH.2.1 hH.2.2

/-- Conditional endpoint consequence of the general certificate; this is not a positive
existence proof of `P07PlusGoalWitness`.  The geodesic has its actual maximal affine domain. -/
theorem p07Plus_goal_finite_endpoint (S : LorentzSpacetime E X)
    (h : P07PlusGoalPackage S) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  LorentzSpacetime.exists_incomplete_end (p07Plus_goal_incomplete S h)

/-- For an NCC candidate the general goal's compensation must occur on a timelike line. -/
theorem p07Plus_goal_timelike_of_ncc (S : LorentzSpacetime E X)
    (hncc : S.NullRicciConvergence) (h : P07PlusGoalPackage S) :
    P07PlusTimelikeCompensation S := by
  obtain ⟨-, -, -, -, -, hComp⟩ := h
  rcases hComp with hT | hNull
  · exact hT
  · exact (p07Plus_no_null_compensation_of_ncc S hncc hNull).elim

end P07PlusSpec
end SingularityLab.Geometry
