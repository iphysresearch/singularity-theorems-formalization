import SingularityLab.Geometry.P07PlusGoalWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open P07PlusSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

example (h : P07PlusSameSpacetimePackage S) : P07PlusGoalPackage S :=
  p07Plus_strong_to_goal S h

example (h : P07PlusGoalPackage S) :
    ¬ S.IsCausallyComplete ∧ P07PlusNegativeRicciOnTestLine S :=
  ⟨p07Plus_goal_incomplete S h, p07Plus_goal_negative_testline S h⟩

example (hncc : S.NullRicciConvergence) (h : P07PlusGoalPackage S) :
    P07PlusTimelikeCompensation S := p07Plus_goal_timelike_of_ncc S hncc h

-- Four-dimensional existence binds a real space-time, without asserting that one exists.
#check P07PlusGoalWitness
#print P07PlusGoalWitness
#print axioms p07Plus_strong_to_goal
#print axioms p07Plus_goal_negative_testline
#print axioms p07Plus_goal_incomplete
#print axioms p07Plus_goal_timelike_of_ncc
#check p07Plus_goal_finite_endpoint
#print axioms p07Plus_goal_finite_endpoint
#check p07Plus_old_to_new
#print axioms p07Plus_old_to_new

-- Argument-type control only: a bare H/New/not-Old tuple is not a nonempty-test certificate.
example (_hbare : HFixed S ∧ NewFixed S ∧ ¬ OldFixed S) : True := by
  fail_if_success have _ : P07PlusGoalPackage S := _hbare
  trivial

end SingularityLab.Geometry
