import SingularityLab.Geometry.BounceWindowTrappedTrace
import SingularityLab.Geometry.BounceWindowTimelikeAverage
import SingularityLab.Geometry.BounceWindowChronology
import SingularityLab.Geometry.BounceWindowGenericity
import SingularityLab.Geometry.P07PlusGoalWitness

/-!
# A full same-spacetime witness for the unchanged general P-07+ goal

The original smooth closed trapped-surface predicate is proved from the actual metric.
Chronology, all-maximal-causal-domain genericity, the frozen New condition and failure of Old,
both nonempty complete test families, and actual same-line negative Ricci compensation all
belong to this one actual smooth window spacetime. The final consequence retains the actual
maximal affine domain of an incomplete causal geodesic.
-/

set_option autoImplicit false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4)
open P07PlusSpec

theorem spacetime_hFixed : HFixed spacetime :=
  ⟨spacetime_isChronological, spacetime_causalGeneric, spacetime_hpTrappingCondition⟩

theorem spacetime_goalPackage : P07PlusGoalPackage spacetime :=
  ⟨spacetime_hFixed, spacetime_newFixed, spacetime_not_ricciConvergence,
    completeTimelikeFamily_nonempty, completeNullFamily_nonempty,
    Or.inl completeTimelikeCircle_compensation⟩

theorem actual_goalWitness : P07PlusGoalWitness := by
  refine ⟨Window, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, spacetime, spacetime_goalPackage⟩

theorem spacetime_not_causallyComplete : ¬ spacetime.IsCausallyComplete :=
  p07Plus_goal_incomplete spacetime spacetime_goalPackage

theorem spacetime_incomplete_endpoint :
    ∃ (G : ℝ → Window) (D : Set ℝ), spacetime.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, spacetime.CCone (G t) (vel (E := E4) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  p07Plus_goal_finite_endpoint spacetime spacetime_goalPackage

end SingularityLab.Geometry.BounceWindow
