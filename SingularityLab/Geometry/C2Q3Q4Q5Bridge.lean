import SingularityLab.Geometry.C2Q4Q5Projection
import SingularityLab.Geometry.C2Q3Spec

/-!
# Q3 global-causality selection into the Q4-to-Q5 provider

`C2Q3GlobalCausality` supplies existence of a Cauchy surface, while the Q4-to-Q5
projection step still needs noncompactness and two distinct intersections of one
supplied congruence ray with that surface.  This module keeps exactly those latter
requirements in a separate provider and then selects the Q3 Cauchy surface.  No
double-meet or noncompactness witness is inferred from global hyperbolicity alone.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Q3-selected Cauchy projection data for a supplied trapped Q4 package.

The provider is quantified over every Cauchy surface, so the Q3-selected surface
can be consumed without identifying a preferred surface by hand.  Its fields are
the unresolved global inputs: noncompactness and two distinct plus-ray meetings.
-/
structure C2Q3CauchyMeetProvider (D : C2TrappedAllCausalData (S := S)) where
  meet : ∀ (Sigma : Set X), S.C2CauchySurface Sigma →
    (¬ IsCompact Sigma) ∧
      (∀ u ∈ D.trapped.carrier,
        ∃ a b : ℝ,
          a ∈ D.plus.dom u ∧ b ∈ D.plus.dom u ∧ a ≠ b ∧
            D.plus.ray u a ∈ Sigma ∧ D.plus.ray u b ∈ Sigma)

/-- Select the Cauchy surface exposed by the Q3 global-causality package. -/
noncomputable def C2Q3CauchyMeetProvider.toProjectionData
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3CauchyMeetProvider D)
    (hQ3 : S.C2Q3GlobalCausality) : C2Q4CauchyProjectionData D := by
  classical
  let Sigma : Set X := Classical.choose hQ3.2
  have hSigma : S.C2CauchySurface Sigma := Classical.choose_spec hQ3.2
  exact
    { cauchySet := Sigma
      cauchy := hSigma
      noncompact := (P.meet Sigma hSigma).1
      meet := (P.meet Sigma hSigma).2 }

/-- A Q3-selected provider reaches the existing Q5 contradiction consumer. -/
theorem c2_q3_cauchy_meet_provider_not_complete
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3CauchyMeetProvider D)
    (hQ3 : S.C2Q3GlobalCausality) :
    ¬ S.C2IsCausallyComplete := by
  let Q := P.toProjectionData D hQ3
  exact c2_q4_cauchy_projection_not_complete D Q

end LorentzSpacetimeC2

end SingularityLab.Geometry
