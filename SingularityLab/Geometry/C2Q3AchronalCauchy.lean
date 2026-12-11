import SingularityLab.Geometry.C2FocalCauchyObstruction
import SingularityLab.Geometry.C2Q3Spec
import SingularityLab.Geometry.C2Q3Q4Q5Bridge

/-!
# Q3 global-causality selection of an achronal Cauchy surface

The registered Q3 package supplies a Cauchy surface, while achronality is a separate global
causal obligation in this development.  This module keeps that obligation explicit and selects
the resulting same-spacetime surface for the focal endpoint obstruction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec SG35Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Explicit achronality provider for the Cauchy surfaces exposed by Q3 global causality. -/
structure C2Q3AchronalCauchyProvider where
  achronal_of_cauchy : ∀ {A : Set X}, S.C2CauchySurface A → S.C2IsAchronal A

/-- A same-surface Q3→Q4→Q5 provider.  The noncompactness, achronality, and two-meet fields are
quantified over the very same Cauchy surface, so they cannot silently come from different global
choices. -/
structure C2Q3AchronalMeetProvider (D : C2TrappedAllCausalData (S := S)) where
  meet : ∀ {A : Set X}, S.C2CauchySurface A →
    S.C2IsAchronal A ∧ ¬ IsCompact A ∧
      (∀ u ∈ D.trapped.carrier,
        ∃ a b : ℝ,
          a ∈ D.plus.dom u ∧ b ∈ D.plus.dom u ∧ a ≠ b ∧
            D.plus.ray u a ∈ A ∧ D.plus.ray u b ∈ A)

/-- Minimal selected-surface version of the Q3-to-Q5 witness.  Unlike
`C2Q3AchronalMeetProvider`, this record quantifies over one explicitly selected Cauchy set; it
does not require the same noncompact/two-meet fields for every Cauchy surface. -/
structure C2Q3SelectedAchronalMeetProvider (D : C2TrappedAllCausalData (S := S)) where
  cauchySet : Set X
  cauchy : S.C2CauchySurface cauchySet
  achronal : S.C2IsAchronal cauchySet
  noncompact : ¬ IsCompact cauchySet
  meet : ∀ u ∈ D.trapped.carrier,
    ∃ a b : ℝ,
      a ∈ D.plus.dom u ∧ b ∈ D.plus.dom u ∧ a ≠ b ∧
        D.plus.ray u a ∈ cauchySet ∧ D.plus.ray u b ∈ cauchySet

/-- Compose the independent achronality and projection providers on the same Cauchy surface.
`C2Q3CauchyMeetProvider` supplies noncompactness and the two-meet condition, while
`C2Q3AchronalCauchyProvider` supplies achronality.  No field is inferred from trappedness or
from global causality by this definition. -/
theorem C2Q3CauchyMeetProvider.toAchronalMeet
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3CauchyMeetProvider (S := S) D)
    (A : C2Q3AchronalCauchyProvider (S := S)) :
    C2Q3AchronalMeetProvider D :=
  { meet := fun hC =>
      ⟨A.achronal_of_cauchy hC, P.meet _ hC⟩ }

/-- Forget the noncompact/two-meet fields of a same-surface provider and expose its achronality
as the standalone Q3 Cauchy provider used by focal endpoint consumers. -/
theorem C2Q3AchronalMeetProvider.toAchronalCauchyProvider
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3AchronalMeetProvider (S := S) D) :
    C2Q3AchronalCauchyProvider (S := S) :=
  { achronal_of_cauchy := fun hC => (P.meet hC).1 }

def C2Q3SelectedAchronalMeetProvider.toProjectionData
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3SelectedAchronalMeetProvider D) : C2Q4CauchyProjectionData D :=
  { cauchySet := P.cauchySet
    cauchy := P.cauchy
    noncompact := P.noncompact
    meet := P.meet }

def C2Q3SelectedAchronalMeetProvider.toQ5Data
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3SelectedAchronalMeetProvider D) : C2Q5Data (S := S) :=
  (P.toProjectionData D).toQ5Data D

theorem c2_q3_selected_achronal_meet_provider_not_complete
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3SelectedAchronalMeetProvider D) :
    ¬ S.C2IsCausallyComplete :=
  C2Q5Data.not_complete (S := S) (P.toQ5Data D)

theorem c2_q3_selected_achronal_meet_provider_focal_not_cauchy_pair
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q3SelectedAchronalMeetProvider D)
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (C : C2FocalSG40Provider F)
    (hR : C2FocalTimelikeResult (S := S) F C) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈ P.cauchySet ∧
        normalGeo S σ ℓ u₀ C.b ∈ P.cauchySet) := by
  exact C2FocalTimelikeResult.not_achronal_pair F C hR P.achronal

variable (D : C2TrappedAllCausalData (S := S))

noncomputable def C2Q3AchronalMeetProvider.toSelected
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) :
    C2Q3SelectedAchronalMeetProvider D := by
  classical
  let A : Set X := Classical.choose hQ3.2
  have hA : S.C2CauchySurface A := Classical.choose_spec hQ3.2
  have hP := P.meet hA
  exact
    { cauchySet := A
      cauchy := hA
      achronal := hP.1
      noncompact := hP.2.1
      meet := hP.2.2 }

noncomputable def C2Q3AchronalMeetProvider.toProjectionData
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) : C2Q4CauchyProjectionData D := by
  classical
  let A : Set X := Classical.choose hQ3.2
  have hA : S.C2CauchySurface A := Classical.choose_spec hQ3.2
  have hP := P.meet hA
  exact ⟨A, hA, hP.2.1, hP.2.2⟩

theorem C2Q3AchronalMeetProvider.toSelected_toProjectionData
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) :
    (P.toSelected D hQ3).toProjectionData D = P.toProjectionData D hQ3 := by
  rfl

theorem c2_q3_achronal_meet_provider_not_complete
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) :
    ¬ S.C2IsCausallyComplete := by
  exact c2_q4_cauchy_projection_not_complete D (P.toProjectionData D hQ3)

/-- The separated Q3 controls feed the same incompleteness consumer after explicit composition.
The achronality provider and the noncompact/two-meet provider remain independent hypotheses; this
theorem does not manufacture either one from global causality or trappedness. -/
theorem C2Q3CauchyMeetProvider.not_complete_of_achronal_provider
    (P : C2Q3CauchyMeetProvider (S := S) D)
    (A : C2Q3AchronalCauchyProvider (S := S))
    (hQ3 : S.C2Q3GlobalCausality) :
    ¬ S.C2IsCausallyComplete := by
  exact c2_q3_achronal_meet_provider_not_complete
    (D := D) (P.toAchronalMeet D A) hQ3

/-- Package the same selected surface as complete Q5 data.  The projection obligation remains
the explicit output of the supplied two-meet provider; this definition does not construct it. -/
noncomputable def C2Q3AchronalMeetProvider.toQ5Data
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) : C2Q5Data (S := S) :=
  (P.toProjectionData D hQ3).toQ5Data D

theorem c2_q3_achronal_meet_provider_q5_not_complete
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality) :
    ¬ S.C2IsCausallyComplete := by
  exact C2Q5Data.not_complete (S := S) (P.toQ5Data D hQ3)

/- The same selected surface also consumes the corrected focal chronology obstruction. -/
theorem c2_q3_achronal_meet_provider_focal_not_cauchy_pair
    (P : C2Q3AchronalMeetProvider (S := S) D)
    (hQ3 : S.C2Q3GlobalCausality)
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (C : C2FocalSG40Provider F)
    (hR : C2FocalTimelikeResult (S := S) F C) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈
          (P.toProjectionData D hQ3).cauchySet ∧
        normalGeo S σ ℓ u₀ C.b ∈ (P.toProjectionData D hQ3).cauchySet) := by
  classical
  let Q := P.toProjectionData D hQ3
  have hA : S.C2IsAchronal Q.cauchySet := (P.meet Q.cauchy).1
  exact C2FocalTimelikeResult.not_achronal_pair F C hR hA

noncomputable def C2Q3AchronalCauchyProvider.toSurface
    (P : C2Q3AchronalCauchyProvider (S := S))
    (hQ3 : S.C2Q3GlobalCausality) : C2AchronalCauchySurface (S := S) := by
  classical
  let A : Set X := Classical.choose hQ3.2
  have hA : S.C2CauchySurface A := Classical.choose_spec hQ3.2
  exact ⟨A, hA, P.achronal_of_cauchy hA⟩

/-- Q3-selected achronal Cauchy data exclude simultaneous focal endpoints for every corrected
slice supplied by the focal/SG40 bridge. -/
theorem c2_q3_focal_not_cauchy_pair
    (P : C2Q3AchronalCauchyProvider (S := S))
    (hQ3 : S.C2Q3GlobalCausality)
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider F)
    (hR : C2FocalTimelikeResult (S := S) F D) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈ (P.toSurface hQ3).carrier ∧
        normalGeo S σ ℓ u₀ D.b ∈ (P.toSurface hQ3).carrier) := by
  exact C2FocalTimelikeResult.not_cauchy_pair F D hR (P.toSurface hQ3)

end LorentzSpacetimeC2

end SingularityLab.Geometry
