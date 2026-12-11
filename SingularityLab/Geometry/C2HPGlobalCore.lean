import SingularityLab.Geometry.C2HPDefs

/-!
# C² HP global contradiction contract

This module is a typed interface for the three genuinely global obligations still absent from the
C² development.  It does not assert them as axioms: a `C2HPGlobalCore` value must be constructed
from actual C² causal-limit, strong-causality, trapped-set and reconvergence proofs.  The consumer
theorem below is nevertheless fully proved and combines that future proof with the actual SG31
focusing bridge in `C2HPDefs`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The three branch-specific global contradictions required by the C² HP proof. -/
structure C2HPGlobalCore : Prop where
  future_trapped : ∀ {Z : Set X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2IsFutureTrapped Z → False
  past_trapped : ∀ {Z : Set X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2IsPastTrapped Z → False
  reconverging : ∀ {p : X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2ReconvergingPoint p → False

/-- Conditional C² Hawking–Penrose consumer.  The only unfilled input is the actual global core. -/
theorem c2_hawking_penrose_of_global_core
    [Fact (Module.finrank ℝ E = 4)]
    (hcore : S.C2HPGlobalCore) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric)
    (htrap : S.C2HPTrappingData) : ¬ S.C2IsCausallyComplete := by
  intro hcomp
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomp hR hgen
  rcases htrap with ⟨Z, hZ⟩ | ⟨p, hp⟩ | ⟨Z, hZ⟩
  · exact hcore.future_trapped hchr hconj hZ
  · exact hcore.reconverging hchr hconj hp
  · exact hcore.past_trapped hchr hconj hZ

end LorentzSpacetimeC2

end SingularityLab.Geometry
