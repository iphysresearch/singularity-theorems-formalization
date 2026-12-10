import SingularityLab.Geometry.C2Q4CompleteBridge
import SingularityLab.Geometry.C2Q5Bridge

/-!
# Q4-to-Q5 projection provider

This module records the exact missing same-spacetime input between the supplied
whole-domain Q4 congruence package and the Q5 Cauchy contradiction.  A provider
must choose one point of the nonempty trapped carrier and exhibit two distinct
parameters on the supplied plus congruence whose images lie on one Cauchy set.
The provider is deliberately explicit: compactness, trappedness, and causal
completeness do not manufacture these two intersections.

SEMANTIC CORRECTION (2026-11-24): the unconditional provider is inconsistent with its Cauchy
field, as proved by `C2Q4CauchyProjectionData.false` in `C2LegacyPenroseRegression`.  It must not
be sought as an actual spacetime witness.  A valid future argument must derive a contradiction
inside the completeness reductio from independent geometry.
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

/--
The structured Q4-to-Q5 projection input.  `meet` is the only global
projection witness: it supplies two distinct points of one supplied plus null
congruence ray on a common Cauchy set.  The trapped carrier and all ray data
remain in the same spacetime package `D`.
-/
structure C2Q4CauchyProjectionData (D : C2TrappedAllCausalData (S := S)) where
  cauchySet : Set X
  cauchy : S.C2CauchySurface cauchySet
  noncompact : ¬ IsCompact cauchySet
  meet : ∀ u ∈ D.trapped.carrier,
    ∃ a b : ℝ,
      a ∈ D.plus.dom u ∧
      b ∈ D.plus.dom u ∧
      a ≠ b ∧
      D.plus.ray u a ∈ cauchySet ∧
      D.plus.ray u b ∈ cauchySet

/-- A projection datum produces the concrete Q5 double-meet witness. -/
def C2Q4CauchyProjectionData.toWitness
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D)
    {u : X} (hu : u ∈ D.trapped.carrier)
    {a b : ℝ}
    (ha : a ∈ D.plus.dom u) (hb : b ∈ D.plus.dom u)
    (hab : a ≠ b)
    (haA : D.plus.ray u a ∈ P.cauchySet)
    (hbA : D.plus.ray u b ∈ P.cauchySet) :
    C2CauchyDoubleMeetWitness (S := S) P.cauchySet := by
  refine ⟨D.plus.ray u, D.plus.dom u, D.plus.maxGeo u hu, ?_, ?_⟩
  · intro t ht
    exact (D.plus.future_null_all u hu t ht).1
  · exact ⟨a, b, ha, hb, haA, hbA, hab⟩

/--
The provider supplies the unresolved Q5 projection obligation in the exact
shape consumed by `C2Q5Spec`.  The completeness implication is retained by the
obligation; no completeness assumption is discharged here.
-/
theorem C2Q4CauchyProjectionData.toProjection
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) :
    S.C2CauchyProjectionObligation P.cauchySet := by
  intro _hcomplete
  rcases D.trapped.nonempty with ⟨u, hu⟩
  rcases P.meet u hu with ⟨a, b, ha, hb, hab, haA, hbA⟩
  let W := C2Q4CauchyProjectionData.toWitness D P hu ha hb hab haA hbA
  exact ⟨W.G, W.D, W.maximal, W.causal, W.double⟩

/-- The provider also fills the complete Q5 data record, including the explicit
noncompactness condition on the Cauchy set. -/
def C2Q4CauchyProjectionData.toQ5Data
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) : C2Q5Data S where
  cauchySet := P.cauchySet
  cauchy := P.cauchy
  noncompact := P.noncompact
  projection := P.toProjection D

/--
Once the explicit projection provider is present, the Q5 contradiction is
immediate.  This theorem does not claim to construct the provider from
compactness or trappedness.
-/
theorem c2_q4_cauchy_projection_not_complete
    (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) :
    ¬ S.C2IsCausallyComplete :=
  c2_not_complete_of_projection (S := S) P.cauchy P.toProjection

end LorentzSpacetimeC2

end SingularityLab.Geometry
