import SingularityLab.Geometry.C2Q5Spec

/-!
# Q5 explicit projection-witness bridge

`C2Q5Spec` records the remaining projection statement as an implication under causal
completeness.  This module separates the concrete same-spacetime witness from that implication:
an explicit maximal causal geodesic with two distinct intersections with the same Cauchy set
immediately supplies the obligation and hence the incompleteness contradiction.  No witness is
constructed here from trappedness, compactness, or global hyperbolicity.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A concrete same-spacetime Q5 witness: one maximal causal geodesic meets `A` twice. -/
structure C2CauchyDoubleMeetWitness (A : Set X) where
  G : ℝ → X
  D : Set ℝ
  maximal : S.IsMaximalSpacetimeGeodesic G D
  causal : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)
  double : C2CauchyDoubleMeet S A G D

/-- An explicit witness supplies the projection obligation without assuming completeness. -/
theorem C2CauchyDoubleMeetWitness.projection {A : Set X}
    (W : C2CauchyDoubleMeetWitness (S := S) A) :
    S.C2CauchyProjectionObligation A := by
  intro _
  exact ⟨W.G, W.D, W.maximal, W.causal, W.double⟩

/-- The Q5 contradiction consumes the concrete witness and an actual Cauchy surface. -/
theorem C2CauchyDoubleMeetWitness.not_complete {A : Set X}
    (hA : S.C2CauchySurface A) (W : C2CauchyDoubleMeetWitness (S := S) A) :
    ¬ S.C2IsCausallyComplete :=
  c2_not_complete_of_projection (S := S) hA W.projection

end LorentzSpacetimeC2

end SingularityLab.Geometry
