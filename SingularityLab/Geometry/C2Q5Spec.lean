import SingularityLab.Geometry.C2Q4Spec

/-!
# Q5 C1 registration: actual C² Cauchy-projection contradiction data

Q5 is registered as a conditional projection obligation.  The proved part is the exact-once
contradiction for an actual maximal C² causal geodesic meeting an actual C² Cauchy surface twice.
The missing theorem is the construction of such a double meet from Q4 trapping data under causal
completeness; it is represented by an explicit obligation and is not smuggled in as an axiom.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Two distinct intersections of one actual maximal C² causal geodesic with a Cauchy set. -/
def C2CauchyDoubleMeet (S : LorentzSpacetimeC2 E X) (A : Set X) (G : ℝ → X) (D : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ D ∧ b ∈ D ∧ G a ∈ A ∧ G b ∈ A ∧ a ≠ b

/-- The projection obligation left by the Q4-to-Q5 global argument. -/
def C2CauchyProjectionObligation (A : Set X) : Prop :=
  S.C2IsCausallyComplete →
    ∃ (G : ℝ → X) (D : Set ℝ),
      S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧
      C2CauchyDoubleMeet S A G D

/-- Q5 data: an actual C² Cauchy surface plus the unresolved projection obligation. -/
structure C2Q5Data where
  cauchySet : Set X
  cauchy : S.C2CauchySurface cauchySet
  noncompact : ¬ IsCompact cauchySet
  projection : S.C2CauchyProjectionObligation cauchySet

/-- A Cauchy surface cannot be met twice by one actual maximal causal geodesic. -/
theorem c2_cauchyDoubleMeet_false {A : Set X} {G : ℝ → X} {D : Set ℝ}
    (hA : S.C2CauchySurface A)
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t))
    (hdouble : C2CauchyDoubleMeet S A G D) : False := by
  rcases hA G D hG hC with ⟨t, ht, huniq⟩
  rcases hdouble with ⟨a, b, ha, hb, hGa, hGb, hab⟩
  have hat : a = t := huniq a ⟨ha, hGa⟩
  have hbt : b = t := huniq b ⟨hb, hGb⟩
  exact hab (hat.trans hbt.symm)

/-- If the projection obligation is constructed, causal completeness is impossible. -/
theorem c2_not_complete_of_projection {A : Set X}
    (hA : S.C2CauchySurface A)
    (hproj : S.C2CauchyProjectionObligation A) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomp
  rcases hproj hcomp with ⟨G, D, hG, hC, hdouble⟩
  exact c2_cauchyDoubleMeet_false (S := S) hA hG hC hdouble

/-- Consumer for the proof-bearing Q5 package. -/
theorem C2Q5Data.not_complete (Q : C2Q5Data S) : ¬ S.C2IsCausallyComplete :=
  c2_not_complete_of_projection (S := S) Q.cauchy Q.projection

end LorentzSpacetimeC2

end SingularityLab.Geometry
