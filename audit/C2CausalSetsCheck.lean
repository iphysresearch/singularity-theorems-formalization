import SingularityLab.Geometry.C2CausalSets

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Both directions use the actual original time orientation on an arbitrary C² metric.
example (x : X) (U : Set X) (hU : U ∈ 𝓝 x) : ∃ y ∈ U, S.C2Chron x y :=
  S.exists_c2Chron_near_future x U hU
example (x : X) (U : Set X) (hU : U ∈ 𝓝 x) : ∃ y ∈ U, S.C2Chron y x :=
  S.exists_c2Chron_near_past x U hU

-- Literal sets and the frozen horismos retain the whole-carrier quantifier.
example (A : Set X) (z : X) : z ∈ S.C2IFut A ↔ ∃ x ∈ A, S.C2Chron x z := Iff.rfl
example (A : Set X) (z : X) : z ∈ S.C2JFut A ↔ ∃ x ∈ A, S.C2Caus x z := Iff.rfl
example (A : Set X) : IsOpen (S.C2IFut A) := S.isOpen_c2IFut A
example (A : Set X) : A ⊆ S.C2JFut A := S.subset_c2JFut A
example (A : Set X) : S.C2IFut A ⊆ S.C2JFut A := S.c2IFut_subset_c2JFut A
example (A : Set X) : S.C2JFut A ⊆ closure (S.C2IFut A) :=
  S.c2JFut_subset_closure_c2IFut A
example (A : Set X) : closure (S.C2JFut A) = closure (S.C2IFut A) :=
  S.closure_c2JFut_eq_closure_c2IFut A
example (A : Set X) : S.C2EFut A = S.C2JFut A \ S.C2IFut A := S.c2EFut_eq_diff A

-- A composed consumer really uses both closure propagation statements.
example {A : Set X} {x y z : X} (hx : x ∈ closure (S.C2JFut A))
    (hxy : S.C2Caus x y) (hyz : S.C2Chron y z) : z ∈ S.C2IFut A :=
  S.mem_c2IFut_of_closure_c2JFut_chron (S.mem_closure_c2JFut_of_caus hx hxy) hyz

#print axioms LorentzSpacetimeC2.C2Chron.caus
#print axioms LorentzSpacetimeC2.C2Caus.refl
#print axioms LorentzSpacetimeC2.exists_c2Chron_near_future
#print axioms LorentzSpacetimeC2.exists_c2Chron_near_past
#print axioms LorentzSpacetimeC2.isOpen_c2IFut
#print axioms LorentzSpacetimeC2.subset_c2JFut
#print axioms LorentzSpacetimeC2.c2IFut_subset_c2JFut
#print axioms LorentzSpacetimeC2.c2JFut_subset_closure_c2IFut
#print axioms LorentzSpacetimeC2.closure_c2JFut_eq_closure_c2IFut
#print axioms LorentzSpacetimeC2.c2EFut_eq_diff
#print axioms LorentzSpacetimeC2.mem_c2IFut_of_closure_c2JFut_chron
#print axioms LorentzSpacetimeC2.mem_closure_c2JFut_of_caus

end SingularityLab.Geometry
