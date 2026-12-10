import SingularityLab.Geometry.C2ChronOpen

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Exact arbitrary-C² API: no smooth source, chronology assumption or global bridge supplied.
example {x y : X} (hxy : S.C2Chron x y) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V, S.C2Chron x' y' :=
  LorentzSpacetimeC2.c2_chron_open hxy

example {x y : X} (hxy : S.C2Chron x y) : ∀ᶠ z in 𝓝 y, S.C2Chron x z :=
  hxy.eventually_right

example {x y : X} (hxy : S.C2Chron x y) : ∀ᶠ z in 𝓝 x, S.C2Chron z y :=
  hxy.eventually_left

example (x y : X) : IsOpen ({z | S.C2Chron x z} ∩ {z | S.C2Chron z y}) :=
  (S.isOpen_c2ChronFuture x).inter (S.isOpen_c2ChronPast y)

example : IsOpen {q : X × X | S.C2Chron q.1 q.2} := S.isOpen_c2Chron

#print axioms LorentzSpacetimeC2.logRelT_eventually_joint
#print axioms LorentzSpacetimeC2.logRelT_eventually_right
#print axioms LorentzSpacetimeC2.logRelT_eventually_left
#print axioms LorentzSpacetimeC2.C2Chron.eventually_right
#print axioms LorentzSpacetimeC2.C2Chron.eventually_left
#print axioms LorentzSpacetimeC2.c2_chron_open
#print axioms LorentzSpacetimeC2.isOpen_c2ChronFuture
#print axioms LorentzSpacetimeC2.isOpen_c2ChronPast
#print axioms LorentzSpacetimeC2.isOpen_c2Chron

end SingularityLab.Geometry
