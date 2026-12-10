import SingularityLab.Geometry.C2PushUp

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Both directions have exactly the actual relation premises, on an arbitrary C² metric.
example {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Chron y z) :
    S.C2Chron x z := h₁.trans_chron h₂

example {x y z : X} (h₁ : S.C2Chron x y) (h₂ : S.C2Caus y z) :
    S.C2Chron x z := h₁.trans_caus h₂

-- A genuine composed consumer, including both causal flanks and one timelike middle step.
example {w x y z : X} (h₁ : S.C2Caus w x) (h₂ : S.C2Chron x y)
    (h₃ : S.C2Caus y z) : S.C2Chron w z :=
  (h₁.trans_chron h₂).trans_caus h₃

#print axioms LorentzSpacetimeC2.C2Caus.trans_chron
#print axioms LorentzSpacetimeC2.C2Chron.trans_caus

end SingularityLab.Geometry
