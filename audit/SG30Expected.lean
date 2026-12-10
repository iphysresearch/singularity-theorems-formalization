import SingularityLab

/-!
# SG-30: expected targets registered before the proofs

**Registration (C1).**  The 16 entries below fix the exact SG-30 target types: each is a named
transparent `Prop` of `SingularityLab/Geometry/SG30Spec.lean` or `SG30CtlSpec.lean`, written and
type-checked before any SG-30 proof, and this registration block references no production theorem.
**Closure** (added only after the proofs, below the registration) closes each registered type by a
production theorem whose statement is literally that type.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG30Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Registered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

-- general targets (registered types)
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.PW3Props S
example : Prop := SG30Spec.FamilyStayIn X
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.ConjugateScaleProps S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.UnitTLConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.NullConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.CausalConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.MaximalCausalNoInteriorConjugate S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.SpliceNoInteriorConjugate S
example (S : LorentzSpacetimeC2 E X) : Prop := SG30Spec.MainRoot30 S

-- control targets (registered types)
example : Prop := SG30Spec.ControlPWTimelike30
example : Prop := SG30Spec.ControlPWNull30
example : Prop := SG30Spec.ControlPWNonUnit30
example : Prop := SG30Spec.ControlPWEndpoint30
example : Prop := SG30Spec.ControlSHTLNoConj30
example : Prop := SG30Spec.ControlSHNullNoConj30
example : Prop := SG30Spec.ControlTwoChartNoConj30

end Registered

end SG30Expected

end SingularityLab

/-! ### Closure (added after the SG-30 proofs)

Each registered type above is closed by a production theorem whose statement is literally that
named proposition (no restatement). -/

namespace SingularityLab

namespace SG30Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG30Spec.PW3Props S := LorentzSpacetimeC2.pw3Props S
example : SG30Spec.FamilyStayIn X := familyStayIn
example (S : LorentzSpacetimeC2 E X) : SG30Spec.ConjugateScaleProps S :=
  LorentzSpacetimeC2.conjugateScaleProps S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.UnitTLConjugateLongerIn S :=
  LorentzSpacetimeC2.unitTLConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.NullConjugateLongerIn S :=
  LorentzSpacetimeC2.nullConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.CausalConjugateLongerIn S :=
  LorentzSpacetimeC2.causalConjugateLongerIn S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.MaximalCausalNoInteriorConjugate S :=
  LorentzSpacetimeC2.maximalCausalNoInteriorConjugate S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.SpliceNoInteriorConjugate S :=
  LorentzSpacetimeC2.spliceNoInteriorConjugate S
example (S : LorentzSpacetimeC2 E X) : SG30Spec.MainRoot30 S := LorentzSpacetimeC2.mainRoot30 S

example : SG30Spec.ControlPWTimelike30 := SG30Spec.controlPWTimelike30
example : SG30Spec.ControlPWNull30 := SG30Spec.controlPWNull30
example : SG30Spec.ControlPWNonUnit30 := SG30Spec.controlPWNonUnit30
example : SG30Spec.ControlPWEndpoint30 := SG30Spec.controlPWEndpoint30
example : SG30Spec.ControlSHTLNoConj30 := SG30Spec.controlSHTLNoConj30
example : SG30Spec.ControlSHNullNoConj30 := SG30Spec.controlSHNullNoConj30
example : SG30Spec.ControlTwoChartNoConj30 := SG30Spec.controlTwoChartNoConj30

end Closure

end SG30Expected

end SingularityLab
