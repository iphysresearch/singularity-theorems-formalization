import SingularityLab.Geometry.SG31Main
import SingularityLab.Geometry.SG31Ctl

/-!
# SG-31: expected targets registered before the proofs

**Registration (C1).**  The 17 entries below fix the exact SG-31 target types: each is a named
transparent `Prop` of `SingularityLab/Geometry/SG31Spec.lean` or `SG31CtlSpec.lean`, written and
type-checked before any SG-31 proof, and this block references no production theorem.
**Closure** (added only after the proofs, below) closes each registered type by a production theorem
whose statement is literally that type.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG31Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Registered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

-- general targets (registered types)
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.DetZeroConjTimelike S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.DetZeroConjNull S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.TangentJacobiNoConj S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.GenericTidalIff S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.C2ActualTimelikeFocusing S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.C2ActualNullFocusing S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.BudgetFocusingTimelike S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.BudgetFocusingNull S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.SurfaceDataFocalNull S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.SurfaceDataFocalTimelike S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.C2ActualFocusingConsumer S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.CompleteFocusNoMax S
example (S : LorentzSpacetimeC2 E X) : Prop := SG31Spec.SG31MainRoot S

-- control targets (registered types)
example : Prop := SG31Spec.CtlPWTimelike30PK
example : Prop := SG31Spec.CtlPWNull30PK
example : Prop := SG31Spec.CtlNonGenericK
example : Prop := SG31Spec.CtlRootsOnSpw

end Registered

end SG31Expected

end SingularityLab

/-! ### Closure (added after the SG-31 proofs)

Each registered type above is closed by a production theorem whose statement is literally that
named proposition (no restatement). -/

namespace SingularityLab

namespace SG31Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG31Spec.DetZeroConjTimelike S :=
  LorentzSpacetimeC2.detZeroConjTimelike S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.DetZeroConjNull S :=
  LorentzSpacetimeC2.detZeroConjNull S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.TangentJacobiNoConj S :=
  LorentzSpacetimeC2.tangentJacobiNoConj S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.GenericTidalIff S :=
  LorentzSpacetimeC2.genericTidalIff S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.C2ActualTimelikeFocusing S :=
  LorentzSpacetimeC2.c2ActualTimelikeFocusing S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.C2ActualNullFocusing S :=
  LorentzSpacetimeC2.c2ActualNullFocusing S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.BudgetFocusingTimelike S :=
  LorentzSpacetimeC2.budgetFocusingTimelike S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.BudgetFocusingNull S :=
  LorentzSpacetimeC2.budgetFocusingNull S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.SurfaceDataFocalNull S :=
  LorentzSpacetimeC2.surfaceDataFocalNull S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.SurfaceDataFocalTimelike S :=
  LorentzSpacetimeC2.surfaceDataFocalTimelike S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.C2ActualFocusingConsumer S :=
  LorentzSpacetimeC2.c2ActualFocusingConsumer S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.CompleteFocusNoMax S :=
  LorentzSpacetimeC2.completeFocusNoMax S
example (S : LorentzSpacetimeC2 E X) : SG31Spec.SG31MainRoot S :=
  LorentzSpacetimeC2.sg31MainRoot S

example : SG31Spec.CtlPWTimelike30PK := SG31Spec.ctlPWTimelike30PK
example : SG31Spec.CtlPWNull30PK := SG31Spec.ctlPWNull30PK
example : SG31Spec.CtlNonGenericK := SG31Spec.ctlNonGenericK
example : SG31Spec.CtlRootsOnSpw := SG31Spec.ctlRootsOnSpw

end Closure

end SG31Expected

end SingularityLab
