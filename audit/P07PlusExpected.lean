import SingularityLab.Geometry.P07PlusMain

/-!
# P-07+: expected targets registered before the proofs

**Registration (C1).**  The entries below fix the exact P-07+ target types from
`SingularityLab/Geometry/P07PlusSpec.lean`, written and type-checked before any P-07+ proof, and
this block references no production theorem.

**`P07PlusWitness` is registered as a type only and is deliberately NOT closed**: this round proves
no witness.  The closure block below closes exactly the two structural targets, both of which are
theorems of the frozen SG-06 machinery plus model eliminations, and neither of which asserts
`WITNESS_CLOSED` or `IMPOSSIBILITY_CLOSED`.  Status this round: `OPEN_WITH_CONTROLS`.
-/

set_option linter.unusedVariables false

open Set Filter Topology

namespace SingularityLab

namespace P07PlusExpected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Registered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

-- non-empty test-family and compensation targets (registered types, not closed this round)
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusNonemptyTimelike S
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusNonemptyNull S
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusNegativeRicciOnTestLine S
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusTimelikeCompensation S
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusNullHalfLineCompensation S
example (S : LorentzSpacetime E X) : Prop := P07PlusSpec.P07PlusSameSpacetimePackage S
-- the witness: type registered, closure deliberately absent
example : Prop := P07PlusSpec.P07PlusWitness

-- structural targets (closed below)
example : Prop := P07PlusSpec.P07PlusWitnessIncomplete E X
example : Prop := P07PlusSpec.P07PlusCandidateElimination E X

end Registered

end P07PlusExpected

end SingularityLab

/-! ### Closure (structural targets only; no witness) -/

namespace SingularityLab

namespace P07PlusExpected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

example : P07PlusSpec.P07PlusWitnessIncomplete E X := P07PlusSpec.p07PlusWitnessIncomplete
example : P07PlusSpec.P07PlusCandidateElimination E X :=
  P07PlusSpec.p07PlusCandidateElimination

end Closure

end P07PlusExpected

end SingularityLab
