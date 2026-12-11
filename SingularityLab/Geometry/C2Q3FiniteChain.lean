import SingularityLab.Geometry.C2Q3Continuation

/-!
# Q3 finite local causal-chain continuation

`C2Q3Continuation` handles one local two-edge splice.  This module iterates the same actual finite
curve-class bridge over an explicitly finite inductive chain.  It does not construct a limit curve,
boundary generator, or global-hyperbolicity instance.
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

/-- A finite nonempty chain of local actual causal connections in one carrier. -/
inductive C2LocalCausalChain (R : Set X) : X → X → Prop
  | edge {x y : X} : S.CausIn R x y → C2LocalCausalChain R x y
  | step {x y z : X} : C2LocalCausalChain R x y → S.CausIn R y z → C2LocalCausalChain R x z

/-- Every finite local causal chain lifts to the global actual causal relation. -/
theorem c2_local_causal_chain_to_global {R : Set X} {x z : X}
    (h : S.C2LocalCausalChain R x z) : S.C2Caus x z := by
  induction h with
  | edge hxy => exact S.causIn_to_global hxy
  | step hxy hyz ih => exact C2Caus.trans (S := S) ih (S.causIn_to_global hyz)

/-- A finite nonempty chain of local actual chronological connections in one carrier. -/
inductive C2LocalChronologicalChain (R : Set X) : X → X → Prop
  | edge {x y : X} : S.ChronIn R x y → C2LocalChronologicalChain R x y
  | step {x y z : X} : C2LocalChronologicalChain R x y → S.ChronIn R y z →
      C2LocalChronologicalChain R x z

/-- Every finite local chronological chain lifts to the global actual chronology. -/
theorem c2_local_chronological_chain_to_global {R : Set X} {x z : X}
    (h : S.C2LocalChronologicalChain R x z) : S.C2Chron x z := by
  induction h with
  | edge hxy => exact S.chronIn_to_global hxy
  | step hxy hyz ih => exact C2Chron.trans (S := S) ih (S.chronIn_to_global hyz)

end LorentzSpacetimeC2

end SingularityLab.Geometry
