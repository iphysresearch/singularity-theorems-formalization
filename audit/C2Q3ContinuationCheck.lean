import SingularityLab

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : S.C2Q3ContinuationPackage :=
  S.c2Q3ContinuationPackage

example (S : LorentzSpacetimeC2 E X) {R : Set X} {x z : X}
    (h : S.C2LocalCausalContinuation R x z) : S.C2Caus x z :=
  S.c2_local_causal_continuation_to_global h

example (S : LorentzSpacetimeC2 E X) {R : Set X} {x z : X}
    (h : S.C2LocalChronologicalContinuation R x z) : S.C2Chron x z :=
  S.c2_local_chronological_continuation_to_global h

end SingularityLab.Geometry
