import SingularityLab.Geometry.C2Q3FiniteChain

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

example {R : Set X} {x z : X} (h : S.C2LocalCausalChain R x z) : S.C2Caus x z :=
  S.c2_local_causal_chain_to_global h

example {R : Set X} {x z : X} (h : S.C2LocalChronologicalChain R x z) : S.C2Chron x z :=
  S.c2_local_chronological_chain_to_global h

#print axioms c2_local_causal_chain_to_global
#print axioms c2_local_chronological_chain_to_global

end LorentzSpacetimeC2

end SingularityLab.Geometry
