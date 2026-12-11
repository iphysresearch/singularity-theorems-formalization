import SingularityLab.Geometry.C2CausalPW

open SingularityLab.Geometry
open Set

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

example {c : ℝ → X} {a b s t : ℝ} (h : S.IsPWFutureCausalC2 c a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContinuousOn c (Icc a b) ∧ S.IsPWFutureCausalC2 c s t :=
  ⟨h.continuousOn, h.restrict has hst htb⟩

example {c : ℝ → X} {a b s t : ℝ} (h : S.IsPWFutureTimelikeC2 c a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContinuousOn c (Icc a b) ∧ S.IsPWFutureTimelikeC2 c s t :=
  ⟨h.continuousOn, h.restrict has hst htb⟩

#print axioms LorentzSpacetimeC2.pwc2_continuousOn
#print axioms LorentzSpacetimeC2.pwc2_restrict
#print axioms LorentzSpacetimeC2.IsPWFutureCausalC2.continuousOn
#print axioms LorentzSpacetimeC2.IsPWFutureCausalC2.restrict
#print axioms LorentzSpacetimeC2.IsPWFutureTimelikeC2.continuousOn
#print axioms LorentzSpacetimeC2.IsPWFutureTimelikeC2.restrict

end SingularityLab.Geometry
