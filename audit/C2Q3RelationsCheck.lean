import SingularityLab.Geometry.C2CausalRelations

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- No smooth space-time object, dimension assumption, chronology, or global bridge is supplied.
example {R : Set X} {x y z : X} (h₁ : S.ChronIn R x y) (h₂ : S.ChronIn R y z) :
    S.ChronIn R x z := LorentzSpacetimeC2.ChronIn.trans h₁ h₂

example {R : Set X} {x y z : X} (h₁ : S.CausIn R x y) (h₂ : S.CausIn R y z) :
    S.CausIn R x z := LorentzSpacetimeC2.CausIn.trans h₁ h₂

example {w x y z : X} (h₁ : S.C2Chron w x) (h₂ : S.C2Chron x y)
    (h₃ : S.C2Chron y z) : S.C2Chron w z :=
  (h₁.trans h₂).trans h₃

example {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Caus y z) :
    S.C2Caus x z := h₁.trans h₂

example {c : ℝ → X} {a b l m : ℝ} (h : S.IsPWFutureCausalC2 c a b) (hl : 0 < l) :
    S.IsPWFutureCausalC2 (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l) :=
  h.comp_affine hl

example {c : ℝ → X} {a b l m : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) (hl : 0 < l) :
    S.IsPWFutureTimelikeC2 (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l) :=
  h.comp_affine hl

#print axioms PWC2.congr
#print axioms PWC2.comp_affine
#print axioms PWC2.joinIn
#print axioms LorentzSpacetimeC2.IsPWFutureCausalC2.comp_affine
#print axioms LorentzSpacetimeC2.IsPWFutureTimelikeC2.comp_affine
#print axioms LorentzSpacetimeC2.ChronIn.trans
#print axioms LorentzSpacetimeC2.CausIn.trans
#print axioms LorentzSpacetimeC2.C2Chron.trans
#print axioms LorentzSpacetimeC2.C2Caus.trans

end SingularityLab.Geometry
