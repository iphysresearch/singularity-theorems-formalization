import SingularityLab.Geometry.C2CausalRelations

set_option autoImplicit false

namespace SingularityLab.Geometry
open Set

-- Deliberately omit endpoint equality: containment proofs cannot fill the join obligation.
example {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop} {R : Set Y}
    (hQlt : ∀ σ a b, Q σ a b → a < b)
    (hshift : ∀ σ a b m, Q σ a b → Q (fun t => σ (t + m)) (a - m) (b - m))
    {c d : ℝ → Y} {a b u v : ℝ} (hc : PWC2 Q c a b) (hd : PWC2 Q d u v)
    (hcR : ∀ t ∈ Icc a b, c t ∈ R) (hdR : ∀ t ∈ Icc u v, d t ∈ R) :
    ∃ q : ℝ → Y, PWC2 Q q a (b + (v - u)) ∧ q a = c a ∧
      q (b + (v - u)) = d v ∧ ∀ t ∈ Icc a (b + (v - u)), q t ∈ R := by
  exact PWC2.joinIn hQlt hshift hc hd hcR hdR

end SingularityLab.Geometry
