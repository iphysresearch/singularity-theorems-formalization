import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SingularityLab.Analysis.hasDerivWithinAt_glue {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ} (hpc : p ≤ c)
    (hcq : c ≤ q)
    (hα : ∀ t ∈ Icc p c, HasDerivWithinAt α (f t (α t)) (Icc p c) t)
    (hβ : ∀ t ∈ Icc c q, HasDerivWithinAt β (f t (β t)) (Icc c q) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc p q, HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (f t (if t ≤ c then α t else β t)) (Icc p q) t := by sorry
