import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

theorem SingularityLab.Analysis.exists_local (hA : ContinuousOn A (Icc a b)) {C : ℝ} (hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hC1 : 1 ≤ C) {s : ℝ} (hs : s ∈ Icc a b) (x : F) :
    ∃ β : ℝ → F, β s = x ∧
      ∀ t ∈ Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C))),
        HasDerivWithinAt β (A t (β t))
          (Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C)))) t := by sorry
