import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem SingularityLab.Analysis.norm_le_fwd {r r' : ℝ → G} {a T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hd : ∀ t ∈ Icc a (a + T), HasDerivWithinAt r (r' t) (Icc a (a + T)) t)
    (hb : ∀ t ∈ Icc a (a + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r a‖ ≤ δ) :
    ∀ t ∈ Icc a (a + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by sorry
