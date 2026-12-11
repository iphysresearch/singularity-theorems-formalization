import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem SingularityLab.Analysis.norm_le_sym {r r' : ℝ → G} {t₀ T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt r (r' t) (Icc (t₀ - T) (t₀ + T)) t)
    (hb : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r t₀‖ ≤ δ) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by sorry
