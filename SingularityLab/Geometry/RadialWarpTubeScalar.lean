import SingularityLab.Geometry.RadialWarpQuadraticAmplitude
import SingularityLab.Geometry.RadialWarpNullCoframes
import SingularityLab.MatrixODE.TidalBoundedCutoff

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)
open MatrixODE

def transverseSquare (z : E4) : ℝ := z 2 ^ 2 + z 3 ^ 2
noncomputable def ratio (z : E4) : ℝ := transverseSquare z / radiusSquare z
def matrixSquareSum (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((K 0 0 ^ 2 + K 0 1 ^ 2) + K 1 0 ^ 2) + K 1 1 ^ 2
noncomputable def energy (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℝ :=
  matrixSquareSum (Q t) + matrixSquareSum (L t)
noncomputable def rhoSquare (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  1 / (100 * (1 + a (cosmicTime z)^2) * (1 + energy Q L (cosmicTime z)))
noncomputable def cutoff (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  tidalBoundedStep (2 - 2 * (ratio z / rhoSquare a Q L z))

theorem energy_eq_sum (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    energy Q L t = ∑ i : Fin 2, ∑ j : Fin 2, ((Q t i j)^2 + (L t i j)^2) := by
  simp [energy, matrixSquareSum, Fin.sum_univ_two]
  ring

theorem transverseSquare_nonneg (z : E4) : 0 ≤ transverseSquare z := by
  unfold transverseSquare
  positivity

theorem radius_decomposition (z : E4) :
    radiusSquare z = circleSquare z + transverseSquare z := by
  simp only [radiusSquare, circleSquare, transverseSquare, Fin.sum_univ_four]
  ring

theorem ratio_nonneg {z : E4} (hz : z ∈ domain) : 0 ≤ ratio z :=
  div_nonneg (transverseSquare_nonneg z) (le_of_lt hz)

theorem energy_nonneg (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : 0 ≤ energy Q L t := by
  unfold energy matrixSquareSum
  positivity

theorem rhoSquare_pos (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    0 < rhoSquare a Q L z := by
  have hs := energy_nonneg Q L (cosmicTime z)
  unfold rhoSquare
  positivity

theorem rhoSquare_le (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    rhoSquare a Q L z ≤ 1 / 100 := by
  have hs := energy_nonneg Q L (cosmicTime z)
  have hx := sq_nonneg (a (cosmicTime z))
  have hd : 0 < 100 * (1 + a (cosmicTime z)^2) * (1 + energy Q L (cosmicTime z)) := by positivity
  unfold rhoSquare
  apply (div_le_iff₀ hd).2
  nlinarith [mul_nonneg hx hs]

theorem cutoff_bounds (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    0 ≤ cutoff a Q L z ∧ cutoff a Q L z ≤ 1 := tidalBoundedStep_bounds _

theorem cutoff_one_of_ratio_le_half (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : ratio z / rhoSquare a Q L z ≤ 1 / 2) : cutoff a Q L z = 1 := by
  unfold cutoff
  apply tidalBoundedStep_one_of_one_le
  linarith

theorem cutoff_zero_of_rhoSquare_le (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : rhoSquare a Q L z ≤ ratio z) : cutoff a Q L z = 0 := by
  have hd : 1 ≤ ratio z / rhoSquare a Q L z :=
    (le_div_iff₀ (rhoSquare_pos a Q L z)).2 (by simpa using hz)
  unfold cutoff
  apply tidalBoundedStep_zero_of_nonpos
  linarith

theorem cutoff_ne_zero_ratio_lt (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hc : cutoff a Q L z ≠ 0) : ratio z < rhoSquare a Q L z := by
  by_contra h
  exact hc (cutoff_zero_of_rhoSquare_le a Q L (le_of_not_gt h))

/-- The R>0 hypothesis is essential: at z=0 the total scalar cutoff has value one. -/
theorem cutoff_ne_zero_mem_angularDomain (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) (hc : cutoff a Q L z ≠ 0) : z ∈ angularDomain := by
  have hq : ratio z < 1 := lt_of_lt_of_le (cutoff_ne_zero_ratio_lt a Q L hc)
    (le_trans (rhoSquare_le a Q L z) (by norm_num))
  have hn : transverseSquare z < radiusSquare z := (div_lt_one hz).1 hq
  have he := radius_decomposition z
  change 0 < circleSquare z
  linarith

theorem transverseSquare_contDiff : ContDiff ℝ (⊤ : ℕ∞) transverseSquare :=
  ((contDiff_apply ℝ ℝ 2).pow 2).add ((contDiff_apply ℝ ℝ 3).pow 2)
theorem ratio_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) ratio domain :=
  transverseSquare_contDiff.contDiffOn.div radiusSquare_contDiff.contDiffOn (fun _ hz => (ne_of_gt hz))

theorem energy_contDiff {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) : ContDiff ℝ (⊤ : ℕ∞) (energy Q L) := by
  unfold energy matrixSquareSum
  exact ((((hQ 0 0).pow 2).add ((hQ 0 1).pow 2)).add ((hQ 1 0).pow 2)).add
    ((hQ 1 1).pow 2) |>.add
    (((((hL 0 0).pow 2).add ((hL 0 1).pow 2)).add ((hL 1 0).pow 2)).add ((hL 1 1).pow 2))

theorem rhoSquare_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rhoSquare a Q L) domain := by
  have hA := ha.fun_comp_contDiffOn cosmicTime_contDiffOn
  have hS := (energy_contDiff hQ hL).fun_comp_contDiffOn cosmicTime_contDiffOn
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E4 => (1 : ℝ)) domain := contDiffOn_const
  have h100 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E4 => (100 : ℝ)) domain := contDiffOn_const
  unfold rhoSquare
  exact h1.div ((h100.mul (h1.add (hA.pow 2))).mul (h1.add hS)) (fun z _ => by
    have hs := energy_nonneg Q L (cosmicTime z)
    positivity)

theorem cutoff_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cutoff a Q L) domain := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E4 => (2 : ℝ)) domain := contDiffOn_const
  have hq := ratio_contDiffOn.div (rhoSquare_contDiffOn ha hQ hL)
    (fun z _ => (rhoSquare_pos a Q L z).ne')
  unfold cutoff
  exact tidalBoundedStep_contDiff.fun_comp_contDiffOn (hc.sub (hc.mul hq))

theorem ratio_nullCirclePoint (t φ : ℝ) : ratio (nullCirclePoint t φ) = 0 := by
  simp [ratio, transverseSquare, nullCirclePoint, nullUnitPoint]

/-- Actual neighborhood equality, not just pointwise chi(P)=1. -/
theorem cutoff_eventually_one {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) (t φ : ℝ) :
    cutoff a Q L =ᶠ[𝓝 (nullCirclePoint t φ)] fun _ => 1 := by
  have hq := ratio_contDiffOn.div (rhoSquare_contDiffOn ha hQ hL)
    (fun z _ => (rhoSquare_pos a Q L z).ne')
  have hc := (hq.contDiffAt (isOpen_domain.mem_nhds (nullCirclePoint_mem_domain t φ))).continuousAt
  have hn := hc.preimage_mem_nhds (isOpen_Iio.mem_nhds
    (show ratio (nullCirclePoint t φ) / rhoSquare a Q L (nullCirclePoint t φ) < (1 / 2 : ℝ) by
      rw [ratio_nullCirclePoint, zero_div]; norm_num))
  filter_upwards [hn] with z hz
  exact cutoff_one_of_ratio_le_half a Q L (le_of_lt hz)

end SingularityLab.Geometry.RadialWarp.Tube
