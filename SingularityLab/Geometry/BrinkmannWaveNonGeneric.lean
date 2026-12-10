import SingularityLab.Geometry.BrinkmannWaveAxis
import SingularityLab.Geometry.ClassicalFocusing

/-! The parallel v-null direction of this ACTUAL anisotropic spacetime
violates the original genericity condition, on a real maximal complete line. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open Set
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

theorem tidalForm_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b : E4) :
    (anisotropicMetric K hK).tidalForm z (ev 1) a b = 0 := by
  simp [LorentzMetric.tidalForm, LorentzMetric.Rm, riem_ev_one_right hK]
theorem genTensor_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c d : E4) :
    (anisotropicMetric K hK).genTensor z (ev 1) a b c d = 0 := by
  simp [LorentzMetric.genTensor, tidalForm_ev_one hK]
theorem not_isGenericAt_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z : E4) :
    ¬ (anisotropicSpacetime K hK).IsGenericAt z (ev 1) := by
  rintro ⟨a, b, c, d, h⟩
  change ((anisotropicSpacetime K hK).met z).genTensor (chartAt E4 z z) (ev 1) a b c d ≠ 0 at h
  rw [spacetime_met, PlaneWave.chartAt_apply] at h
  exact h (genTensor_ev_one hK z a b c d)
theorem vLine_not_generic
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (p : E4) (t : ℝ) :
    ¬ (anisotropicSpacetime K hK).IsGenericAt (vLine p t) (vel (vLine p) t) := by
  rw [vLine_vel]
  exact not_isGenericAt_ev_one hK _

theorem not_causalGeneric
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    ¬ (anisotropicSpacetime K hK).CausalGeneric := by
  intro h
  obtain ⟨t, _, ht⟩ := h (vLine 0) univ (isMaximal_vLine hK 0)
    (fun t _ => (vLine_future_null hK 0 t).1)
  exact vLine_not_generic hK 0 t ht

theorem rotatingPulse_not_causalGeneric : ¬ rotatingPulseSpacetime.CausalGeneric :=
  not_causalGeneric (MatrixODE.rotatingPulseK_contDiff (200 * Real.pi))

end SingularityLab.Geometry.BrinkmannWave
