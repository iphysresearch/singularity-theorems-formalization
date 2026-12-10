import SingularityLab.MatrixODE.RotatingPulseIndex
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory Filter Topology

theorem rotatingPulse_shift_fixed_fullLine (L δ : ℝ) {e : Fin 2 → ℝ}
    (he : e ⬝ᵥ e = 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (fun s => indexIntegrand (rotatingPulseK L (s-δ))
      (f s • e) (deriv f s • e)) ∧
    0 ≤ ∫ s : ℝ, indexIntegrand (rotatingPulseK L (s-δ))
      (f s • e) (deriv f s • e) := by
  let g : ℝ → ℝ := fun u => f (u+δ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_id.add contDiff_const)
  have hcg : HasCompactSupport g := by
    simpa [g, Function.comp_def] using
      hcf.comp_homeomorph (Homeomorph.addRight δ)
  have hdg (u : ℝ) : HasDerivAt g (deriv f (u+δ)) u := by
    change HasDerivAt (fun x => f (x+δ)) (deriv f (u+δ)) u
    exact HasDerivAt.comp_add_const u δ
      ((hf.differentiable (by simp)).differentiableAt.hasDerivAt)
  let F : ℝ → ℝ := fun s => indexIntegrand (rotatingPulseK L (s-δ))
    (f s • e) (deriv f s • e)
  let G : ℝ → ℝ := fun u => indexIntegrand (rotatingPulseK L u)
    (g u • e) (deriv g u • e)
  have hwhole (u : ℝ) : F (u+δ) = G u := by
    dsimp only [G]
    rw [(hdg u).deriv]
    simp only [F, g, add_sub_cancel_right]
  have hF : F = fun s => G (s-δ) := by
    funext s
    simpa only [sub_add_cancel] using hwhole (s-δ)
  have hIG : Integrable G := rotatingPulse_fixed_integrable L e hg hcg
  have hIF : Integrable F := by
    rw [hF]
    simpa only [sub_eq_add_neg] using hIG.comp_add_right (-δ)
  have hInt : (∫ s : ℝ, F s) = ∫ u : ℝ, G u := by
    calc
      _ = ∫ u : ℝ, F (u+δ) := (MeasureTheory.integral_add_right_eq_self F δ).symm
      _ = _ := integral_congr_ae (Eventually.of_forall hwhole)
  refine ⟨hIF, ?_⟩
  change 0 ≤ ∫ s : ℝ, F s
  rw [hInt]
  exact rotatingPulse_fixed_fullLine_nonneg L he hg hcg

end SingularityLab.MatrixODE
