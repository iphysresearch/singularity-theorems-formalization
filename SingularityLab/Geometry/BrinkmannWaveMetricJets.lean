import SingularityLab.Geometry.BrinkmannWaveMetric
import SingularityLab.Geometry.DoubleCoframeMetricJets
import SingularityLab.Geometry.QuadraticScalarJets

/-! A concrete Lorentz-metric consumer of the actual metric-jet formulas.
The flat comparison metric is the same off-diagonal Brinkmann metric with H=0.
The diagonal Minkowski coordinate form is not substituted for this metric. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open ContinuousLinearMap Set Filter Topology
open Minkowski (E4 ev)

theorem zeroHeight_metric_g :
    (metric (fun _ : E4 => 0) contDiff_const).g = fun _ => PlaneWave.g0 := by
  ext z u v
  simp [metric, g]

theorem zeroHeight_Γ :
    (metric (fun _ : E4 => 0) contDiff_const).Γ = fun _ => 0 := by
  funext z
  have hd : fderiv ℝ (metric (fun _ : E4 => 0) contDiff_const).g z = 0 := by
    rw [zeroHeight_metric_g]
    simp
  simp [LorentzMetric.Γ, hd]

theorem zeroHeight_riem (z u v w : E4) :
    (metric (fun _ : E4 => 0) contDiff_const).riem z u v w = 0 := by
  simp [LorentzMetric.riem, zeroHeight_Γ]

theorem metric_g_as_doubleCoframe (H : E4 → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    (metric H hH).g = fun y => (metric (fun _ : E4 => 0) contDiff_const).g y +
      doubleCoframePerturbation H (fun _ => 0)
        (fun _ => (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ))
        (fun _ => (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ)) y := by
  ext y u v
  simp [metric, g, doubleCoframePerturbation, weightedCoframeSquare, coframeSquare_apply,
    PlaneWave.cf_apply]
  ring

theorem metric_firstJet_of_flatHeight {H : E4 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {z : E4} (hH0 : H z = 0) (hdH0 : fderiv ℝ H z = 0) :
    (metric H hH).g z = (metric (fun _ : E4 => 0) contDiff_const).g z ∧
      fderiv ℝ (metric H hH).g z = fderiv ℝ (metric (fun _ : E4 => 0) contDiff_const).g z := by
  have hH2 : ContDiffAt ℝ 2 H z :=
    hH.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hform := Filter.Eventually.of_forall (f := 𝓝 z)
    (congrFun (metric_g_as_doubleCoframe H hH))
  exact LorentzMetric.doubleCoframe_metric_firstJet hH2 contDiffAt_const contDiffAt_const
    contDiffAt_const hH0 rfl hdH0 (by simp) (mem_univ z) hform

/-- The positive screen-Hessian sign comes from the new actual metric-jet path. -/
theorem Rm_screen_of_flatHeight {H : E4 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {z : E4} (hH0 : H z = 0) (hdH0 : fderiv ℝ H z = 0)
    (ei ej : E4) (hi : ei 0 = 0) (hj : ej 0 = 0) :
    (metric H hH).Rm z ej (ev 0) (ev 0) ei =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) z ej ei := by
  have hH2 : ContDiffAt ℝ 2 H z :=
    hH.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hform := Filter.Eventually.of_forall (f := 𝓝 z)
    (congrFun (metric_g_as_doubleCoframe H hH))
  have hR := LorentzMetric.doubleCoframe_Rm_screen hH2 contDiffAt_const contDiffAt_const
    contDiffAt_const hH0 rfl hdH0 (by simp) (mem_univ z) hform (mem_univ z) (ev 0) ei ej hi hj hi hj
  have hflat : (metric (fun _ : E4 => 0) contDiff_const).Rm z ej (ev 0) (ev 0) ei = 0 := by
    simp [LorentzMetric.Rm, zeroHeight_riem]
  rw [hflat, sub_zero] at hR
  simpa [ev] using hR

/-- A realized smooth Lorentz metric: H=x² gives g(e₂,R(e₂,e₀)e₀)=+1. -/
theorem unitTransverseHeight_Rm :
    (metric (fun y : E4 => y 2 ^ 2) ((contDiff_apply ℝ ℝ 2).pow 2)).Rm
      0 (ev 2) (ev 0) (ev 0) (ev 2) = 1 := by
  let l : E4 →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have he : (fun y : E4 => y 2 ^ 2) = fun y => l y * l y := by
    funext y
    simp [l, pow_two]
  have hd : fderiv ℝ (fun y : E4 => y 2 ^ 2) 0 = 0 := by
    rw [he, linear_product_fderiv]
    simp
  have h := Rm_screen_of_flatHeight ((contDiff_apply ℝ ℝ 2).pow 2)
    (z := (0 : E4)) (by simp) hd (ev 2) (ev 2) (by simp [ev]) (by simp [ev])
  have h2 : fderiv ℝ (fderiv ℝ (fun y : E4 => y 2 ^ 2)) 0 (ev 2) (ev 2) = 2 := by
    rw [he, linear_product_secondJet]
    norm_num [l, ev]
  rw [h2] at h
  simpa using h

end SingularityLab.Geometry.BrinkmannWave
