import SingularityLab.Geometry.MetricJetComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : E → ℝ} {B : E → F} {x : E}

theorem smul_product_zeroJet (hA0 : A x = 0) : (fun y => A y • B y) x = 0 := by
  simp [hA0]

theorem smul_product_firstJet_zero (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (hA0 : A x = 0) (hdA0 : fderiv ℝ A x = 0) :
    fderiv ℝ (fun y => A y • B y) x = 0 := by
  rw [fderiv_fun_smul hA hB, hA0, hdA0]
  simp

/-- Actual second derivative, pointwise in two directions. No arbitrary Hessian input. -/
theorem smul_product_secondJet_zero (hA : ContDiffAt ℝ 2 A x)
    (hB : ContDiffAt ℝ 2 B x) (hA0 : A x = 0) (hdA0 : fderiv ℝ A x = 0)
    (U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => A y • B y)) x U V =
      (fderiv ℝ (fderiv ℝ A) x U V) • B x := by
  let p : E → F := fun y => A y • B y
  let K : E → F := fun y => A y • (fderiv ℝ B y V) + (fderiv ℝ A y V) • B y
  have hp : ContDiffAt ℝ 2 p x := hA.smul hB
  have hdA : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hdB : DifferentiableAt ℝ B x := hB.differentiableAt (by norm_num)
  have hdDA : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdDB : DifferentiableAt ℝ (fderiv ℝ B) x :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdDp : DifferentiableAt ℝ (fderiv ℝ p) x :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ p y V) =ᶠ[𝓝 x] K := by
    filter_upwards [hA.eventually (by norm_num), hB.eventually (by norm_num)] with y hAy hBy
    change fderiv ℝ (fun z => A z • B z) y V = _
    rw [fderiv_fun_smul (hAy.differentiableAt (by norm_num)) (hBy.differentiableAt (by norm_num))]
    simp only [K, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
  have hAline := hasDerivAt_line hdA U
  have hBline := hasDerivAt_line hdB U
  have hDAv := (hasDerivAt_line hdDA U).clm_apply (hasDerivAt_const (0 : ℝ) V)
  have hDBv := (hasDerivAt_line hdDB U).clm_apply (hasDerivAt_const (0 : ℝ) V)
  have hK := (hAline.smul hDBv).add (hDAv.smul hBline)
  have hActual := (hasDerivAt_line hdDp U).clm_apply (hasDerivAt_const (0 : ℝ) V)
  have hc : Tendsto (fun s : ℝ => x + s • U) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous (fun s : ℝ => x + s • U) := by fun_prop
    simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
  have heline : (fun s : ℝ => fderiv ℝ p (x + s • U) V) =ᶠ[𝓝 0]
      (fun s => K (x + s • U)) := he.comp_tendsto hc
  have hederiv := hActual.unique (hK.congr_of_eventuallyEq heline)
  simpa [hA0, hdA0] using hederiv

end SingularityLab.Geometry
