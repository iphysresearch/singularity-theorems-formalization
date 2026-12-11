import SingularityLab.Geometry.ScalarSmulJets
import SingularityLab.Geometry.ScalarStress

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual continuous bilinear form θ(U)θ(V). -/
noncomputable def coframeSquare (θ : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) θ θ

@[simp] theorem coframeSquare_apply (θ : E →L[ℝ] ℝ) (U V : E) :
    coframeSquare θ U V = θ U * θ V := by
  simp [coframeSquare, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem coframeSquare_contDiffAt {θ : E → E →L[ℝ] ℝ} {x : E}
    (hθ : ContDiffAt ℝ 2 θ x) :
    ContDiffAt ℝ 2 (fun y => coframeSquare (θ y)) x := by
  have hL : ContDiff ℝ 2 (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact (hL.contDiffAt.comp x hθ).clm_apply hθ

noncomputable def weightedCoframeSquare (A : E → ℝ) (θ : E → E →L[ℝ] ℝ)
    (y : E) : E →L[ℝ] E →L[ℝ] ℝ := A y • coframeSquare (θ y)

theorem weightedCoframeSquare_contDiffAt {A : E → ℝ} {θ : E → E →L[ℝ] ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hθ : ContDiffAt ℝ 2 θ x) :
    ContDiffAt ℝ 2 (weightedCoframeSquare A θ) x := hA.smul (coframeSquare_contDiffAt hθ)

theorem weightedCoframeSquare_firstJet_zero {A : E → ℝ} {θ : E → E →L[ℝ] ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hθ : ContDiffAt ℝ 2 θ x)
    (hA0 : A x = 0) (hdA0 : fderiv ℝ A x = 0) :
    fderiv ℝ (weightedCoframeSquare A θ) x = 0 :=
  smul_product_firstJet_zero (hA.differentiableAt (by norm_num))
    ((coframeSquare_contDiffAt hθ).differentiableAt (by norm_num)) hA0 hdA0

theorem weightedCoframeSquare_secondJet_zero {A : E → ℝ} {θ : E → E →L[ℝ] ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hθ : ContDiffAt ℝ 2 θ x)
    (hA0 : A x = 0) (hdA0 : fderiv ℝ A x = 0) (U V : E) :
    fderiv ℝ (fderiv ℝ (weightedCoframeSquare A θ)) x U V =
      (fderiv ℝ (fderiv ℝ A) x U V) • coframeSquare (θ x) :=
  smul_product_secondJet_zero hA (coframeSquare_contDiffAt hθ) hA0 hdA0 U V

theorem weightedCoframeSquare_secondJet_apply {A : E → ℝ} {θ : E → E →L[ℝ] ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hθ : ContDiffAt ℝ 2 θ x)
    (hA0 : A x = 0) (hdA0 : fderiv ℝ A x = 0) (U V W Z : E) :
    fderiv ℝ (fderiv ℝ (weightedCoframeSquare A θ)) x U V W Z =
      (fderiv ℝ (fderiv ℝ A) x U V) * θ x W * θ x Z := by
  rw [weightedCoframeSquare_secondJet_zero hA hθ hA0 hdA0 U V]
  simp [smul_eq_mul, mul_assoc]

end SingularityLab.Geometry
