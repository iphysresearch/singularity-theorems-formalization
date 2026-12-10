import SingularityLab.Geometry.CoframeSquareJets

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Linearity
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : E → F} {x : E}

theorem secondJet_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x U V =
      fderiv ℝ (fderiv ℝ f) x U V + fderiv ℝ (fderiv ℝ g) x U V := by
  have he : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y + fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    exact fderiv_fun_add (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h := congrArg (fun L => L U V) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))] at h
  simpa only [ContinuousLinearMap.add_apply] using h

theorem secondJet_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x U V =
      fderiv ℝ (fderiv ℝ f) x U V - fderiv ℝ (fderiv ℝ g) x U V := by
  have he : fderiv ℝ (fun y => f y - g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y - fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    exact fderiv_fun_sub (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h := congrArg (fun L => L U V) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))] at h
  simpa only [ContinuousLinearMap.sub_apply] using h

theorem secondJet_neg (U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => -f y)) x U V = -fderiv ℝ (fderiv ℝ f) x U V := by
  have he : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y :=
    funext fun y => fderiv_fun_neg
  rw [he, fderiv_fun_neg]
  simp
end Linearity

noncomputable def doubleCoframePerturbation (A B : E → ℝ) (θ ψ : E → E →L[ℝ] ℝ)
    (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -weightedCoframeSquare A θ y - weightedCoframeSquare B ψ y

variable {A B : E → ℝ} {θ ψ : E → E →L[ℝ] ℝ} {x : E}
variable (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
  (hθ : ContDiffAt ℝ 2 θ x) (hψ : ContDiffAt ℝ 2 ψ x)
  (hA0 : A x = 0) (hB0 : B x = 0)
  (hdA0 : fderiv ℝ A x = 0) (hdB0 : fderiv ℝ B x = 0)

include hA hB hθ hψ in
theorem doubleCoframe_contDiffAt : ContDiffAt ℝ 2 (doubleCoframePerturbation A B θ ψ) x :=
  (weightedCoframeSquare_contDiffAt hA hθ).neg.sub (weightedCoframeSquare_contDiffAt hB hψ)

include hA0 hB0 in
theorem doubleCoframe_zeroJet : doubleCoframePerturbation A B θ ψ x = 0 := by
  ext U V
  simp [doubleCoframePerturbation, weightedCoframeSquare, hA0, hB0]

include hA hB hθ hψ hA0 hB0 hdA0 hdB0 in
theorem doubleCoframe_firstJet : fderiv ℝ (doubleCoframePerturbation A B θ ψ) x = 0 := by
  rw [show doubleCoframePerturbation A B θ ψ =
    fun y => -weightedCoframeSquare A θ y - weightedCoframeSquare B ψ y from rfl]
  rw [fderiv_fun_sub ((weightedCoframeSquare_contDiffAt hA hθ).neg.differentiableAt (by norm_num))
    ((weightedCoframeSquare_contDiffAt hB hψ).differentiableAt (by norm_num)), fderiv_fun_neg,
    weightedCoframeSquare_firstJet_zero hA hθ hA0 hdA0,
    weightedCoframeSquare_firstJet_zero hB hψ hB0 hdB0]
  simp

include hA hB hθ hψ hA0 hB0 hdA0 hdB0 in
theorem doubleCoframe_secondJet (U V : E) :
    fderiv ℝ (fderiv ℝ (doubleCoframePerturbation A B θ ψ)) x U V =
      -((fderiv ℝ (fderiv ℝ A) x U V) • coframeSquare (θ x)) -
        (fderiv ℝ (fderiv ℝ B) x U V) • coframeSquare (ψ x) := by
  rw [show doubleCoframePerturbation A B θ ψ =
    fun y => -weightedCoframeSquare A θ y - weightedCoframeSquare B ψ y from rfl]
  rw [secondJet_sub (weightedCoframeSquare_contDiffAt hA hθ).neg
    (weightedCoframeSquare_contDiffAt hB hψ) U V, secondJet_neg,
    weightedCoframeSquare_secondJet_zero hA hθ hA0 hdA0 U V,
    weightedCoframeSquare_secondJet_zero hB hψ hB0 hdB0 U V]

namespace LorentzMetric
variable [FiniteDimensional ℝ E] {M N : LorentzMetric E}
variable (hxM : x ∈ M.U)
  (hform : N.g =ᶠ[𝓝 x] (fun y => M.g y + doubleCoframePerturbation A B θ ψ y))

include hA hB hθ hψ hA0 hB0 hdA0 hdB0 hxM hform in
theorem doubleCoframe_metric_firstJet : N.g x = M.g x ∧ fderiv ℝ N.g x = fderiv ℝ M.g x := by
  have hδ := doubleCoframe_contDiffAt hA hB hθ hψ
  have h0 := hform.self_of_nhds
  change N.g x = M.g x + doubleCoframePerturbation A B θ ψ x at h0
  rw [doubleCoframe_zeroJet hA0 hB0, add_zero] at h0
  have h1 := hform.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add (M.differentiableAt_g hxM) (hδ.differentiableAt (by norm_num)),
    doubleCoframe_firstJet hA hB hθ hψ hA0 hB0 hdA0 hdB0, add_zero] at h1
  exact ⟨h0, h1⟩

include hA hB hθ hψ hA0 hB0 hdA0 hdB0 hxM hform in
theorem doubleCoframe_metric_secondJet (U V W Z : E) :
    secondMetricJetDifference M N x U V W Z =
      -(fderiv ℝ (fderiv ℝ A) x U V) * θ x W * θ x Z -
        (fderiv ℝ (fderiv ℝ B) x U V) * ψ x W * ψ x Z := by
  have hδ := doubleCoframe_contDiffAt hA hB hθ hψ
  have hM2 : ContDiffAt ℝ 2 M.g x :=
    (M.contDiffAt_g hxM).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have he := (hform.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have h := congrArg (fun T => T U V) he
  rw [secondJet_add hM2 hδ U V,
    doubleCoframe_secondJet hA hB hθ hψ hA0 hB0 hdA0 hdB0 U V] at h
  unfold secondMetricJetDifference
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    coframeSquare_apply, smul_eq_mul]
  ring

include hA hB hθ hψ hA0 hB0 hdA0 hdB0 hxM hform in
theorem doubleCoframe_Rm_screen (hxN : x ∈ N.U) (k ei ej : E)
    (hθi : θ x ei = 0) (hθj : θ x ej = 0)
    (hψi : ψ x ei = 0) (hψj : ψ x ej = 0) :
    N.Rm x ej k k ei - M.Rm x ej k k ei =
      (1 / 2 : ℝ) * ((fderiv ℝ (fderiv ℝ A) x ej ei) * (θ x k) ^ 2 +
        (fderiv ℝ (fderiv ℝ B) x ej ei) * (ψ x k) ^ 2) := by
  have hfirst := doubleCoframe_metric_firstJet hA hB hθ hψ hA0 hB0 hdA0 hdB0 hxM hform
  have hR := Rm_sub_of_firstJet hxM hxN hfirst.1 hfirst.2 ej k k ei
  have hH (U V W Z : E) :=
    doubleCoframe_metric_secondJet hA hB hθ hψ hA0 hB0 hdA0 hdB0 hxM hform U V W Z
  rw [hH, hH, hH, hH] at hR
  simp only [hθi, hθj, hψi, hψj, mul_zero, zero_mul] at hR
  convert hR using 1 <;> ring

end LorentzMetric
end SingularityLab.Geometry
