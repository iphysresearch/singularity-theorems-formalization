import SingularityLab.Geometry.ScalarSmulJets

/-! Actual jets of a quadratic transverse factor with variable coefficient.
The coefficient and its derivatives are not frozen by definition: its derivative
terms disappear at the common zero of the two actual linear coordinates. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_product_fderiv (l m : E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fun y => l y * m y) x = l x • m + m x • l := by
  rw [fderiv_fun_mul l.differentiableAt m.differentiableAt, l.fderiv, m.fderiv]

theorem linear_product_secondJet (l m : E →L[ℝ] ℝ) (x U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => l y * m y)) x U V = l U * m V + m U * l V := by
  have he : fderiv ℝ (fun y => l y * m y) = fun y => l y • m + m y • l :=
    funext (linear_product_fderiv l m)
  have hd : HasFDerivAt (fun y => l y • m + m y • l) (l.smulRight m + m.smulRight l) x :=
    (l.hasFDerivAt.smul_const m).add (m.hasFDerivAt.smul_const l)
  rw [he, hd.fderiv]
  simp

theorem weighted_linear_product_firstJet {C : E → ℝ} {x : E}
    (hC : DifferentiableAt ℝ C x) (l m : E →L[ℝ] ℝ) (hl : l x = 0) (hm : m x = 0) :
    fderiv ℝ (fun y => C y * l y * m y) x = 0 := by
  have he : (fun y => C y * l y * m y) = fun y => (l y * m y) • C y := by
    funext y
    simp only [smul_eq_mul]
    ring
  rw [he]
  exact smul_product_firstJet_zero (l.differentiableAt.mul m.differentiableAt) hC
    (by simp [hl, hm]) (by simp [linear_product_fderiv, hl, hm])

theorem weighted_linear_product_secondJet {C : E → ℝ} {x : E}
    (hC : ContDiffAt ℝ 2 C x) (l m : E →L[ℝ] ℝ) (hl : l x = 0) (hm : m x = 0) (U V : E) :
    fderiv ℝ (fderiv ℝ (fun y => C y * l y * m y)) x U V =
      C x * (l U * m V + m U * l V) := by
  have he : (fun y => C y * l y * m y) = fun y => (l y * m y) • C y := by
    funext y
    simp only [smul_eq_mul]
    ring
  rw [he, smul_product_secondJet_zero (l.contDiff.contDiffAt.mul m.contDiff.contDiffAt) hC
    (by simp [hl, hm]) (by simp [linear_product_fderiv, hl, hm]), linear_product_secondJet]
  simp only [smul_eq_mul]
  ring

end SingularityLab.Geometry
