import SingularityLab.Geometry.Curvature

/-! Pointwise jets of actual metric fields, their constructed connections,
and their actual lower Riemann tensors. No connection/curvature provider is
an input. Domain membership is explicit wherever differentiated identities
or Hessian symmetry are used. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set ContinuousLinearMap
namespace LorentzMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M N : LorentzMetric E} {x : E}

/-- The actual connection is determined by the value and actual first derivative of g. -/
theorem Γ_eq_of_firstJet (h0 : N.g x = M.g x) (h1 : fderiv ℝ N.g x = fderiv ℝ M.g x) :
    N.Γ x = M.Γ x := by
  simp only [Γ, h0, h1]

/-- Isolated actual derivative of Koszul. The last term differentiates the outer g.
The three differentiated compatibility identities already hold on the true open domain. -/
theorem g_fderiv_Γ (M : LorentzMetric E) (hx : x ∈ M.U) (e a b c : E) :
    M.g x (fderiv ℝ M.Γ x e a b) c =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ M.g) x e a b c +
        fderiv ℝ (fderiv ℝ M.g) x e b a c - fderiv ℝ (fderiv ℝ M.g) x e c a b) -
      fderiv ℝ M.g x e (M.Γ x a b) c := by
  have hA := M.compat_deriv hx e a b c
  have hB := M.compat_deriv hx e b a c
  have hC := M.compat_deriv hx e c a b
  rw [M.Γ_symm hx b a, M.DΓ_symm hx e b a] at hB
  rw [M.Γ_symm hx c a, M.DΓ_symm hx e c a,
    M.Γ_symm hx c b, M.DΓ_symm hx e c b] at hC
  rw [M.Dg_symm hx e b (M.Γ x a c), M.symm hx b (fderiv ℝ M.Γ x e a c)] at hA
  linarith

/-- N minus M of the actual second Frechet derivative, not an independent Hessian field. -/
noncomputable def secondMetricJetDifference (M N : LorentzMetric E) (x e a b c : E) : ℝ :=
  fderiv ℝ (fderiv ℝ N.g) x e a b c - fderiv ℝ (fderiv ℝ M.g) x e a b c

theorem secondMetricJetDifference_symm (hxM : x ∈ M.U) (hxN : x ∈ N.U) (e a b c : E) :
    secondMetricJetDifference M N x e a b c = secondMetricJetDifference M N x a e b c := by
  unfold secondMetricJetDifference
  rw [(N.contDiffAt_g hxN).isSymmSndFDerivAt minSmoothness_two_le_top e a,
    (M.contDiffAt_g hxM).isSymmSndFDerivAt minSmoothness_two_le_top e a]

/-- Same actual value/first jet cancels all first-jet terms in DΓ, while retaining the second jet. -/
theorem g_fderiv_Γ_sub_of_firstJet (hxM : x ∈ M.U) (hxN : x ∈ N.U)
    (h0 : N.g x = M.g x) (h1 : fderiv ℝ N.g x = fderiv ℝ M.g x) (e a b c : E) :
    M.g x (fderiv ℝ N.Γ x e a b - fderiv ℝ M.Γ x e a b) c =
      (1 / 2 : ℝ) * (secondMetricJetDifference M N x e a b c +
        secondMetricJetDifference M N x e b a c - secondMetricJetDifference M N x e c a b) := by
  have hN := N.g_fderiv_Γ hxN e a b c
  have hM := M.g_fderiv_Γ hxM e a b c
  have hΓ := Γ_eq_of_firstJet h0 h1
  rw [h0, h1, hΓ] at hN
  simp only [map_sub, _root_.sub_apply]
  unfold secondMetricJetDifference
  linarith

/-- Actual lower-Riemann change at a common point with equal zero and first jets.
Only the real second derivatives remain; Γ equality is never differentiated. -/
theorem Rm_sub_of_firstJet (hxM : x ∈ M.U) (hxN : x ∈ N.U)
    (h0 : N.g x = M.g x) (h1 : fderiv ℝ N.g x = fderiv ℝ M.g x) (u v w z : E) :
    N.Rm x u v w z - M.Rm x u v w z =
      (1 / 2 : ℝ) * (secondMetricJetDifference M N x u w v z -
        secondMetricJetDifference M N x u z v w - secondMetricJetDifference M N x v w u z +
        secondMetricJetDifference M N x v z u w) := by
  have hU := g_fderiv_Γ_sub_of_firstJet hxM hxN h0 h1 u v w z
  have hV := g_fderiv_Γ_sub_of_firstJet hxM hxN h0 h1 v u w z
  have hSymm := secondMetricJetDifference_symm hxM hxN u v w z
  have hΓ := Γ_eq_of_firstJet h0 h1
  simp only [map_sub, _root_.sub_apply] at hU hV
  unfold Rm
  rw [h0]
  simp only [riem, hΓ, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linarith

/-- Equal actual second jets give the same curvature vector, even without equality on a neighborhood. -/
theorem riem_eq_of_secondJet (hxM : x ∈ M.U) (hxN : x ∈ N.U)
    (h0 : N.g x = M.g x) (h1 : fderiv ℝ N.g x = fderiv ℝ M.g x)
    (h2 : fderiv ℝ (fderiv ℝ N.g) x = fderiv ℝ (fderiv ℝ M.g) x) (u v w : E) :
    N.riem x u v w = M.riem x u v w := by
  apply (M.lorentz x hxM).injective
  ext z
  have h := Rm_sub_of_firstJet hxM hxN h0 h1 u v w z
  simp only [secondMetricJetDifference, h2, sub_self, add_zero, sub_zero, mul_zero] at h
  simpa only [Rm, h0] using sub_eq_zero.mp h

/-- Ricci is the ordinary trace of the same actual curvature operator. -/
theorem ricci_eq_of_secondJet (hxM : x ∈ M.U) (hxN : x ∈ N.U)
    (h0 : N.g x = M.g x) (h1 : fderiv ℝ N.g x = fderiv ℝ M.g x)
    (h2 : fderiv ℝ (fderiv ℝ N.g) x = fderiv ℝ (fderiv ℝ M.g) x) (v w : E) :
    N.ricci x v w = M.ricci x v w := by
  have hop : N.riemOp x v w = M.riemOp x v w := by
    ext u
    exact riem_eq_of_secondJet hxM hxN h0 h1 h2 u v w
  exact congrArg (LinearMap.trace ℝ E) hop

end LorentzMetric
end SingularityLab.Geometry
