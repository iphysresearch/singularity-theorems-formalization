import SingularityLab.Geometry.C2Metric

/-!
# SG-17 B: curvature of the `C²` Levi-Civita connection is continuous

For `M : LorentzMetricC2 E`, the Riemann tensor `M.riem` (built from the constructed `Γ` and its
derivative `DΓ`) is the frozen operator
`∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z` (`riem_eq_nabla`, for `X, Y` differentiable and `Z` of class
`C²` at the point; only `Γ ∈ C¹` is used), and `M.ricci` is the `LinearMap.trace` of the same
`u ↦ R(u,v)w` (`ricci_eq_trace`).

Regularity output: `(x,u,v,w) ↦ R_x(u,v)w` is jointly continuous on `U × E³`
(`continuousOn_riem`) and `(x,v,w) ↦ Ric_x(v,w)` on `U × E²` (`continuousOn_ricci`; the trace is
expanded in a basis only for this proof, `ricci_eq_sum_basis`).  No differentiability of the
curvature is claimed (it fails in general, see `StrictC2.not_differentiableAt_ricci_line`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-- Derivative of `∇_Y Z` in direction `a`. -/
theorem fderiv_nabla {Y Z : E → E} (hx : x ∈ M.U) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x) (a : E) :
    fderiv ℝ (M.nabla Y Z) x a =
      fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a) +
        fderiv ℝ M.Γ x a (Y x) (Z x) + M.Γ x (fderiv ℝ Y x a) (Z x) +
          M.Γ x (Y x) (fderiv ℝ Z x a) := by
  have h1 := hZ'.hasFDerivAt.clm_apply hY.hasFDerivAt
  have h2 := ((M.differentiableAt_Γ hx).hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply
    hZ.hasFDerivAt
  have h3 := h1.add h2
  have h4 : fderiv ℝ (M.nabla Y Z) x = _ := h3.fderiv
  rw [h4]
  simp only [_root_.add_apply, coe_comp, Function.comp_apply, flip_apply]
  abel

/-- **The frozen curvature convention** for the `C²` layer: for vector fields `X, Y`
differentiable at `x` and `Z` of class `C²` at `x`,
`∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z = riem x (X x) (Y x) (Z x)`. -/
theorem riem_eq_nabla {X Y Z : E → E} (hx : x ∈ M.U) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x) :
    M.nabla X (M.nabla Y Z) x - M.nabla Y (M.nabla X Z) x -
        M.nabla (VectorField.lieBracket ℝ X Y) Z x =
      M.riem x (X x) (Y x) (Z x) := by
  have hZd : DifferentiableAt ℝ Z x := hZ.differentiableAt (by simp)
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym : fderiv ℝ (fderiv ℝ Z) x (X x) (Y x) = fderiv ℝ (fderiv ℝ Z) x (Y x) (X x) :=
    hZ.isSymmSndFDerivAt (by simp) (X x) (Y x)
  simp only [nabla]
  rw [M.fderiv_nabla hx hY hZd hZ', M.fderiv_nabla hx hX hZd hZ', VectorField.lieBracket, hsym]
  simp only [riem, map_add, map_sub, _root_.sub_apply]
  abel

/-- The Ricci tensor is the trace of the actual linear map `u ↦ R(u,v)w`. -/
theorem ricci_eq_trace (x v w : E) : M.ricci x v w = LinearMap.trace ℝ E (M.riemOp x v w) := rfl

/-- **Joint continuity of the Riemann tensor** on `U × E × E × E`. -/
theorem continuousOn_riem :
    ContinuousOn (fun p : E × E × E × E => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ univ) := by
  rintro p ⟨hp, -⟩
  apply ContinuousAt.continuousWithinAt
  have hD : ContinuousAt (fun p : E × E × E × E => fderiv ℝ M.Γ p.1) p :=
    (M.continuousAt_fderiv_Γ hp).comp continuousAt_fst
  have hG : ContinuousAt (fun p : E × E × E × E => M.Γ p.1) p :=
    (M.continuousAt_Γ hp).comp continuousAt_fst
  have hu : ContinuousAt (fun p : E × E × E × E => p.2.1) p := continuousAt_snd.fst
  have hv : ContinuousAt (fun p : E × E × E × E => p.2.2.1) p := continuousAt_snd.snd.fst
  have hw : ContinuousAt (fun p : E × E × E × E => p.2.2.2) p := continuousAt_snd.snd.snd
  simp only [riem]
  exact ((((hD.clm_apply hu).clm_apply hv).clm_apply hw).sub
    (((hD.clm_apply hv).clm_apply hu).clm_apply hw)).add
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hv).clm_apply hw)) |>.sub
      ((hG.clm_apply hv).clm_apply ((hG.clm_apply hu).clm_apply hw))

/-- The trace expanded in the basis `Module.finBasis` (used only for continuity). -/
theorem ricci_eq_sum_basis (x v w : E) :
    M.ricci x v w = ∑ i, (Module.finBasis ℝ E).coord i (M.riem x (Module.finBasis ℝ E i) v w) := by
  rw [ricci, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E)]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

/-- **Joint continuity of the Ricci tensor** on `U × E × E`. -/
theorem continuousOn_ricci :
    ContinuousOn (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) (M.U ×ˢ univ) := by
  have e : (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) = fun p =>
      ∑ i, (Module.finBasis ℝ E).coord i (M.riem p.1 (Module.finBasis ℝ E i) p.2.1 p.2.2) :=
    funext fun p => M.ricci_eq_sum_basis p.1 p.2.1 p.2.2
  rw [e]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : Continuous ((Module.finBasis ℝ E).coord i) :=
    LinearMap.continuous_of_finiteDimensional _
  have hr : ContinuousOn (fun p : E × E × E => M.riem p.1 (Module.finBasis ℝ E i) p.2.1 p.2.2)
      (M.U ×ˢ univ) := by
    have hm : MapsTo (fun p : E × E × E => (p.1, Module.finBasis ℝ E i, p.2.1, p.2.2))
        (M.U ×ˢ univ) (M.U ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
    have hcm : Continuous (fun p : E × E × E => (p.1, Module.finBasis ℝ E i, p.2.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))
    exact (M.continuousOn_riem.comp hcm.continuousOn hm).congr fun p _ => rfl
  exact hc.comp_continuousOn hr

end LorentzMetricC2

end SingularityLab.Geometry
