import SingularityLab.Geometry.LeviCivita

/-!
# SG-02 A: Riemann and Ricci curvature of the Levi-Civita connection

**Frozen convention** (`SG02_MATH_CONTRACT.md` §A):

  `R(X,Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z`,     `Ric(Y,Z) = tr (X ↦ R(X,Y)Z)`.

`riem x u v w` is the pointwise tensor
`DΓ x u v w − DΓ x v u w + Γ x u (Γ x v w) − Γ x v (Γ x u w)` built from the constructed
Christoffel map; `riem_eq_nabla` proves that it **is** the frozen operator on vector fields
(`∇_X Z = DZ(X) + Γ(X,Z)`, `[X,Y]` = Mathlib's `VectorField.lieBracket`).  `ricci` is the trace of
`u ↦ riem x u v w` (Mathlib's `LinearMap.trace`), i.e. the same `R`, not an independent function.

Proved symmetries: antisymmetry in the first pair (`riem_antisymm`), first Bianchi identity
(`bianchi`), metric antisymmetry `g(R(u,v)w,z) = −g(w,R(u,v)z)` (`Rm_antisymm₃₄`, obtained by
differentiating metric compatibility and using symmetry of the second derivative of `g`), and the
pair symmetry `Rm(u,v,w,z) = Rm(w,z,u,v)` (`Rm_pair`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative along the line `s ↦ x + s • e`. -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h

theorem minSmoothness_two_le_top : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  simp only [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

namespace LorentzMetric

variable [FiniteDimensional ℝ E] (M : LorentzMetric E) {x : E}

/-- Covariant derivative of the vector field `Z` along `X`: `∇_X Z = DZ(X) + Γ(X,Z)`. -/
noncomputable def nabla (X Z : E → E) (x : E) : E := fderiv ℝ Z x (X x) + M.Γ x (X x) (Z x)

/-- Riemann tensor of the Levi-Civita connection (pointwise formula). -/
noncomputable def riem (x u v w : E) : E :=
  fderiv ℝ M.Γ x u v w - fderiv ℝ M.Γ x v u w + M.Γ x u (M.Γ x v w) - M.Γ x v (M.Γ x u w)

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

/-- **The frozen curvature convention.**  For vector fields `X, Y` differentiable at `x` and `Z`
of class `C²` near `x`,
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

theorem riem_antisymm (u v w : E) : M.riem x u v w = -M.riem x v u w := by
  simp only [riem]
  abel

theorem riem_self (u w : E) : M.riem x u u w = 0 := by
  simp only [riem]
  abel

/-- `DΓ` is symmetric in its last two slots (derivative of a torsion-free connection). -/
theorem DΓ_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.Γ x z u v = fderiv ℝ M.Γ x z v u := by
  have h : (fun y => M.Γ y u v) =ᶠ[𝓝 x] (fun y => M.Γ y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.Γ_symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_Γ hx), fderiv_apply₂ (M.differentiableAt_Γ hx)] at h2

/-- **First Bianchi identity.** -/
theorem bianchi (hx : x ∈ M.U) (u v w : E) :
    M.riem x u v w + M.riem x v w u + M.riem x w u v = 0 := by
  simp only [riem]
  rw [M.DΓ_symm hx v w u, M.DΓ_symm hx w v u, M.DΓ_symm hx u w v, M.Γ_symm hx w u,
    M.Γ_symm hx v u, M.Γ_symm hx w v]
  abel

/-- Linearity of `riem` in its first slot, packaged as a linear map. -/
noncomputable def riemOp (x v w : E) : E →ₗ[ℝ] E where
  toFun u := M.riem x u v w
  map_add' u u' := by
    simp only [riem, map_add, _root_.add_apply]
    abel
  map_smul' c u := by
    simp only [riem, map_smul, _root_.smul_apply, RingHom.id_apply, smul_sub, smul_add]

@[simp] theorem riemOp_apply (v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl

/-- **Ricci tensor**: the trace of `u ↦ R(u,v)w` (same curvature `riem`). -/
noncomputable def ricci (x v w : E) : ℝ := LinearMap.trace ℝ E (M.riemOp x v w)

/-- The fully covariant curvature `Rm(u,v,w,z) = g(R(u,v)w, z)`. -/
noncomputable def Rm (x u v w z : E) : ℝ := M.g x (M.riem x u v w) z

/-- Differentiated metric compatibility. -/
theorem compat_deriv (hx : x ∈ M.U) (e a b c : E) :
    fderiv ℝ (fderiv ℝ M.g) x e a b c =
      fderiv ℝ M.g x e (M.Γ x a b) c + M.g x (fderiv ℝ M.Γ x e a b) c +
        (fderiv ℝ M.g x e b (M.Γ x a c) + M.g x b (fderiv ℝ M.Γ x e a c)) := by
  have hg := M.differentiableAt_g hx
  have hg' := (M.contDiffAt_fderiv_g hx).differentiableAt (by simp)
  have hΓ := M.differentiableAt_Γ hx
  -- derivatives along the line `x + s e`
  have dg := hasDerivAt_line hg e
  have dDg := hasDerivAt_line hg' e
  have dΓab := hasDerivAt_line (hΓ.clm_apply (differentiableAt_const a) |>.clm_apply
    (differentiableAt_const b)) e
  have dΓac := hasDerivAt_line (hΓ.clm_apply (differentiableAt_const a) |>.clm_apply
    (differentiableAt_const c)) e
  rw [fderiv_apply₂ hΓ] at dΓab dΓac
  have L1 := ((dDg.clm_apply (hasDerivAt_const (0 : ℝ) a)).clm_apply
    (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have L2 := (dg.clm_apply dΓab).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have L3 := (dg.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply dΓac
  have L := (L1.sub L2).sub L3
  -- the differentiated function vanishes near `0`
  have hzero : (fun s : ℝ => fderiv ℝ M.g (x + s • e) a b c -
      M.g (x + s • e) (M.Γ (x + s • e) a b) c - M.g (x + s • e) b (M.Γ (x + s • e) a c))
        =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • e) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hU : (fun s : ℝ => x + s • e) ⁻¹' M.U ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (by simpa using M.isOpen_U.mem_nhds hx)
    filter_upwards [hU] with s hs
    rw [M.compat hs]
    ring
  have h0 := L.congr_of_eventuallyEq hzero.symm
  have := h0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [zero_smul, add_zero, map_zero, _root_.add_apply] at this
  linarith

/-- **Metric antisymmetry** of the curvature: `g(R(u,v)w,z) + g(w,R(u,v)z) = 0`. -/
theorem g_riem_antisymm (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 := by
  have hsym : fderiv ℝ (fderiv ℝ M.g) x u v w z = fderiv ℝ (fderiv ℝ M.g) x v u w z := by
    rw [(M.contDiffAt_g hx).isSymmSndFDerivAt minSmoothness_two_le_top u v]
  have cduv := M.compat_deriv hx u v w z
  have cdvu := M.compat_deriv hx v u w z
  have c1 := M.compat hx u (M.Γ x v w) z
  have c2 := M.compat hx u w (M.Γ x v z)
  have c3 := M.compat hx v (M.Γ x u w) z
  have c4 := M.compat hx v w (M.Γ x u z)
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linear_combination (-1 : ℝ) * cduv + cdvu + hsym - c1 - c2 + c3 + c4

theorem Rm_antisymm₁₂ (u v w z : E) : M.Rm x u v w z = -M.Rm x v u w z := by
  simp only [Rm, M.riem_antisymm u v w, map_neg, _root_.neg_apply]

theorem Rm_antisymm₃₄ (hx : x ∈ M.U) (u v w z : E) : M.Rm x u v w z = -M.Rm x u v z w := by
  have h := M.g_riem_antisymm hx u v w z
  simp only [Rm]
  rw [M.symm hx w] at h
  linarith

theorem Rm_bianchi (hx : x ∈ M.U) (u v w z : E) :
    M.Rm x u v w z + M.Rm x v w u z + M.Rm x w u v z = 0 := by
  have h := congrArg (fun y => M.g x y z) (M.bianchi hx u v w)
  simp only [map_add, _root_.add_apply, map_zero, _root_.zero_apply] at h
  simpa [Rm] using h

/-- **Pair symmetry** `Rm(u,v,w,z) = Rm(w,z,u,v)`. -/
theorem Rm_pair (hx : x ∈ M.U) (u v w z : E) : M.Rm x u v w z = M.Rm x w z u v := by
  have b1 := M.Rm_bianchi hx u v w z
  have b2 := M.Rm_bianchi hx v w z u
  have b3 := M.Rm_bianchi hx w z u v
  have b4 := M.Rm_bianchi hx z u v w
  have a1 := M.Rm_antisymm₁₂ (x := x)
  have a2 := M.Rm_antisymm₃₄ hx
  linarith [a1 v w u z, a1 w u v z, a1 z v w u, a1 w z v u, a1 z u w v, a1 u w z v,
    a1 u v z w, a1 v z u w, a2 v w z u, a2 w z v u, a2 z v w u, a2 z u w v, a2 u w z v,
    a2 w z u v, a2 u v z w, a2 v z u w, a2 u v w z, a1 u v w z, a2 z u v w, a2 w u v z,
    a1 v u w z, a2 v w u z, a1 z w u v]

end LorentzMetric

end SingularityLab.Geometry
