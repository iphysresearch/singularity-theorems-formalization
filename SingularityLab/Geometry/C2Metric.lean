import SingularityLab.Geometry.C2Defs

/-!
# SG-17 A: the Levi-Civita connection of a `C²` Lorentz metric

For an arbitrary `M : LorentzMetricC2 E` (finite-dimensional `E`, open `U`, `g ∈ C²(U)`, Lorentz
signature on `U`) the Christoffel map `M.Γ` built from `g` by the Koszul formula satisfies

* the Koszul characterisation `g_Γ`, torsion freeness `Γ_symm`, metric compatibility `compat`,
  uniqueness among torsion-free compatible bilinear maps `Γ_unique`;
* the regularity budget: `Dg ∈ C¹(U)` (`contDiffOn_fderiv_g`), `x ↦ (g x)⁻¹ ∈ C²(U)`
  (`contDiffOn_inverse_g`, inversion is smooth at invertible maps), hence `Γ ∈ C¹(U)`
  (`contDiffOn_Γ`) and `DΓ ∈ C⁰(U)` (`continuousOn_fderiv_Γ`).

Only the `C²` field `c2` is used; nothing of class `C³`/`C^∞` is invoked for `g`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

theorem symm (hx : x ∈ M.U) (u v : E) : M.g x u v = M.g x v u := (M.lorentz x hx).symm u v

theorem contDiffAt_g (hx : x ∈ M.U) : ContDiffAt ℝ 2 M.g x :=
  M.c2.contDiffAt (M.isOpen_U.mem_nhds hx)

theorem differentiableAt_g (hx : x ∈ M.U) : DifferentiableAt ℝ M.g x :=
  (M.contDiffAt_g hx).differentiableAt (by simp)

/-- `Dg` is `C¹` near every point of `U` (one derivative of a `C²` field). -/
theorem contDiffAt_fderiv_g (hx : x ∈ M.U) : ContDiffAt ℝ 1 (fderiv ℝ M.g) x :=
  (M.contDiffAt_g hx).fderiv_right (by norm_num)

theorem contDiffOn_fderiv_g : ContDiffOn ℝ 1 (fderiv ℝ M.g) M.U :=
  fun _ hx => (M.contDiffAt_fderiv_g hx).contDiffWithinAt

/-- The metric derivative is symmetric in its last two slots. -/
theorem Dg_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.g x z u v = fderiv ℝ M.g x z v u := by
  have h : (fun y => M.g y u v) =ᶠ[𝓝 x] (fun y => M.g y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_g hx), fderiv_apply₂ (M.differentiableAt_g hx)] at h2

variable [FiniteDimensional ℝ E]

theorem isInvertible (hx : x ∈ M.U) : (M.g x).IsInvertible := (M.lorentz x hx).isInvertible

/-- The inverse metric is `C²` near every point of `U`. -/
theorem contDiffAt_inverse_g (hx : x ∈ M.U) :
    ContDiffAt ℝ 2 (fun y => (M.g y).inverse) x :=
  (M.isInvertible hx).contDiffAt_map_inverse.comp x (M.contDiffAt_g hx)

theorem contDiffOn_inverse_g : ContDiffOn ℝ 2 (fun y => (M.g y).inverse) M.U :=
  fun _ hx => (M.contDiffAt_inverse_g hx).contDiffWithinAt

/-- **Koszul characterisation** of the constructed Christoffel map. -/
theorem g_Γ (hx : x ∈ M.U) (u v w : E) :
    M.g x (M.Γ x u v) w =
      (1 / 2) * (fderiv ℝ M.g x u v w + fderiv ℝ M.g x v u w - fderiv ℝ M.g x w u v) := by
  simp only [Γ, coe_comp, Function.comp_apply, compL_apply]
  rw [(M.isInvertible hx).self_apply_inverse, koszulL_apply]

/-- **Torsion free**: `Γ x u v = Γ x v u`. -/
theorem Γ_symm (hx : x ∈ M.U) (u v : E) : M.Γ x u v = M.Γ x v u := by
  apply (M.lorentz x hx).injective
  ext w
  rw [M.g_Γ hx, M.g_Γ hx, M.Dg_symm hx w u v]
  ring

/-- **Metric compatibility**: `Dg x z v w = g(Γ(z,v), w) + g(v, Γ(z,w))`. -/
theorem compat (hx : x ∈ M.U) (z v w : E) :
    fderiv ℝ M.g x z v w = M.g x (M.Γ x z v) w + M.g x v (M.Γ x z w) := by
  rw [M.symm hx v, M.g_Γ hx, M.g_Γ hx, M.Dg_symm hx v z w, M.Dg_symm hx w z v,
    M.Dg_symm hx z w v]
  ring

/-- **Uniqueness**: a torsion-free, metric compatible bilinear `C` at `x` equals `Γ x`. -/
theorem Γ_unique (hx : x ∈ M.U) (C : E →L[ℝ] E →L[ℝ] E) (hCs : ∀ u v, C u v = C v u)
    (hCc : ∀ z v w, fderiv ℝ M.g x z v w = M.g x (C z v) w + M.g x v (C z w)) :
    C = M.Γ x := by
  ext u v
  apply (M.lorentz x hx).injective
  ext w
  rw [M.g_Γ hx, hCc u v w, hCc v u w, hCc w u v, hCs v u, hCs w u, M.symm hx v (C u w),
    M.symm hx u (C v w), M.symm hx u (C w v), hCs w v]
  ring

/-- **The Christoffel map is `C¹`** near every point of `U` (from `g ∈ C²` and the inverse). -/
theorem contDiffAt_Γ (hx : x ∈ M.U) : ContDiffAt ℝ 1 M.Γ x := by
  have h1 : ContDiffAt ℝ 1 (fun y => (M.g y).inverse) x :=
    (M.contDiffAt_inverse_g hx).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y => compL ℝ E (E →L[ℝ] ℝ) E (M.g y).inverse) x := by
    have hL : ContDiff ℝ 1 (compL ℝ E (E →L[ℝ] ℝ) E) := ContinuousLinearMap.contDiff _
    exact hL.contDiffAt.comp x h1
  have h3 : ContDiffAt ℝ 1 (fun y => koszulL (fderiv ℝ M.g y)) x := by
    have hK : ContDiff ℝ 1 (koszulL (E := E)) := ContinuousLinearMap.contDiff _
    exact hK.contDiffAt.comp x (M.contDiffAt_fderiv_g hx)
  exact h2.clm_comp h3

theorem contDiffOn_Γ : ContDiffOn ℝ 1 M.Γ M.U :=
  fun _ hx => (M.contDiffAt_Γ hx).contDiffWithinAt

theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)

theorem continuousAt_Γ (hx : x ∈ M.U) : ContinuousAt M.Γ x :=
  (M.differentiableAt_Γ hx).continuousAt

/-- `DΓ` is continuous at every point of `U`. -/
theorem continuousAt_fderiv_Γ (hx : x ∈ M.U) : ContinuousAt (fderiv ℝ M.Γ) x :=
  (M.contDiffAt_Γ hx).continuousAt_fderiv (by simp)

theorem continuousOn_fderiv_Γ : ContinuousOn (fderiv ℝ M.Γ) M.U :=
  fun _ hx => (M.continuousAt_fderiv_Γ hx).continuousWithinAt

end LorentzMetricC2

end SingularityLab.Geometry
