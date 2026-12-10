import SingularityLab.Geometry.Lorentz

/-!
# SG-02 A: Levi-Civita connection of a coordinate-local Lorentz metric

**Coordinate-local model.**  A `LorentzMetric E` is a smooth (`C^∞`) field of Lorentzian forms
`g x : E →L[ℝ] E →L[ℝ] ℝ` on an open coordinate domain `U` of the model space `E` (for the
space-time case `finrank ℝ E = 4`).  This is the chart-level description of a smooth Lorentz
manifold; the passage to an atlas / chart changes is a separate obligation and is *not* claimed here.
Regularity: `C^∞`, i.e. the smooth version, stronger than the `C²` metric of Hawking–Penrose (1970).

The Christoffel map `Γ x : E →L[ℝ] E →L[ℝ] E` is **constructed from `g`** by the Koszul formula

  `g (Γ x u v) w = ½ (Dg x u v w + Dg x v u w − Dg x w u v)`,   `Dg = fderiv ℝ g`,

inverting the (proved) nondegenerate `g x`.  We prove that it is torsion free (`Γ_symm`), metric
compatible (`compat`), the unique such connection (`Γ_unique`), and smooth (`contDiffAt_Γ`).
The covariant derivative of a vector field `Z` along `X` is `DZ(X) + Γ(X,Z)`.
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `rot3L D u v w = D w u v`, a continuous linear operation on trilinear forms. -/
noncomputable def rot3L : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)
      (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem rot3L_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    rot3L D u v w = D w u v := by
  simp [rot3L]

/-- The Koszul operation: `koszulL D u v w = ½ (D u v w + D v u w − D w u v)`. -/
noncomputable def koszulL :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap - rot3L)

@[simp] theorem koszulL_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    koszulL D u v w = (1 / 2) * (D u v w + D v u w - D w u v) := by
  rfl

/-- Derivative of `y ↦ c y u v` for a bilinear-map valued `c`. -/
theorem hasFDerivAt_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E}
    (hc : HasFDerivAt c c' x) (u : F) (v : G) :
    HasFDerivAt (fun y => c y u v) ((apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u) ∘L c') x := by
  have h := (apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u).hasFDerivAt.comp x hc
  exact h

theorem fderiv_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {x : E} (hc : DifferentiableAt ℝ c x) (u : F) (v : G) (z : E) :
    fderiv ℝ (fun y => c y u v) x z = fderiv ℝ c x z u v := by
  rw [(hasFDerivAt_apply₂ hc.hasFDerivAt u v).fderiv]
  simp

/-- A smooth Lorentz metric on an open coordinate domain `U ⊆ E` (coordinate-local model). -/
structure LorentzMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the coordinate domain -/
  U : Set E
  isOpen_U : IsOpen U
  /-- the metric field -/
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U
  lorentz : ∀ x ∈ U, IsLorentzian (g x)

namespace LorentzMetric

variable (M : LorentzMetric E) {x : E}

theorem symm (hx : x ∈ M.U) (u v : E) : M.g x u v = M.g x v u := (M.lorentz x hx).symm u v

theorem contDiffAt_g (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) M.g x :=
  M.smooth.contDiffAt (M.isOpen_U.mem_nhds hx)

theorem differentiableAt_g (hx : x ∈ M.U) : DifferentiableAt ℝ M.g x :=
  (M.contDiffAt_g hx).differentiableAt (by simp)

theorem contDiffAt_fderiv_g (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ M.g) x :=
  (M.contDiffAt_g hx).fderiv_right (by simp)

/-- The metric derivative is symmetric in its last two slots (derivative of a symmetric field). -/
theorem Dg_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.g x z u v = fderiv ℝ M.g x z v u := by
  have h : (fun y => M.g y u v) =ᶠ[𝓝 x] (fun y => M.g y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_g hx), fderiv_apply₂ (M.differentiableAt_g hx)] at h2

variable [FiniteDimensional ℝ E]

/-- **Christoffel map**, constructed from the metric: `Γ x u v = (g x)⁻¹ (koszul (Dg x) u v)`. -/
noncomputable def Γ (x : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] ℝ) E (M.g x).inverse ∘L koszulL (fderiv ℝ M.g x)

theorem isInvertible (hx : x ∈ M.U) : (M.g x).IsInvertible := (M.lorentz x hx).isInvertible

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

/-- **Uniqueness** of the Levi-Civita connection: any torsion-free, metric compatible bilinear
`C` at `x` equals the constructed `Γ x`. -/
theorem Γ_unique (hx : x ∈ M.U) (C : E →L[ℝ] E →L[ℝ] E) (hCs : ∀ u v, C u v = C v u)
    (hCc : ∀ z v w, fderiv ℝ M.g x z v w = M.g x (C z v) w + M.g x v (C z w)) :
    C = M.Γ x := by
  ext u v
  apply (M.lorentz x hx).injective
  ext w
  rw [M.g_Γ hx, hCc u v w, hCc v u w, hCc w u v, hCs v u, hCs w u, M.symm hx v (C u w),
    M.symm hx u (C v w), M.symm hx u (C w v), hCs w v]
  ring

/-- The Christoffel map is smooth on `U`. -/
theorem contDiffAt_Γ (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) M.Γ x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (M.g y).inverse) x :=
    (M.isInvertible hx).contDiffAt_map_inverse.comp x (M.contDiffAt_g hx)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => compL ℝ E (E →L[ℝ] ℝ) E (M.g y).inverse) x := by
    have hL : ContDiff ℝ (⊤ : ℕ∞) (compL ℝ E (E →L[ℝ] ℝ) E) := ContinuousLinearMap.contDiff _
    exact hL.contDiffAt.comp x h1
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => koszulL (fderiv ℝ M.g y)) x := by
    have hK : ContDiff ℝ (⊤ : ℕ∞) (koszulL (E := E)) := ContinuousLinearMap.contDiff _
    exact hK.contDiffAt.comp x (M.contDiffAt_fderiv_g hx)
  exact h2.clm_comp h3

theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)

end LorentzMetric

end SingularityLab.Geometry
