import SingularityLab.Geometry.LeviCivita

/-!
# SG-17: the `C²` coordinate-local Lorentz metric layer — transparent definitions

`LorentzMetricC2 E` is an **independent** structure.  Its only data are the geometric inputs

* an open coordinate domain `U ⊆ E`,
* a field of bilinear forms `g : E → (E →L[ℝ] E →L[ℝ] ℝ)`,
* the regularity `ContDiffOn ℝ 2 g U` (exactly `C²`; no `C³`/`C^∞`/analyticity),
* the pointwise Lorentz signature on `U`.

Nothing else is a field: the Christoffel map, curvature, their regularity, and the existence and
uniqueness of geodesics are **constructed / proved** in the later SG-17 modules from this `g`.
The model space `E` is an arbitrary finite-dimensional real normed space (no dimension is fixed).

All objects below are built from the same `g` by the same formulas as the frozen smooth layer
(`LorentzMetric` in `Geometry/LeviCivita`, `Geometry/Curvature`, `Geometry/Curve`); only the
generic algebraic helper `koszulL` is shared.  The one-way bridge `LorentzMetric.toC2` (smooth ⇒
`C²`, by `ContDiffOn.of_le`) is defined here; there is no map in the other direction.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C²` Lorentz metric on an open coordinate domain `U ⊆ E` (coordinate-local model).
The only fields are the domain, the metric field, its `C²` regularity and the signature. -/
structure LorentzMetricC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the coordinate domain -/
  U : Set E
  isOpen_U : IsOpen U
  /-- the metric field -/
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  /-- exactly `C²` regularity on `U` -/
  c2 : ContDiffOn ℝ 2 g U
  lorentz : ∀ x ∈ U, IsLorentzian (g x)

namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)

/-- **Christoffel map** constructed from the metric (Koszul formula and the inverse of `g x`):
`Γ x u v = (g x)⁻¹ (koszul (Dg x) u v)`. -/
noncomputable def Γ (x : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] ℝ) E (M.g x).inverse ∘L koszulL (fderiv ℝ M.g x)

/-- Covariant derivative of the vector field `Z` along `X`: `∇_X Z = DZ(X) + Γ(X,Z)`. -/
noncomputable def nabla (X Z : E → E) (x : E) : E := fderiv ℝ Z x (X x) + M.Γ x (X x) (Z x)

/-- Riemann tensor of the constructed connection (frozen convention
`R(X,Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y] Z`), pointwise coordinate formula. -/
noncomputable def riem (x u v w : E) : E :=
  fderiv ℝ M.Γ x u v w - fderiv ℝ M.Γ x v u w + M.Γ x u (M.Γ x v w) - M.Γ x v (M.Γ x u w)

/-- `u ↦ riem x u v w` as an actual linear map. -/
noncomputable def riemOp (x v w : E) : E →ₗ[ℝ] E where
  toFun u := M.riem x u v w
  map_add' u u' := by
    simp only [riem, map_add, _root_.add_apply]
    abel
  map_smul' c u := by
    simp only [riem, map_smul, _root_.smul_apply, RingHom.id_apply, smul_sub, smul_add]

@[simp] theorem riemOp_apply (x v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl

/-- **Ricci tensor** `Ric(v,w) = tr (u ↦ R(u,v)w)` (Mathlib's `LinearMap.trace`). -/
noncomputable def ricci (x v w : E) : ℝ := LinearMap.trace ℝ E (M.riemOp x v w)

/-- Covariant derivative of a vector field `V` along a curve `γ`. -/
noncomputable def covD (γ V : ℝ → E) (t : ℝ) : E := deriv V t + M.Γ (γ t) (deriv γ t) (V t)

/-- **Geodesic** on a nonempty open connected parameter interval `I`: `γ(I) ⊆ U`, the actual
velocity `deriv γ` is a derivative of `γ`, and `(deriv γ)' = −Γ(γ)(γ', γ')` on `I`. -/
structure IsGeodesic (γ : ℝ → E) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  nonempty : I.Nonempty
  mem_U : ∀ t ∈ I, γ t ∈ M.U
  hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t
  hasDerivAt_deriv : ∀ t ∈ I, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t

/-- The actual first-order geodesic spray on `E × E`: `(x, v) ↦ (v, −Γ x v v)`. -/
noncomputable def geodesicField (q : E × E) : E × E := (q.2, -M.Γ q.1 q.2 q.2)

end LorentzMetricC2

/-- **One-way bridge** (smooth ⇒ `C²`): the same domain and the same metric field, with the
`C^∞` regularity lowered to `C²`.  There is no converse map. -/
def LorentzMetric.toC2 (M : LorentzMetric E) : LorentzMetricC2 E where
  U := M.U
  isOpen_U := M.isOpen_U
  g := M.g
  c2 := M.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  lorentz := M.lorentz

end SingularityLab.Geometry
