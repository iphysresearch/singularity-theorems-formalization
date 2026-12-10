import SingularityLab.Geometry.ChartChange

/-!
# SG-10 A: metric trace, Ricci form, Einstein tensor

`traceG x B = tr (g⁻¹ ∘L B)` uses the **actual** inverse of the metric at `x` (available because a
Lorentzian form is invertible, `LorentzMetric.isInvertible`).  It is not a coordinate diagonal sum.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Pullback invariance of the metric trace -/

/-- Precomposition of a covector by a linear map: `preForm L φ = φ ∘L L`. -/
noncomputable def preForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L

@[simp] theorem preForm_apply {L : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) :
    preForm E L φ = φ ∘L L := rfl

theorem preForm_isInvertible {L : E →L[ℝ] E} (hL : L.IsInvertible) :
    (preForm E L).IsInvertible := by
  refine IsInvertible.of_inverse (g := preForm E L.inverse) ?_ ?_
  · ext φ v
    simp [hL.inverse_apply_self]
  · ext φ v
    simp [hL.self_apply_inverse]

theorem pullForm_eq (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    LorentzMetric.ChartMap.pullForm B L = preForm E L ∘L B ∘L L := rfl

theorem pullForm_isInvertible {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible)
    {L : E →L[ℝ] E} (hL : L.IsInvertible) :
    (LorentzMetric.ChartMap.pullForm G L).IsInvertible := by
  rw [pullForm_eq]
  exact (preForm_isInvertible hL).comp (hG.comp hL)

/-- **The inverse of a pulled-back form**, evaluated pointwise. -/
theorem pullForm_inverse_apply {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible)
    {L : E →L[ℝ] E} (hL : L.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    (LorentzMetric.ChartMap.pullForm G L).inverse (LorentzMetric.ChartMap.pullForm B L u) =
      L.inverse (G.inverse (B (L u))) := by
  have hGi := pullForm_isInvertible hG hL
  rw [IsInvertible.inverse_apply_eq hGi]
  ext v
  simp only [LorentzMetric.ChartMap.pullForm_apply]
  rw [hL.self_apply_inverse, hG.self_apply_inverse]

/-- Trace of a conjugate endomorphism `L⁻¹ A L` equals the trace of `A`. -/
theorem trace_conj_inv (A : E →L[ℝ] E) {L : E →L[ℝ] E} (hL : L.IsInvertible) :
    LinearMap.trace ℝ E (((L.inverse ∘L A) ∘L L).toLinearMap) =
      LinearMap.trace ℝ E A.toLinearMap := by
  have h1 : ((((L.inverse ∘L A) ∘L L) : E →L[ℝ] E).toLinearMap : E →ₗ[ℝ] E) =
      (L.inverse ∘L A).toLinearMap ∘ₗ L.toLinearMap := rfl
  rw [h1, LinearMap.trace_comp_comm' (f := L.toLinearMap)
    (g := (L.inverse ∘L A).toLinearMap)]
  congr 1
  ext v
  exact hL.self_apply_inverse (A v)

/-- **Cyclic invariance of the metric trace under simultaneous pullback.** -/
theorem trace_pullForm (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : G.IsInvertible)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {L : E →L[ℝ] E} (hL : L.IsInvertible) :
    LinearMap.trace ℝ E
        (ContinuousLinearMap.toLinearMap
          ((LorentzMetric.ChartMap.pullForm G L).inverse ∘L
            LorentzMetric.ChartMap.pullForm B L)) =
      LinearMap.trace ℝ E (ContinuousLinearMap.toLinearMap (G.inverse ∘L B)) := by
  have hfun : ((LorentzMetric.ChartMap.pullForm G L).inverse ∘L
      LorentzMetric.ChartMap.pullForm B L) = (L.inverse ∘L (G.inverse ∘L B)) ∘L L := by
    ext u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact pullForm_inverse_apply hG hL B u
  rw [hfun]
  exact trace_conj_inv (G.inverse ∘L B) hL


namespace LorentzMetric

variable (M : LorentzMetric E) {x : E}

/-! ### `riem` / `ricci` linearity in the last slot -/

/-- `riem` as a continuous linear map in its **last** slot (from the pointwise formula). -/
noncomputable def riemLast (x u v : E) : E →L[ℝ] E :=
  fderiv ℝ M.Γ x u v - fderiv ℝ M.Γ x v u +
    (M.Γ x u).comp (M.Γ x v) - (M.Γ x v).comp (M.Γ x u)

theorem riem_apply_last (x u v w : E) : M.riem x u v w = M.riemLast x u v w := by
  simp only [riem, riemLast, sub_apply, add_apply, ContinuousLinearMap.comp_apply]

theorem riemOp_add_last (v w w' : E) :
    M.riemOp x v (w + w') = M.riemOp x v w + M.riemOp x v w' := by
  ext u
  simp only [riemOp_apply, LinearMap.add_apply, riem_apply_last, map_add]

theorem riemOp_smul_last (v w : E) (c : ℝ) :
    M.riemOp x v (c • w) = c • M.riemOp x v w := by
  ext u
  simp only [riemOp_apply, LinearMap.smul_apply, riem_apply_last, map_smul]

theorem ricci_add_last (v : E) (w w' : E) :
    M.ricci x v (w + w') = M.ricci x v w + M.ricci x v w' := by
  simp only [ricci, riemOp_add_last, map_add]

theorem ricci_smul_last (v : E) (c : ℝ) (w : E) :
    M.ricci x v (c • w) = c * M.ricci x v w := by
  simp only [ricci, riemOp_smul_last, map_smul, smul_eq_mul]

/-- **Trace of a form against a reference form**: `formTrace G B = tr G⁻¹ ∘ B`.  `G` need only be
invertible; the metric trace is the case `G = g`. -/
noncomputable def formTrace (G B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace (R := ℝ) (M := E) (ContinuousLinearMap.toLinearMap (G.inverse ∘L B))

/-- **Metric trace** of a continuous bilinear form: `tr_g B = tr (g⁻¹ ∘ B)`. -/
noncomputable def traceG (x : E) (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := formTrace (M.g x) B

theorem traceG_add (x : E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    M.traceG x (B + B') = M.traceG x B + M.traceG x B' := by
  simp [traceG, formTrace]

theorem traceG_smul (x : E) (c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    M.traceG x (c • B) = c * M.traceG x B := by
  simp [traceG, formTrace, smul_eq_mul]

theorem traceG_sub (x : E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    M.traceG x (B - B') = M.traceG x B - M.traceG x B' := by
  simp [traceG, formTrace]

theorem traceG_zero (x : E) : M.traceG x 0 = 0 := by
  simp [traceG, formTrace]

/-- `tr_g g = dim E`. -/
theorem traceG_self (hx : x ∈ M.U) :
    M.traceG x (M.g x) = (Module.finrank ℝ E : ℝ) := by
  have h : ((M.g x).inverse ∘L (M.g x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    (M.isInvertible hx).inverse_comp_self
  rw [traceG, formTrace, h]
  simp

/-- In dimension four: `tr_g g = 4`. -/
theorem traceG_self_four (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4) :
    M.traceG x (M.g x) = 4 := by
  rw [M.traceG_self hx, h4]; norm_num

/-! ### `ricci` slotwise linearity and the Ricci bilinear form -/

theorem riem_add_mid (u v v' w : E) :
    M.riem x u (v + v') w = M.riem x u v w + M.riem x u v' w := by
  rw [M.riem_antisymm u (v + v') w, M.riem_antisymm u v w, M.riem_antisymm u v' w]
  have h : M.riem x (v + v') u w = M.riem x v u w + M.riem x v' u w :=
    (M.riemOp x u w).map_add v v'
  rw [h]; abel

theorem riem_smul_mid (u v w : E) (c : ℝ) :
    M.riem x u (c • v) w = c • M.riem x u v w := by
  rw [M.riem_antisymm u (c • v) w, M.riem_antisymm u v w]
  have h : M.riem x (c • v) u w = c • M.riem x v u w := (M.riemOp x u w).map_smul c v
  rw [h, smul_neg]

theorem riemOp_add_mid (v v' w : E) :
    M.riemOp x (v + v') w = M.riemOp x v w + M.riemOp x v' w := by
  ext u
  simp only [riemOp_apply, LinearMap.add_apply]
  exact M.riem_add_mid (x := x) u v v' w

theorem riemOp_smul_mid (v w : E) (c : ℝ) :
    M.riemOp x (c • v) w = c • M.riemOp x v w := by
  ext u
  simp only [riemOp_apply, LinearMap.smul_apply]
  exact M.riem_smul_mid (x := x) u v w c

theorem ricci_add_mid (v v' w : E) :
    M.ricci x (v + v') w = M.ricci x v w + M.ricci x v' w := by
  simp only [ricci, riemOp_add_mid (x := x), map_add]

theorem ricci_smul_mid (v w : E) (c : ℝ) :
    M.ricci x (c • v) w = c * M.ricci x v w := by
  simp only [ricci, riemOp_smul_mid (x := x), map_smul, smul_eq_mul]

/-- `ricci x v ·` as a linear functional. -/
noncomputable def ricciInner (x v : E) : E →ₗ[ℝ] ℝ where
  toFun w := M.ricci x v w
  map_add' := M.ricci_add_last (x := x) v
  map_smul' c w := by simpa using M.ricci_smul_last (x := x) v c w

/-- `ricci x · ·` as a linear map into the dual. -/
noncomputable def ricciOuter (x : E) : E →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun v := LinearMap.toContinuousLinearMap (M.ricciInner x v)
  map_add' v v' := by
    ext w
    show M.ricci x (v + v') w = M.ricci x v w + M.ricci x v' w
    exact M.ricci_add_mid (x := x) v v' w
  map_smul' c v := by
    ext w
    show M.ricci x (c • v) w = c * M.ricci x v w
    exact M.ricci_smul_mid (x := x) v w c

/-- **The Ricci tensor as a continuous bilinear form**, slotwise equal to `M.ricci`.  No free
Ricci and no extra scalar field enters: this is the same trace of the same `riemOp`. -/
noncomputable def ricciForm (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (M.ricciOuter x)

theorem ricciForm_apply (x v w : E) : M.ricciForm x v w = M.ricci x v w := rfl

/-- **Scalar curvature** `Scal = tr_g Ric`. -/
noncomputable def scalarCurvature (x : E) : ℝ := M.traceG x (M.ricciForm x)

/-- **Einstein form** `G = Ric − (Scal/2) g`. -/
noncomputable def einsteinForm (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  M.ricciForm x - (M.scalarCurvature x / 2) • M.g x

@[simp] theorem einsteinForm_apply (x v w : E) :
    M.einsteinForm x v w = M.ricci x v w - (M.scalarCurvature x / 2) * M.g x v w := by
  simp only [einsteinForm, sub_apply, smul_apply, smul_eq_mul, M.ricciForm_apply]

/-- `tr_g (Scal/2 • g) = 2 Scal`. -/
theorem traceG_half_smul_self (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4) (c : ℝ) :
    M.traceG x (c • M.g x) = 4 * c := by
  rw [M.traceG_smul, M.traceG_self_four hx h4]
  ring


theorem pullForm_add (B B' : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    LorentzMetric.ChartMap.pullForm (B + B') L =
      LorentzMetric.ChartMap.pullForm B L + LorentzMetric.ChartMap.pullForm B' L := by
  ext u v
  simp only [LorentzMetric.ChartMap.pullForm_apply, add_apply]

theorem pullForm_sub (B B' : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    LorentzMetric.ChartMap.pullForm (B - B') L =
      LorentzMetric.ChartMap.pullForm B L - LorentzMetric.ChartMap.pullForm B' L := by
  ext u v
  simp only [LorentzMetric.ChartMap.pullForm_apply, sub_apply]

theorem pullForm_smul (c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    LorentzMetric.ChartMap.pullForm (c • B) L = c • LorentzMetric.ChartMap.pullForm B L := by
  ext u v
  simp only [LorentzMetric.ChartMap.pullForm_apply, smul_apply]

/-- **The metric trace does not change under a simultaneous pullback**: computing `tr_g B` through
`g⁻¹B` or through `g'⁻¹B'` (`g' = L*g`, `B' = L*B`) gives the same number. -/
theorem traceG_eq_pullForm (hx : x ∈ M.U) (B : E →L[ℝ] E →L[ℝ] ℝ) {L : E →L[ℝ] E}
    (hL : L.IsInvertible) :
    M.traceG x B = LinearMap.trace ℝ E (ContinuousLinearMap.toLinearMap
      ((LorentzMetric.ChartMap.pullForm (M.g x) L).inverse ∘L
        LorentzMetric.ChartMap.pullForm B L)) := by
  simp only [traceG, formTrace]
  exact (trace_pullForm (M.g x) (M.isInvertible hx) B hL).symm


/-- **General pullback form of the trace**: if the metric at `x` is itself the pullback of an
invertible form `G` by an invertible `L`, and `B` is the pullback of `B'`, then
`tr_g B = tr_G B'`.  This is the chart-covariance statement used for the matter trace and the
scalar curvature. -/
theorem formTrace_pullForm (G B' : E →L[ℝ] E →L[ℝ] ℝ) (hG : G.IsInvertible)
    {L : E →L[ℝ] E} (hL : L.IsInvertible) :
    formTrace (LorentzMetric.ChartMap.pullForm G L) (LorentzMetric.ChartMap.pullForm B' L) =
      formTrace G B' :=
  trace_pullForm G hG B' hL

end LorentzMetric

end SingularityLab.Geometry
