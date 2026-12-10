import SingularityLab.Geometry.C2ExampleDefs
import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic

/-!
# SG-17 E: the strict `C²` control `g = −dt² + (1+|t|³)² dx² + dy² + dz²`

All statements concern the objects **constructed by the general `C²` layer** from the single
metric field `StrictC2.g` (packaged as `StrictC2.metric : LorentzMetricC2 E4`):

* regularity: `g ∈ C²` (`contDiff_g`, in `C2ExampleDefs`) but `g` is **not** `C³` at `0`, i.e. on no
  neighbourhood of the origin (`not_contDiffAt_three_g`, `not_contDiffOn_three_g`); the proof reads
  off `g(t e₀)(e₁,e₁) = 1 + 2|t|³ + t⁶`, so it is a statement about `g` itself;
* the constructed `Γ` equals the explicit candidate (`Γ_eq`):
  `Γ⁰₁₁ = a a'`, `Γ¹₀₁ = Γ¹₁₀ = a'/a`, all other components `0` (`Γ_coord`); it is nontrivial
  (`Γ_nontrivial`); its derivative is `DGam` (`fderiv_Γ_apply`);
* `γ(s) = s e₀` is a unit timelike affine geodesic of the new predicate across `0`
  (`gam_isGeodesic`, also on `ℝ`), and by the general uniqueness every geodesic with the same
  data at `0` coincides with it (`eqOn_gam`);
* the actual Ricci tensor (trace of the actual Riemann operator) gives
  `Ric_{t e₀}(e₀,e₀) = −a''/a = −6|t|/(1+|t|³)` (`ricci_e0`, `ricci_line`), which is continuous
  (`continuous_ricci_line`) but **not differentiable at `0`** (`not_differentiableAt_ricci_line`).

This is an interface / regularity control for the general theory; it is not a Hawking–Penrose
premise package and no `H`, `Old` or `New` statement is made about it.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace StrictC2

open ContinuousLinearMap Filter Topology Set

theorem metric_g : metric.g = g ∧ metric.U = univ := ⟨rfl, rfl⟩

/-! ### `g` is not `C³` near the origin -/

theorem g_line_e1 (t : ℝ) : g (t • ev 0) (ev 1) (ev 1) = 1 + 2 * |t| ^ 3 + t ^ 6 := by
  have h6 : |t| ^ 6 = t ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [g_apply]
  simp [ev, a]
  rw [← h6]
  ring

/-- **`g` is not `C³` at the origin** (hence on no neighbourhood of it). -/
theorem not_contDiffAt_three_g : ¬ ContDiffAt ℝ 3 g 0 := by
  intro h
  have hL : ContDiff ℝ 3 (fun t : ℝ => t • ev 0) := contDiff_id.smul contDiff_const
  have h0 : ContDiffAt ℝ 3 g ((fun t : ℝ => t • ev 0) 0) := by simpa using h
  have hc := h0.comp (0 : ℝ) hL.contDiffAt
  have hF : ContDiffAt ℝ 3 (fun t : ℝ => g (t • ev 0) (ev 1) (ev 1)) 0 :=
    (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hcube : ContDiffAt ℝ 3 (fun t : ℝ => |t| ^ 3) 0 := by
    have h1 := ((hF.sub (contDiffAt_const (c := (1 : ℝ)))).sub
      ((contDiff_id.pow 6).contDiffAt)).const_smul (1 / 2 : ℝ)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, id]
    rw [g_line_e1 t]
    ring
  exact not_contDiffAt_absCube hcube

theorem not_contDiffOn_three_g : ∀ V ∈ 𝓝 (0 : E4), ¬ ContDiffOn ℝ 3 g V :=
  fun _ hV hC => not_contDiffAt_three_g (hC.contDiffAt hV)

/-! ### Scalar derivatives -/

theorem hasDerivAt_a (t : ℝ) : HasDerivAt a (3 * t * |t|) t := by
  show HasDerivAt (fun s : ℝ => 1 + |s| ^ 3) _ t
  exact (hasDerivAt_absCube t).const_add 1

theorem hasDerivAt_da (t : ℝ) : HasDerivAt da (6 * |t|) t := by
  have e : da = fun s => 3 * (s * |s|) := funext fun s => by unfold da; ring
  rw [e]
  exact ((hasDerivAt_mulAbs t).const_mul 3).congr_deriv (by ring)

/-! ### The metric derivative and the constructed Christoffel map -/

theorem hasFDerivAt_g (x : E4) :
    HasFDerivAt g (((2 * a (x 0) * da (x 0)) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => ℝ) 0).smulRight (cf 1 1)) x := by
  have hφ : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 0) * da (x 0)) (x 0) :=
    ((hasDerivAt_a (x 0)).pow 2).congr_deriv (by unfold da; ring)
  have hc := hφ.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 x)
  have h := (((hasFDerivAt_const (-cf 0 0) x).add (hc.smul_const (cf 1 1))).add
    (hasFDerivAt_const (cf 2 2) x)).add (hasFDerivAt_const (cf 3 3) x)
  exact (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

theorem fderiv_g_apply (x z u v : E4) :
    fderiv ℝ g x z u v = z 0 * (2 * a (x 0) * da (x 0)) * (u 1 * v 1) := by
  rw [(hasFDerivAt_g x).fderiv]
  simp only [smulRight_apply, smul_apply, proj_apply, cf_apply, smul_eq_mul]
  ring

/-- **The constructed Christoffel map** of the strict `C²` metric, all components. -/
theorem Γ_eq (x u v : E4) : metric.Γ x u v = Gam x u v := by
  apply (isLorentzian_g x).injective
  ext w
  have h : g x (metric.Γ x u v) w =
      (1 / 2) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) :=
    metric.g_Γ (mem_univ x) u v w
  rw [h, fderiv_g_apply, fderiv_g_apply, fderiv_g_apply, g_apply]
  have ha := (a_pos (x 0)).ne'
  simp only [Gam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- Coordinate readings: `Γ⁰₁₁ = a a'`, `Γ¹₀₁ = Γ¹₁₀ = a'/a`, all other `Γ(eᵢ,eⱼ) = 0`. -/
theorem Γ_coord (x : E4) :
    metric.Γ x (ev 1) (ev 1) = (a (x 0) * da (x 0)) • ev 0 ∧
      metric.Γ x (ev 0) (ev 1) = (da (x 0) / a (x 0)) • ev 1 ∧
      metric.Γ x (ev 1) (ev 0) = (da (x 0) / a (x 0)) • ev 1 ∧
      ∀ i j : Fin 4, ¬(i = 1 ∧ j = 1) → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) →
        metric.Γ x (ev i) (ev j) = 0 := by
  refine ⟨?_, ?_, ?_, fun i j h1 h2 h3 => ?_⟩
  · rw [Γ_eq]; ext k; fin_cases k <;> simp [Gam, ev]
  · rw [Γ_eq]; ext k; fin_cases k <;> simp [Gam, ev]
  · rw [Γ_eq]; ext k; fin_cases k <;> simp [Gam, ev]
  · rw [Γ_eq]; ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Gam, ev]

/-- The constructed connection is **nontrivial**: at `x = e₀` (`t = 1`), `Γ(e₁,e₁) = 6 e₀`. -/
theorem Γ_nontrivial :
    metric.Γ (ev 0) (ev 1) (ev 1) = (6 : ℝ) • ev 0 ∧ metric.Γ (ev 0) ≠ 0 := by
  have h6 : metric.Γ (ev 0) (ev 1) (ev 1) = (6 : ℝ) • ev 0 := by
    rw [Γ_eq]; ext k; fin_cases k <;> norm_num [Gam, ev, a, da]
  refine ⟨h6, fun h => ?_⟩
  have := congrArg (fun L : E4 →L[ℝ] E4 →L[ℝ] E4 => L (ev 1) (ev 1) 0) h
  simp only [h6, zero_apply] at this
  simp [ev] at this

/-! ### The derivative of the constructed Christoffel map -/

theorem hasDerivAt_line_E4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F}
    {x : E4} (hf : DifferentiableAt ℝ f x) (e : E4) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem hasDerivAt_Gam_line (x d u v : E4) :
    HasDerivAt (fun s : ℝ => Gam (x + s • d) u v) (DGam x d u v) 0 := by
  have hA : HasDerivAt (fun s : ℝ => x 0 + s * d 0) (d 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d 0)).const_add (x 0)
  have ha : HasDerivAt (fun s : ℝ => a (x 0 + s * d 0)) (da (x 0) * d 0) 0 := by
    have h := (hasDerivAt_a (x 0 + 0 * d 0)).comp 0 hA
    exact h.congr_deriv (by simp [da])
  have hda : HasDerivAt (fun s : ℝ => da (x 0 + s * d 0)) (dda (x 0) * d 0) 0 := by
    have h := (hasDerivAt_da (x 0 + 0 * d 0)).comp 0 hA
    exact h.congr_deriv (by simp [dda])
  have hpos : a (x 0 + 0 * d 0) ≠ 0 := (a_pos _).ne'
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · show HasDerivAt (fun s : ℝ => Gam (x + s • d) u v 0) (DGam x d u v 0) 0
    simp only [Gam, DGam, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((ha.mul hda).mul_const (u 1 * v 1)).congr_deriv (by ring)
  · show HasDerivAt (fun s : ℝ => Gam (x + s • d) u v 1) (DGam x d u v 1) 0
    simp only [Gam, DGam, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hq := (hda.div ha (by simpa using hpos)).mul_const (u 0 * v 1 + u 1 * v 0)
    refine hq.congr_deriv ?_
    have hx : a (x 0) ≠ 0 := (a_pos _).ne'
    simp only [zero_mul, add_zero]
    field_simp
  · show HasDerivAt (fun s : ℝ => Gam (x + s • d) u v 2) (DGam x d u v 2) 0
    simp only [Gam, DGam]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => Gam (x + s • d) u v 3) (DGam x d u v 3) 0
    simp only [Gam, DGam]; exact hasDerivAt_const _ _

/-- **Derivative of the constructed Christoffel map.** -/
theorem fderiv_Γ_apply (x d u v : E4) : fderiv ℝ metric.Γ x d u v = DGam x d u v := by
  have hΓ := metric.differentiableAt_Γ (mem_univ x)
  rw [← fderiv_apply₂ hΓ u v d]
  have hd : DifferentiableAt ℝ (fun y => metric.Γ y u v) x :=
    (hΓ.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have e : (fun y => metric.Γ y u v) = fun y => Gam y u v := funext fun y => Γ_eq y u v
  rw [e] at hd ⊢
  exact (hasDerivAt_line_E4 hd d).unique (hasDerivAt_Gam_line x d u v)

/-! ### The control geodesic `γ(s) = s e₀` -/

theorem hasDerivAt_gam (t : ℝ) : HasDerivAt gam (ev 0) t := by
  show HasDerivAt (fun s : ℝ => s • ev 0) (ev 0) t
  simpa using (hasDerivAt_id t).smul_const (ev 0)

theorem deriv_gam : deriv gam = fun _ => ev 0 := funext fun t => (hasDerivAt_gam t).deriv

theorem Gam_e0_e0 (x : E4) : Gam x (ev 0) (ev 0) = 0 := by
  ext k; fin_cases k <;> simp [Gam, ev]

theorem gam_isGeodesic_univ : metric.IsGeodesic gam univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _, fun t _ => ?_,
    fun t _ => ?_⟩
  · rw [deriv_gam]; exact hasDerivAt_gam t
  · rw [deriv_gam, Γ_eq, Gam_e0_e0, neg_zero]
    exact hasDerivAt_const t (ev 0)

/-- **The control geodesic**: `γ(s) = s e₀` is an affine geodesic of the new predicate on
`(−1, 1) ∋ 0`, with `γ(0) = 0`, `γ' = e₀`, and unit timelike `g(γ',γ') = −1`. -/
theorem gam_isGeodesic :
    metric.IsGeodesic gam (Ioo (-1) 1) ∧ (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ gam 0 = 0 ∧
      (∀ s, deriv gam s = ev 0) ∧
      ∀ s, metric.g (gam s) (deriv gam s) (deriv gam s) = -1 := by
  have h := gam_isGeodesic_univ
  refine ⟨⟨isOpen_Ioo, isPreconnected_Ioo, ⟨0, by norm_num, by norm_num⟩,
    fun _ _ => mem_univ _, fun t _ => h.hasDerivAt t (mem_univ t),
    fun t _ => h.hasDerivAt_deriv t (mem_univ t)⟩, ⟨by norm_num, by norm_num⟩,
    by simp [gam], fun s => by rw [deriv_gam], fun s => ?_⟩
  show g (gam s) (deriv gam s) (deriv gam s) = -1
  rw [deriv_gam, g_apply]
  simp [ev]

/-- By the general uniqueness theorem, every geodesic with data `(0, e₀)` at `0` is `γ`. -/
theorem eqOn_gam (γ : ℝ → E4) (I : Set ℝ) (h : metric.IsGeodesic γ I) (h0 : (0 : ℝ) ∈ I)
    (hx : γ 0 = 0) (hv : deriv γ 0 = ev 0) : EqOn γ gam I := by
  have := (h.eqOn gam_isGeodesic_univ h0 (mem_univ 0) (by simp [hx, gam])
    (by simp [hv, deriv_gam])).1
  exact fun t ht => this ⟨ht, mem_univ t⟩

/-! ### The actual Ricci tensor: continuous but not `C¹` -/

/-- `Ric_x(e₀,e₀) = −a''/a`, computed from the trace of the actual Riemann operator. -/
theorem ricci_e0 (x : E4) : metric.ricci x (ev 0) (ev 0) = -(dda (x 0) / a (x 0)) := by
  rw [LorentzMetricC2.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetricC2.riemOp_apply, LorentzMetricC2.riem,
    fderiv_Γ_apply, Γ_eq]
  have ha := (a_pos (x 0)).ne'
  simp [Gam, DGam, ev]
  field_simp
  ring

/-- **`Ric_{t e₀}(e₀,e₀) = −6|t|/(1+|t|³)`**. -/
theorem ricci_line (t : ℝ) :
    metric.ricci (t • ev 0) (ev 0) (ev 0) = -(6 * |t|) / (1 + |t| ^ 3) := by
  rw [ricci_e0]
  simp [ev, dda, a, neg_div]

theorem ricci_line_fun :
    (fun t : ℝ => metric.ricci (t • ev 0) (ev 0) (ev 0)) = fun t => -(6 * |t|) / (1 + |t| ^ 3) :=
  funext ricci_line

theorem continuous_ricci_line :
    Continuous fun t : ℝ => metric.ricci (t • ev 0) (ev 0) (ev 0) := by
  rw [ricci_line_fun]
  exact ((continuous_const.mul continuous_abs).neg).div
    (continuous_const.add (continuous_abs.pow 3)) fun t => (a_pos t).ne'

/-- **Negative control**: the actual `Ric₀₀` along `t e₀` is not differentiable at `0`. -/
theorem not_differentiableAt_ricci_line :
    ¬ DifferentiableAt ℝ (fun t : ℝ => metric.ricci (t • ev 0) (ev 0) (ev 0)) 0 := by
  rw [ricci_line_fun]
  intro h
  have hq : DifferentiableAt ℝ (fun t : ℝ => 1 + |t| ^ 3) 0 := (hasDerivAt_a 0).differentiableAt
  have h2 := (h.mul hq).const_mul (-1 / 6 : ℝ)
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have hp : (1 + |t| ^ 3) ≠ 0 := (a_pos t).ne'
    simp only [Pi.mul_apply]
    field_simp
  exact not_differentiableAt_abs_zero habs

end StrictC2

end SingularityLab.Geometry
