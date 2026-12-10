import SingularityLab.Geometry.PlaneWaveMetric

/-!
# SG-07 B: the constructed Levi-Civita connection and curvature of the plane wave

Everything is computed for the **constructed** objects `(metric q hq).Γ` (Koszul formula of
`LeviCivita.lean`), `riem` and `ricci` (`Curvature.lean`); nothing is postulated.

* `fderiv_g`: the actual metric derivative `Dg_z(w) = −dH_z(w) du²`, with
  `dH_z(w) = H_u wᵘ + H_x wˣ + H_y wʸ` and `H_u = q′(u)(x²+y²)/2`, `H_x = q(u)x`, `H_y = q(u)y`
  (`fderiv_H`).
* `Γ_eq`: from the Koszul characterisation `LorentzMetric.g_Γ`, paired with the coordinate
  vectors, the only non-zero Christoffel components are
  `Γᵛ_uu = H_u/2`, `Γᵛ_ui = Γᵛ_iu = H_i/2`, `Γⁱ_uu = H_i/2` (`i = x, y`); in particular
  `Γᵘ = 0` (`Γ_apply_zero`), `Γ(A, ∂_v) = 0` (`Γ_ev_one`) and `Γ = 0` on the axis `x = y = 0`
  (`Γ_axis`).
* `fderiv_Γ_apply`: the derivative of the constructed `Γ`, computed along coordinate lines.
* `riem_eq`: closed form `R(a,b)c = ½ q(u) [ (cˣ(aˣbᵘ − aᵘbˣ) + cʸ(aʸbᵘ − aᵘbʸ)) ∂_v
  + cᵘ(aˣbᵘ − aᵘbˣ) ∂_x + cᵘ(aʸbᵘ − aᵘbʸ) ∂_y ]` (the `q′`, `q″` and quadratic `ΓΓ` terms cancel).
* `ricci_eq`: **`Ric_z(V, W) = q(u) Vᵘ Wᵘ`** for all `V, W`, from the actual trace.
* `riem_ev_one`: `R(a, b) ∂_v = 0` for all `a, b` (the parallel null direction has zero tidal
  curvature).
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace PlaneWave

open ContinuousLinearMap Set
open Minkowski (E4 ev)

variable {q : ℝ → ℝ}

/-! ### Partial derivatives of `H` and line derivatives -/

/-- `∂_u H = q′(u)(x² + y²)/2`. -/
noncomputable def Hu (q : ℝ → ℝ) (z : E4) : ℝ := deriv q (z 0) * (z 2 ^ 2 + z 3 ^ 2) / 2
/-- `∂_x H = q(u) x`. -/
noncomputable def Hx (q : ℝ → ℝ) (z : E4) : ℝ := q (z 0) * z 2
/-- `∂_y H = q(u) y`. -/
noncomputable def Hy (q : ℝ → ℝ) (z : E4) : ℝ := q (z 0) * z 3

/-- `dH_z(w) = H_u wᵘ + H_x wˣ + H_y wʸ` (no `∂_v` term). -/
noncomputable def dH (q : ℝ → ℝ) (z w : E4) : ℝ := Hu q z * w 0 + Hx q z * w 2 + Hy q z * w 3

/-- Line derivative of `H_u` in direction `a`. -/
noncomputable def dHu (q : ℝ → ℝ) (z a : E4) : ℝ :=
  deriv (deriv q) (z 0) * a 0 * (z 2 ^ 2 + z 3 ^ 2) / 2 + deriv q (z 0) * (z 2 * a 2 + z 3 * a 3)
/-- Line derivative of `H_x` in direction `a`. -/
noncomputable def dHx (q : ℝ → ℝ) (z a : E4) : ℝ := deriv q (z 0) * a 0 * z 2 + q (z 0) * a 2
/-- Line derivative of `H_y` in direction `a`. -/
noncomputable def dHy (q : ℝ → ℝ) (z a : E4) : ℝ := deriv q (z 0) * a 0 * z 3 + q (z 0) * a 3

theorem differentiable_q (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Differentiable ℝ q :=
  hq.differentiable (by simp)

theorem differentiable_deriv_q (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Differentiable ℝ (deriv q) :=
  (contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp)

theorem line_apply (z a : E4) (s : ℝ) (i : Fin 4) : (z + s • a) i = z i + s * a i := by
  simp

theorem hasDerivAt_affine (c d : ℝ) : HasDerivAt (fun s : ℝ => c + s * d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c

theorem hasDerivAt_comp_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c d : ℝ) :
    HasDerivAt (fun s : ℝ => f (c + s * d)) (deriv f c * d) 0 := by
  have h := (hf (c + 0 * d)).hasDerivAt.comp 0 (hasDerivAt_affine c d)
  rw [zero_mul, add_zero] at h
  exact h

/-- A directional derivative computed along the line `s ↦ z + s • w`. -/
theorem fderiv_eq_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F}
    {z w : E4} {L : F} (hf : DifferentiableAt ℝ f z)
    (h : HasDerivAt (fun s : ℝ => f (z + s • w)) L 0) : fderiv ℝ f z w = L :=
  (hasDerivAt_line hf w).unique h

theorem hasDerivAt_H_line (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z w : E4) :
    HasDerivAt (fun s : ℝ => H q (z + s • w)) (dH q z w) 0 := by
  have e : (fun s : ℝ => H q (z + s • w)) = fun s =>
      q (z 0 + s * w 0) * ((z 2 + s * w 2) ^ 2 + (z 3 + s * w 3) ^ 2) / 2 := by
    funext s; simp only [H, line_apply]
  rw [e]
  have h := ((hasDerivAt_comp_affine (differentiable_q hq) (z 0) (w 0)).mul
    (((hasDerivAt_affine (z 2) (w 2)).pow 2).add ((hasDerivAt_affine (z 3) (w 3)).pow 2))).div_const 2
  refine h.congr_deriv ?_
  simp only [dH, Hu, Hx, Hy, zero_mul, add_zero, Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_Hx_line (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a : E4) :
    HasDerivAt (fun s : ℝ => Hx q (z + s • a)) (dHx q z a) 0 := by
  have e : (fun s : ℝ => Hx q (z + s • a)) = fun s => q (z 0 + s * a 0) * (z 2 + s * a 2) := by
    funext s; simp only [Hx, line_apply]
  rw [e]
  refine ((hasDerivAt_comp_affine (differentiable_q hq) (z 0) (a 0)).mul
    (hasDerivAt_affine (z 2) (a 2))).congr_deriv ?_
  simp only [dHx, zero_mul, add_zero]

theorem hasDerivAt_Hy_line (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a : E4) :
    HasDerivAt (fun s : ℝ => Hy q (z + s • a)) (dHy q z a) 0 := by
  have e : (fun s : ℝ => Hy q (z + s • a)) = fun s => q (z 0 + s * a 0) * (z 3 + s * a 3) := by
    funext s; simp only [Hy, line_apply]
  rw [e]
  refine ((hasDerivAt_comp_affine (differentiable_q hq) (z 0) (a 0)).mul
    (hasDerivAt_affine (z 3) (a 3))).congr_deriv ?_
  simp only [dHy, zero_mul, add_zero]

theorem hasDerivAt_Hu_line (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a : E4) :
    HasDerivAt (fun s : ℝ => Hu q (z + s • a)) (dHu q z a) 0 := by
  have e : (fun s : ℝ => Hu q (z + s • a)) = fun s =>
      deriv q (z 0 + s * a 0) * ((z 2 + s * a 2) ^ 2 + (z 3 + s * a 3) ^ 2) / 2 := by
    funext s; simp only [Hu, line_apply]
  rw [e]
  have h := ((hasDerivAt_comp_affine (differentiable_deriv_q hq) (z 0) (a 0)).mul
    (((hasDerivAt_affine (z 2) (a 2)).pow 2).add ((hasDerivAt_affine (z 3) (a 3)).pow 2))).div_const 2
  refine h.congr_deriv ?_
  simp only [dHu, zero_mul, add_zero, Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

/-- **Derivative of `H`**: `dH_z(w) = H_u wᵘ + H_x wˣ + H_y wʸ`. -/
theorem fderiv_H (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z w : E4) : fderiv ℝ (H q) z w = dH q z w :=
  fderiv_eq_of_line ((contDiff_H hq).differentiable (by simp) z) (hasDerivAt_H_line hq z w)

/-- **The actual metric derivative** `Dg_z(w) = −dH_z(w) du²`. -/
theorem fderiv_g (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z w : E4) :
    fderiv ℝ (g q) z w = -(dH q z w • cf 0 0) := by
  refine fderiv_eq_of_line ((contDiff_g hq).differentiable (by simp) z) ?_
  exact ((hasDerivAt_H_line hq z w).smul_const (cf 0 0)).const_sub g0

theorem fderiv_g_apply (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z w V W : E4) :
    fderiv ℝ (g q) z w V W = -(dH q z w * (V 0 * W 0)) := by
  rw [fderiv_g hq]; rfl

/-! ### The Christoffel map -/

/-- Explicit Christoffel vector `Γ(a,b)` (components `u, v, x, y`). -/
noncomputable def Gam (q : ℝ → ℝ) (z a b : E4) : E4 :=
  ![0, (Hu q z * a 0 * b 0 + Hx q z * (a 0 * b 2 + a 2 * b 0) + Hy q z * (a 0 * b 3 + a 3 * b 0)) / 2,
    Hx q z * a 0 * b 0 / 2, Hy q z * a 0 * b 0 / 2]

theorem g_ev_zero (z X : E4) : g q z X (ev 0) = -H q z * X 0 - X 1 := by simp [g_apply, ev]
theorem g_ev_one (z X : E4) : g q z X (ev 1) = -X 0 := by simp [g_apply, ev]
theorem g_ev_two (z X : E4) : g q z X (ev 2) = X 2 := by simp [g_apply, ev]
theorem g_ev_three (z X : E4) : g q z X (ev 3) = X 3 := by simp [g_apply, ev]

theorem dH_ev_zero (z : E4) : dH q z (ev 0) = Hu q z := by simp [dH, ev]
theorem dH_ev_one (z : E4) : dH q z (ev 1) = 0 := by simp [dH, ev]
theorem dH_ev_two (z : E4) : dH q z (ev 2) = Hx q z := by simp [dH, ev]
theorem dH_ev_three (z : E4) : dH q z (ev 3) = Hy q z := by simp [dH, ev]

/-- Koszul right-hand side of `LorentzMetric.g_Γ` for the plane wave. -/
theorem g_Γ_eq (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b w : E4) :
    g q z ((metric q hq).Γ z a b) w = (1 / 2) * (-(dH q z a * (b 0 * w 0)) -
      dH q z b * (a 0 * w 0) + dH q z w * (a 0 * b 0)) := by
  have h := (metric q hq).g_Γ (mem_univ z) a b w
  rw [metric_g, fderiv_g_apply hq, fderiv_g_apply hq, fderiv_g_apply hq] at h
  rw [h]; ring

/-- `Γᵘ = 0`. -/
theorem Γ_apply_zero (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) : (metric q hq).Γ z a b 0 = 0 := by
  have h := g_Γ_eq hq z a b (ev 1)
  rw [g_ev_one, dH_ev_one] at h
  have e0 : (ev 1 : E4) 0 = 0 := by simp [ev]
  rw [e0] at h
  linarith

theorem Γ_apply_one (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) : (metric q hq).Γ z a b 1 =
    (Hu q z * a 0 * b 0 + Hx q z * (a 0 * b 2 + a 2 * b 0) + Hy q z * (a 0 * b 3 + a 3 * b 0)) / 2 := by
  have h := g_Γ_eq hq z a b (ev 0)
  rw [g_ev_zero, dH_ev_zero, Γ_apply_zero hq] at h
  have e0 : (ev 0 : E4) 0 = 1 := by simp [ev]
  rw [e0] at h
  simp only [dH] at h
  linarith

theorem Γ_apply_two (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) :
    (metric q hq).Γ z a b 2 = Hx q z * a 0 * b 0 / 2 := by
  have h := g_Γ_eq hq z a b (ev 2)
  rw [g_ev_two, dH_ev_two] at h
  have e0 : (ev 2 : E4) 0 = 0 := by simp [ev]
  rw [e0] at h
  linarith

theorem Γ_apply_three (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) :
    (metric q hq).Γ z a b 3 = Hy q z * a 0 * b 0 / 2 := by
  have h := g_Γ_eq hq z a b (ev 3)
  rw [g_ev_three, dH_ev_three] at h
  have e0 : (ev 3 : E4) 0 = 0 := by simp [ev]
  rw [e0] at h
  linarith

/-- **The constructed Christoffel map**, all components. -/
theorem Γ_eq (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) : (metric q hq).Γ z a b = Gam q z a b := by
  ext k
  fin_cases k
  · simp [Gam, Γ_apply_zero hq]
  · simp [Gam, Γ_apply_one hq]
  · simp [Gam, Γ_apply_two hq]
  · simp [Gam, Γ_apply_three hq]

theorem Gam_zero (z a b : E4) : Gam q z a b 0 = 0 := rfl
theorem Gam_one (z a b : E4) : Gam q z a b 1 =
    (Hu q z * a 0 * b 0 + Hx q z * (a 0 * b 2 + a 2 * b 0) + Hy q z * (a 0 * b 3 + a 3 * b 0)) / 2 :=
  rfl
theorem Gam_two (z a b : E4) : Gam q z a b 2 = Hx q z * a 0 * b 0 / 2 := rfl
theorem Gam_three (z a b : E4) : Gam q z a b 3 = Hy q z * a 0 * b 0 / 2 := rfl

/-- `Γ(A, ∂_v) = 0`. -/
theorem Γ_ev_one (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a : E4) : (metric q hq).Γ z a (ev 1) = 0 := by
  rw [Γ_eq hq]; ext k; fin_cases k <;> simp [Gam, ev]

/-- On the axis `x = y = 0` the constructed Christoffel map vanishes. -/
theorem Γ_axis (hq : ContDiff ℝ (⊤ : ℕ∞) q) {z : E4} (h2 : z 2 = 0) (h3 : z 3 = 0) :
    (metric q hq).Γ z = 0 := by
  ext a b k
  rw [Γ_eq hq]
  fin_cases k <;> simp [Gam, Hu, Hx, Hy, h2, h3]

/-! ### Derivative of the constructed Christoffel map -/

/-- Explicit derivative `(∂_a Γ)(b, c)`. -/
noncomputable def DGam (q : ℝ → ℝ) (z a b c : E4) : E4 :=
  ![0, (dHu q z a * b 0 * c 0 + dHx q z a * (b 0 * c 2 + b 2 * c 0) +
      dHy q z a * (b 0 * c 3 + b 3 * c 0)) / 2,
    dHx q z a * b 0 * c 0 / 2, dHy q z a * b 0 * c 0 / 2]

theorem hasDerivAt_Gam_line (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b c : E4) :
    HasDerivAt (fun s : ℝ => Gam q (z + s • a) b c) (DGam q z a b c) 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun s : ℝ => Gam q (z + s • a) b c 0) (DGam q z a b c 0) 0
    simp only [Gam_zero]
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => Gam q (z + s • a) b c 1) (DGam q z a b c 1) 0
    simp only [Gam_one]
    exact (((((hasDerivAt_Hu_line hq z a).mul_const (b 0)).mul_const (c 0)).add
      ((hasDerivAt_Hx_line hq z a).mul_const _)).add
      ((hasDerivAt_Hy_line hq z a).mul_const _)).div_const 2
  · show HasDerivAt (fun s : ℝ => Gam q (z + s • a) b c 2) (DGam q z a b c 2) 0
    simp only [Gam_two]
    exact (((hasDerivAt_Hx_line hq z a).mul_const (b 0)).mul_const (c 0)).div_const 2
  · show HasDerivAt (fun s : ℝ => Gam q (z + s • a) b c 3) (DGam q z a b c 3) 0
    simp only [Gam_three]
    exact (((hasDerivAt_Hy_line hq z a).mul_const (b 0)).mul_const (c 0)).div_const 2

/-- **Derivative of the constructed Christoffel map** `fderiv Γ z a b c = (∂_a Γ)(b, c)`. -/
theorem fderiv_Γ_apply (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b c : E4) :
    fderiv ℝ (metric q hq).Γ z a b c = DGam q z a b c := by
  have hΓ := (metric q hq).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ b c a]
  have hd : DifferentiableAt ℝ (fun y => (metric q hq).Γ y b c) z :=
    (hΓ.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have e : (fun y => (metric q hq).Γ y b c) = fun y => Gam q y b c :=
    funext fun y => Γ_eq hq y b c
  rw [e] at hd ⊢
  exact fderiv_eq_of_line hd (hasDerivAt_Gam_line hq z a b c)

/-! ### Riemann and Ricci tensors -/

/-- Closed form of the curvature `R(a,b)c`. -/
noncomputable def Rf (q : ℝ → ℝ) (z a b c : E4) : E4 :=
  ![0, q (z 0) * (c 2 * (a 2 * b 0 - a 0 * b 2) + c 3 * (a 3 * b 0 - a 0 * b 3)) / 2,
    q (z 0) * c 0 * (a 2 * b 0 - a 0 * b 2) / 2, q (z 0) * c 0 * (a 3 * b 0 - a 0 * b 3) / 2]

/-- **The constructed Riemann tensor** of the plane wave. -/
theorem riem_eq (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b c : E4) :
    (metric q hq).riem z a b c = Rf q z a b c := by
  simp only [LorentzMetric.riem, fderiv_Γ_apply hq, Γ_eq hq]
  ext k
  fin_cases k <;> simp [Gam, DGam, Rf, dHu, dHx, dHy, Hu, Hx, Hy] <;> ring

/-- **`R(a, b) ∂_v = 0`**: zero curvature along the parallel null direction. -/
theorem riem_ev_one (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z a b : E4) :
    (metric q hq).riem z a b (ev 1) = 0 := by
  rw [riem_eq hq]; ext k; fin_cases k <;> simp [Rf, ev]

/-- **The constructed Ricci tensor**: `Ric_z(V, W) = q(u) Vᵘ Wᵘ` for all `V, W`. -/
theorem ricci_eq (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z V W : E4) :
    (metric q hq).ricci z V W = q (z 0) * V 0 * W 0 := by
  rw [LorentzMetric.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetric.riemOp_apply, riem_eq hq]
  simp [Rf]
  ring

end PlaneWave

end SingularityLab.Geometry
