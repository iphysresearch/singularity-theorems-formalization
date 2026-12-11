import SingularityLab.Geometry.CosmicFlrwMetric

/-!
# SG-14 B: the constructed connection and curvature of `S_a`

Everything is computed for the **constructed** objects `(metric a ha hpos).Γ` (Koszul formula,
`LeviCivita.lean`), `riem` and `ricci` (`Curvature.lean`) of `g = −dt² + a(t)² d𝐱²`, for an
arbitrary smooth positive `a`; nothing is postulated.

* `fderiv_g_apply`: `Dg_z(w)(V, W) = w⁰ · 2 a a′ 𝐕·𝐖`.
* `Γ_eq`: the constructed Christoffel map is `Gam`; `Γ_coord`: `Γ⁰₀₀ = 0`,
  `Γ(e₀, e_j) = Γ(e_j, e₀) = (a′/a) e_j`, `Γ(e_i, e_j) = δ_ij a a′ e₀`.
* `fderiv_Γ_apply`, `riem_eq`: `DΓ = DGam`, `R = Rf`.
* `ricci_eq`: **`Ric(V, W) = −3 (a″/a) V⁰W⁰ + (a a″ + 2a′²) 𝐕·𝐖`**, from the actual trace.
* `tidalForm_e0`: `ρ_{e₀}(v, w) = g(R(v,e₀)e₀, w) = −a a″ 𝐯·𝐰`; on the orthonormal screen frame
  `E_i = a⁻¹ e_i` (`scr_orthonormal`) this is `matK = −(a″/a) I₃` (`tidal_screen`), with
  `tr matK = −3a″/a` (`trace_matK`).
* Preferred-chart readings (`met_g_apply`, `met_ricci`, `timeAt_eq`, `isFutureVec_iff`:
  future ⇔ `V⁰ > 0`).
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace CosmicFlrw

open ContinuousLinearMap Set
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply line_apply fderiv_eq_of_line chartAt_apply hasDerivAt_comp_affine)
open Flrw (sdot sp sp_apply)

variable {a : ℝ → ℝ}

/-! ### Smoothness of the scale -/

theorem differentiable_a (ha : ContDiff ℝ (⊤ : ℕ∞) a) : Differentiable ℝ a :=
  ha.differentiable (by simp)

theorem contDiff_deriv_a (ha : ContDiff ℝ (⊤ : ℕ∞) a) : ContDiff ℝ (⊤ : ℕ∞) (deriv a) :=
  (contDiff_infty_iff_deriv.mp ha).2

theorem differentiable_deriv_a (ha : ContDiff ℝ (⊤ : ℕ∞) a) : Differentiable ℝ (deriv a) :=
  (contDiff_deriv_a ha).differentiable (by simp)

theorem continuous_deriv2_a (ha : ContDiff ℝ (⊤ : ℕ∞) a) : Continuous (deriv (deriv a)) :=
  (contDiff_deriv_a ha).continuous_deriv (by simp)

/-- Derivative along the line `s ↦ z + s • w` of a function of the time coordinate. -/
theorem hasDerivAt_time_line {f : ℝ → ℝ} (hf : Differentiable ℝ f) (z w : E4) :
    HasDerivAt (fun s : ℝ => f ((z + s • w) 0)) (deriv f (z 0) * w 0) 0 := by
  have e : (fun s : ℝ => f ((z + s • w) 0)) = fun s => f (z 0 + s * w 0) := by
    funext s; simp only [line_apply]
  rw [e]
  exact hasDerivAt_comp_affine hf (z 0) (w 0)

/-! ### The metric derivative -/

theorem g_eq_sp (z : E4) : g a z = -cf 0 0 + a (z 0) ^ 2 • sp := rfl

/-- **The actual metric derivative.** -/
theorem fderiv_g (ha : ContDiff ℝ (⊤ : ℕ∞) a) (z w : E4) :
    fderiv ℝ (g a) z w = (2 * a (z 0) * (deriv a (z 0) * w 0)) • sp := by
  refine fderiv_eq_of_line ((contDiff_g ha).differentiable (by simp) z) ?_
  have h := (((hasDerivAt_time_line (differentiable_a ha) z w).pow 2).smul_const sp).const_add
    (-cf 0 0)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, zero_smul, add_zero]
  congr 1
  ring

theorem fderiv_g_apply (ha : ContDiff ℝ (⊤ : ℕ∞) a) (z w V W : E4) :
    fderiv ℝ (g a) z w V W = w 0 * (2 * a (z 0) * deriv a (z 0) * sdot V W) := by
  rw [fderiv_g ha]
  simp only [smul_apply, sp_apply, smul_eq_mul]
  ring

/-! ### The Christoffel map -/

variable (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)

theorem metric_g : (metric a ha hpos).g = g a := rfl

theorem g_Γ_eq (z u v w : E4) :
    g a z ((metric a ha hpos).Γ z u v) w = (1 / 2) * (fderiv ℝ (g a) z u v w +
      fderiv ℝ (g a) z v u w - fderiv ℝ (g a) z w u v) :=
  (metric a ha hpos).g_Γ (mem_univ z) u v w

theorem sdot_ev_zero (V : E4) : sdot V (ev 0) = 0 := by simp [sdot, ev]

include hpos in
theorem Γ_apply_zero (z u v : E4) :
    (metric a ha hpos).Γ z u v 0 = a (z 0) * deriv a (z 0) * sdot u v := by
  have h := g_Γ_eq ha hpos z u v (ev 0)
  rw [g_apply, fderiv_g_apply ha, fderiv_g_apply ha, fderiv_g_apply ha] at h
  simp only [sdot_ev_zero] at h
  have e0 : (ev 0 : E4) 0 = 1 := by simp [ev]
  rw [e0] at h
  linear_combination (-1 : ℝ) * h

theorem Γ_apply_succ (z u v : E4) (i : Fin 3) :
    (metric a ha hpos).Γ z u v i.succ =
      deriv a (z 0) / a (z 0) * (u 0 * v i.succ + u i.succ * v 0) := by
  have h := g_Γ_eq ha hpos z u v (ev i.succ)
  rw [g_apply, fderiv_g_apply ha, fderiv_g_apply ha, fderiv_g_apply ha] at h
  have e0 : (ev i.succ : E4) 0 = 0 := by simp [ev]
  have hs : ∀ V : E4, sdot V (ev i.succ) = V i.succ := by
    intro V; fin_cases i <;> simp [sdot, ev]
  rw [e0, hs, hs, hs] at h
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  field_simp
  have h2 : a (z 0) ^ 2 * (metric a ha hpos).Γ z u v i.succ =
      a (z 0) * deriv a (z 0) * (u 0 * v i.succ + u i.succ * v 0) := by
    linear_combination h
  apply mul_left_cancel₀ ha0
  linear_combination h2

/-- **The constructed Christoffel map**, all components. -/
theorem Γ_eq (z u v : E4) : (metric a ha hpos).Γ z u v = Gam a z u v := by
  ext k
  fin_cases k
  · simp [Gam, Γ_apply_zero ha hpos]
  · simpa [Gam] using Γ_apply_succ ha hpos z u v 0
  · simpa [Gam] using Γ_apply_succ ha hpos z u v 1
  · simpa [Gam] using Γ_apply_succ ha hpos z u v 2

/-- Coordinate readings: `Γ⁰₀₀ = 0`, `Γ(e₀, e_j) = Γ(e_j, e₀) = (a′/a) e_j`,
`Γ(e_i, e_j) = δ_ij a a′ e₀`. -/
theorem Γ_coord (z : E4) : (metric a ha hpos).Γ z (ev 0) (ev 0) = 0 ∧
    (∀ j : Fin 3, (metric a ha hpos).Γ z (ev 0) (ev j.succ) =
        (deriv a (z 0) / a (z 0)) • ev j.succ ∧
      (metric a ha hpos).Γ z (ev j.succ) (ev 0) = (deriv a (z 0) / a (z 0)) • ev j.succ) ∧
    ∀ i j : Fin 3, (metric a ha hpos).Γ z (ev i.succ) (ev j.succ) =
      (if i = j then a (z 0) * deriv a (z 0) else 0) • ev 0 := by
  refine ⟨?_, fun j => ⟨?_, ?_⟩, fun i j => ?_⟩
  · rw [Γ_eq]; ext k; fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k; fin_cases j <;> fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k; fin_cases j <;> fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Gam, ev, sdot]

/-! ### Derivative of the constructed Christoffel map -/

include ha hpos in
theorem hasDerivAt_ratio_line (z d : E4) :
    HasDerivAt (fun s : ℝ => deriv a ((z + s • d) 0) / a ((z + s • d) 0))
      (d 0 * ((deriv (deriv a) (z 0) * a (z 0) - deriv a (z 0) ^ 2) / a (z 0) ^ 2)) 0 := by
  have h1 := hasDerivAt_time_line (differentiable_deriv_a ha) z d
  have h2 := hasDerivAt_time_line (differentiable_a ha) z d
  have h0 : a ((z + (0 : ℝ) • d) 0) ≠ 0 := (hpos _).ne'
  have h := h1.div h2 h0
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  field_simp

include ha hpos in
theorem hasDerivAt_Gam_line (z d u v : E4) :
    HasDerivAt (fun s : ℝ => Gam a (z + s • d) u v) (DGam a z d u v) 0 := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · show HasDerivAt (fun s : ℝ => Gam a (z + s • d) u v 0) (DGam a z d u v 0) 0
    simp only [Gam, DGam, Matrix.cons_val_zero]
    have h := ((hasDerivAt_time_line (differentiable_a ha) z d).mul
      (hasDerivAt_time_line (differentiable_deriv_a ha) z d)).mul_const (sdot u v)
    simp only [zero_smul, add_zero] at h
    refine h.congr_deriv ?_
    ring
  all_goals
    simp only [Gam, DGam, Fin.reduceFinMk, Matrix.cons_val]
    exact (hasDerivAt_ratio_line ha hpos z d).mul_const _

/-- **Derivative of the constructed Christoffel map**. -/
theorem fderiv_Γ_apply (z d u v : E4) :
    fderiv ℝ (metric a ha hpos).Γ z d u v = DGam a z d u v := by
  have hΓ := (metric a ha hpos).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ u v d]
  have hd : DifferentiableAt ℝ (fun y => (metric a ha hpos).Γ y u v) z :=
    (hΓ.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have e : (fun y => (metric a ha hpos).Γ y u v) = fun y => Gam a y u v :=
    funext fun y => Γ_eq ha hpos y u v
  rw [e] at hd ⊢
  exact fderiv_eq_of_line hd (hasDerivAt_Gam_line ha hpos z d u v)

/-! ### Riemann and Ricci -/

/-- **The constructed Riemann tensor** of `S_a`. -/
theorem riem_eq (z u v w : E4) : (metric a ha hpos).riem z u v w = Rf a z u v w := by
  simp only [LorentzMetric.riem, fderiv_Γ_apply, Γ_eq]
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  ext k
  fin_cases k <;> simp [Gam, DGam, Rf, sdot] <;> field_simp <;> ring

/-- **The constructed Ricci tensor**: `Ric(V, W) = −3 (a″/a) V⁰W⁰ + (a a″ + 2a′²) 𝐕·𝐖`. -/
theorem ricci_eq (z V W : E4) :
    (metric a ha hpos).ricci z V W =
      -3 * (deriv (deriv a) (z 0) / a (z 0)) * (V 0 * W 0) +
        (a (z 0) * deriv (deriv a) (z 0) + 2 * deriv a (z 0) ^ 2) * sdot V W := by
  rw [LorentzMetric.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetric.riemOp_apply, riem_eq]
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  simp [Rf, sdot]
  field_simp
  ring

/-! ### Tidal form along `e₀` and the screen frame -/

/-- **The actual tidal form along `e₀`**: `ρ_{e₀}(v, w) = g(R(v,e₀)e₀, w) = −a a″ 𝐯·𝐰`. -/
theorem tidalForm_e0 (z v w : E4) : (metric a ha hpos).tidalForm z (ev 0) v w =
    -(a (z 0) * deriv (deriv a) (z 0)) * sdot v w := by
  simp only [LorentzMetric.tidalForm, LorentzMetric.Rm, metric_g, g_apply, riem_eq]
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  simp [Rf, sdot, ev]
  field_simp
  ring

omit ha in
include hpos in
/-- The screen frame `E_i = a⁻¹ e_i` is `g`-orthonormal and `g`-orthogonal to `e₀`. -/
theorem scr_orthonormal (z : E4) (i j : Fin 3) :
    g a z (scr a z i) (scr a z j) = (if i = j then 1 else 0) ∧ g a z (ev 0) (scr a z i) = 0 := by
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  constructor
  · rw [g_apply]
    fin_cases i <;> fin_cases j <;> simp [scr, sdot, ev] <;> field_simp
  · rw [g_apply]; fin_cases i <;> simp [scr, sdot, ev]

/-- **Screen reading of the tidal form**: `ρ_{e₀}(E_i, E_j) = matK_ij = −(a″/a) δ_ij`. -/
theorem tidal_screen (z : E4) (i j : Fin 3) :
    (metric a ha hpos).tidalForm z (ev 0) (scr a z i) (scr a z j) = matK a (z 0) i j := by
  rw [tidalForm_e0]
  have ha0 : a (z 0) ≠ 0 := (hpos (z 0)).ne'
  fin_cases i <;> fin_cases j <;> simp [scr, sdot, ev, matK] <;> field_simp

omit ha hpos in
theorem trace_matK (t : ℝ) : (matK a t).trace = -3 * (deriv (deriv a) t / a t) := by
  simp [matK, Matrix.trace_smul, Matrix.trace_one]
  ring

/-! ### Preferred-chart readings of the space-time -/

theorem spacetime_met (x : E4) : (spacetime a ha hpos).met x = metric a ha hpos := rfl

theorem met_g_apply (x V W : E4) :
    ((spacetime a ha hpos).met x).g (chartAt E4 x x) V W = g a x V W := by
  rw [chartAt_apply]; rfl

theorem met_ricci (x V W : E4) : ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W =
    -3 * (deriv (deriv a) (x 0) / a (x 0)) * (V 0 * W 0) +
      (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2) * sdot V W := by
  rw [chartAt_apply, spacetime_met, ricci_eq]

theorem timeAt_eq (x : E4) : (spacetime a ha hpos).timeAt x = ev 0 := rfl

theorem isFutureVec_iff (x v : E4) : (spacetime a ha hpos).IsFutureVec x v ↔ 0 < v 0 := by
  show ((spacetime a ha hpos).met x).g (chartAt E4 x x) ((spacetime a ha hpos).timeAt x) v < 0 ↔ _
  rw [met_g_apply, timeAt_eq, g_apply]
  simp [ev, sdot]

end CosmicFlrw

end SingularityLab.Geometry
