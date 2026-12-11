import SingularityLab.Geometry.FlrwMetric

/-!
# SG-13 B: the constructed connection and curvature of `S₂`; actual failure of `Old`

Everything is computed for the **constructed** objects `metric.Γ` (Koszul formula,
`LeviCivita.lean`), `riem` and `ricci` (`Curvature.lean`) of the FLRW metric
`g = −e^{2τ} dτ² + e^{4τ} d𝐱²`; nothing is postulated.

* `fderiv_g_apply`: `Dg_z(w)(V, W) = w⁰(−2e^{2τ} V⁰W⁰ + 4e^{4τ} 𝐕·𝐖)`.
* `Γ_eq`: the constructed Christoffel map is `Gam`: `Γ⁰₀₀ = 1`, `Γ⁰ᵢᵢ = 2e^{2τ}`,
  `Γⁱ₀ᵢ = Γⁱᵢ₀ = 2`, all others `0` (`Γ_coord`).
* `fderiv_Γ_apply`, `riem_eq`: `DΓ = DGam`, `R = Rf`.
* `ricci_eq`: **`Ric(V, W) = −6 V⁰W⁰ + 10 e^{2τ} 𝐕·𝐖`**, from the actual trace; `ricci_coord`
  (`diag(−6, 10e^{2τ}, 10e^{2τ}, 10e^{2τ})`) and `scalar_eq` (`gᵃᵇ R_ab = 36 e^{−2τ}`, with the
  proved inverse `gMat_mul_ginvMat`).
* Preferred-chart readings of the space-time (`spacetime_met`, `met_g_apply`, `timeAt_eq`,
  `isFutureVec_iff`: future ⇔ `V⁰ < 0`) and the clock form `g = −dT² + T⁴ d𝐱²`
  (`g_clock_form`).
* `negRicci_witness`, `not_ricciConvergence`: at `p = 0` (`T = −1`), `v = −∂_τ` is future
  timelike with actual `Ric(v, v) = −6 < 0`, so `RicciConvergence` fails on `S₂` itself.
* `ricci_null`, `nullRicciConvergence`: on future null `v`, `Ric(v, v) = 4 (v⁰)² > 0`.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace Flrw

open ContinuousLinearMap Set
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply line_apply fderiv_eq_of_line chartAt_apply)

/-! ### Exponential identities -/

theorem exp4_eq (a : ℝ) : Real.exp (4 * a) = Real.exp (2 * a) * Real.exp (2 * a) := by
  rw [← Real.exp_add]; ring_nf

theorem exp2_mul_neg (a : ℝ) : Real.exp (2 * a) * Real.exp (-(2 * a)) = 1 := by
  rw [← Real.exp_add]; simp

theorem exp4_mul_neg (a : ℝ) : Real.exp (4 * a) * Real.exp (-(4 * a)) = 1 := by
  rw [← Real.exp_add]; simp

theorem exp_sq (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
  rw [← Real.exp_nat_mul]; norm_num

theorem exp_four (a : ℝ) : Real.exp a ^ 4 = Real.exp (4 * a) := by
  rw [← Real.exp_nat_mul]; norm_num

/-! ### The metric derivative -/

theorem hasDerivAt_exp_line (c : ℝ) (z w : E4) :
    HasDerivAt (fun s : ℝ => Real.exp (c * (z + s • w) 0)) (Real.exp (c * z 0) * (c * w 0)) 0 := by
  have e : (fun s : ℝ => Real.exp (c * (z + s • w) 0)) =
      fun s => Real.exp (c * (z 0 + s * w 0)) := by
    funext s; simp only [line_apply]
  rw [e]
  have hl : HasDerivAt (fun s : ℝ => c * (z 0 + s * w 0)) (c * w 0) 0 := by
    simpa using ((PlaneWave.hasDerivAt_affine (z 0) (w 0)).const_mul c)
  have h := hl.exp
  simpa using h

/-- The spatial part `dx¹² + dx²² + dx³²`. -/
noncomputable def sp : E4 →L[ℝ] E4 →L[ℝ] ℝ := cf 1 1 + cf 2 2 + cf 3 3

theorem sp_apply (V W : E4) : sp V W = sdot V W := by
  simp only [sp, add_apply, cf_apply, sdot]

theorem g_eq_sp (z : E4) : g z = (-Real.exp (2 * z 0)) • cf 0 0 + Real.exp (4 * z 0) • sp := rfl

/-- **The actual metric derivative.** -/
theorem fderiv_g (z w : E4) : fderiv ℝ g z w =
    (-(Real.exp (2 * z 0) * (2 * w 0))) • cf 0 0 + (Real.exp (4 * z 0) * (4 * w 0)) • sp := by
  refine fderiv_eq_of_line (contDiff_g.differentiable (by simp) z) ?_
  have h := ((hasDerivAt_exp_line 2 z w).neg.smul_const (cf 0 0)).add
    ((hasDerivAt_exp_line 4 z w).smul_const sp)
  exact h

theorem fderiv_g_apply (z w V W : E4) : fderiv ℝ g z w V W =
    w 0 * (-2 * Real.exp (2 * z 0) * (V 0 * W 0) + 4 * Real.exp (4 * z 0) * sdot V W) := by
  rw [fderiv_g]
  simp only [add_apply, smul_apply, cf_apply, sp_apply, smul_eq_mul]
  ring

/-! ### The Christoffel map -/

theorem metric_g : metric.g = g := rfl

theorem g_Γ_eq (z a b w : E4) :
    g z (metric.Γ z a b) w = (1 / 2) * (fderiv ℝ g z a b w + fderiv ℝ g z b a w -
      fderiv ℝ g z w a b) :=
  metric.g_Γ (mem_univ z) a b w

theorem sdot_ev_zero (V : E4) : sdot V (ev 0) = 0 := by simp [sdot, ev]

theorem Γ_apply_zero (z a b : E4) :
    metric.Γ z a b 0 = a 0 * b 0 + 2 * Real.exp (2 * z 0) * sdot a b := by
  have h := g_Γ_eq z a b (ev 0)
  rw [g_apply, fderiv_g_apply, fderiv_g_apply, fderiv_g_apply] at h
  simp only [sdot_ev_zero] at h
  have e0 : (ev 0 : E4) 0 = 1 := by simp [ev]
  rw [e0] at h
  have he : Real.exp (2 * z 0) ≠ 0 := (Real.exp_pos _).ne'
  rw [exp4_eq] at h
  apply mul_left_cancel₀ he
  linear_combination (-1 : ℝ) * h

theorem Γ_apply_succ (z a b : E4) (i : Fin 3) :
    metric.Γ z a b i.succ = 2 * (a 0 * b i.succ + a i.succ * b 0) := by
  have h := g_Γ_eq z a b (ev i.succ)
  rw [g_apply, fderiv_g_apply, fderiv_g_apply, fderiv_g_apply] at h
  have e0 : (ev i.succ : E4) 0 = 0 := by simp [ev]
  have hs : ∀ V : E4, sdot V (ev i.succ) = V i.succ := by
    intro V; fin_cases i <;> simp [sdot, ev]
  rw [e0, hs, hs, hs] at h
  have he : Real.exp (4 * z 0) ≠ 0 := (Real.exp_pos _).ne'
  apply mul_left_cancel₀ he
  linear_combination h

/-- **The constructed Christoffel map**, all components. -/
theorem Γ_eq (z a b : E4) : metric.Γ z a b = Gam z a b := by
  ext k
  fin_cases k
  · simp [Gam, Γ_apply_zero]
  · simpa [Gam] using Γ_apply_succ z a b 0
  · simpa [Gam] using Γ_apply_succ z a b 1
  · simpa [Gam] using Γ_apply_succ z a b 2

/-- Coordinate readings: `Γ⁰₀₀ = 1`, `Γ⁰ᵢᵢ = 2e^{2τ}`, `Γⁱ₀ᵢ = Γⁱᵢ₀ = 2`, others `0`. -/
theorem Γ_coord (z : E4) : metric.Γ z (ev 0) (ev 0) = ev 0 ∧
    (∀ i : Fin 3, metric.Γ z (ev i.succ) (ev i.succ) = (2 * Real.exp (2 * z 0)) • ev 0 ∧
      metric.Γ z (ev 0) (ev i.succ) = (2 : ℝ) • ev i.succ ∧
      metric.Γ z (ev i.succ) (ev 0) = (2 : ℝ) • ev i.succ) ∧
    ∀ i j : Fin 3, i ≠ j → metric.Γ z (ev i.succ) (ev j.succ) = 0 := by
  refine ⟨?_, fun i => ⟨?_, ?_, ?_⟩, fun i j hij => ?_⟩
  · rw [Γ_eq]; ext k; fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k; fin_cases i <;> fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k; fin_cases i <;> fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k; fin_cases i <;> fin_cases k <;> simp [Gam, ev, sdot]
  · rw [Γ_eq]; ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Gam, ev, sdot]

/-! ### Derivative of the constructed Christoffel map -/

theorem hasDerivAt_Gam_line (z d a b : E4) :
    HasDerivAt (fun s : ℝ => Gam (z + s • d) a b) (DGam z d a b) 0 := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · show HasDerivAt (fun s : ℝ => Gam (z + s • d) a b 0) (DGam z d a b 0) 0
    simp only [Gam, DGam, Matrix.cons_val_zero]
    have h := (((hasDerivAt_exp_line 2 z d).const_mul 2).mul_const (sdot a b)).const_add
      (a 0 * b 0)
    exact h.congr_deriv (by ring)
  · show HasDerivAt (fun s : ℝ => Gam (z + s • d) a b 1) (DGam z d a b 1) 0
    simp only [Gam, DGam]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => Gam (z + s • d) a b 2) (DGam z d a b 2) 0
    simp only [Gam, DGam]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => Gam (z + s • d) a b 3) (DGam z d a b 3) 0
    simp only [Gam, DGam]; exact hasDerivAt_const _ _

/-- **Derivative of the constructed Christoffel map**. -/
theorem fderiv_Γ_apply (z d a b : E4) : fderiv ℝ metric.Γ z d a b = DGam z d a b := by
  have hΓ := metric.differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ a b d]
  have hd : DifferentiableAt ℝ (fun y => metric.Γ y a b) z :=
    (hΓ.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have e : (fun y => metric.Γ y a b) = fun y => Gam y a b := funext fun y => Γ_eq y a b
  rw [e] at hd ⊢
  exact fderiv_eq_of_line hd (hasDerivAt_Gam_line z d a b)

/-! ### Riemann, Ricci and scalar curvature -/

/-- **The constructed Riemann tensor** of `S₂`. -/
theorem riem_eq (z u v w : E4) : metric.riem z u v w = Rf z u v w := by
  simp only [LorentzMetric.riem, fderiv_Γ_apply, Γ_eq]
  ext k
  fin_cases k <;> simp [Gam, DGam, Rf, sdot] <;> ring

/-- **The constructed Ricci tensor**: `Ric(V, W) = −6 V⁰W⁰ + 10 e^{2τ} 𝐕·𝐖`. -/
theorem ricci_eq (z V W : E4) :
    metric.ricci z V W = -6 * (V 0 * W 0) + 10 * Real.exp (2 * z 0) * sdot V W := by
  rw [LorentzMetric.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetric.riemOp_apply, riem_eq]
  simp [Rf, sdot]
  ring

theorem ricci_coord (z : E4) : metric.ricci z (ev 0) (ev 0) = -6 ∧
    (∀ i : Fin 3, metric.ricci z (ev i.succ) (ev i.succ) = 10 * Real.exp (2 * z 0)) ∧
    ∀ i j : Fin 4, i ≠ j → metric.ricci z (ev i) (ev j) = 0 := by
  refine ⟨by simp [ricci_eq, ev, sdot], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [ricci_eq, ev, sdot]
  · fin_cases i <;> fin_cases j <;> simp_all [ricci_eq, ev, sdot]

theorem gMat_mul_ginvMat (z : E4) : gMat z * ginvMat z = 1 := by
  have h2 := exp2_mul_neg (z 0)
  have h4 := exp4_mul_neg (z 0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, ginvMat, Matrix.mul_apply, Fin.sum_univ_four, g_apply, ev, sdot, h2, h4]

/-- **Scalar curvature** `gᵃᵇ R_ab = 36 e^{−2τ}`. -/
theorem scalar_eq (z : E4) :
    ∑ a, ∑ b, ginvMat z a b * metric.ricci z (ev a) (ev b) = 36 * Real.exp (-2 * z 0) := by
  have h : Real.exp (-(4 * z 0)) * Real.exp (2 * z 0) = Real.exp (-(2 * z 0)) := by
    rw [← Real.exp_add]; ring_nf
  have e1 : (-2 : ℝ) * z 0 = -(2 * z 0) := by ring
  rw [e1]
  simp [ginvMat, Fin.sum_univ_four, ricci_eq, ev, sdot, Matrix.diagonal]
  linear_combination (30 : ℝ) * h

/-! ### Preferred-chart readings of the space-time -/

theorem spacetime_metric (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) :
    spacetime.metric e he = metric := rfl

theorem spacetime_met (x : E4) : spacetime.met x = metric := rfl

theorem met_g_apply (x V W : E4) : (spacetime.met x).g (chartAt E4 x x) V W = g x V W := by
  rw [chartAt_apply]; rfl

theorem met_ricci (x V W : E4) : (spacetime.met x).ricci (chartAt E4 x x) V W =
    -6 * (V 0 * W 0) + 10 * Real.exp (2 * x 0) * sdot V W := by
  rw [chartAt_apply, spacetime_met, ricci_eq]

theorem timeAt_eq (x : E4) : spacetime.timeAt x = -ev 0 := rfl

theorem g_negev_left (x v : E4) : g x (-ev 0) v = Real.exp (2 * x 0) * v 0 := by
  rw [g_apply]; simp [ev, sdot]

theorem isFutureVec_iff (x v : E4) : spacetime.IsFutureVec x v ↔ v 0 < 0 := by
  show (spacetime.met x).g (chartAt E4 x x) (spacetime.timeAt x) v < 0 ↔ _
  rw [met_g_apply, timeAt_eq, g_negev_left]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith [Real.exp_pos (2 * x 0)]
  · intro h; exact mul_neg_of_pos_of_neg (Real.exp_pos _) h

theorem clock_neg (x : E4) : clock x < 0 := neg_neg_of_pos (Real.exp_pos _)

/-- `g = −dT² + T⁴ d𝐱²` with `T = clock = −e^{τ}`, `dT(V) = −e^{τ} V⁰`. -/
theorem g_clock_form (x V : E4) :
    g x V V = -(-Real.exp (x 0) * V 0) ^ 2 + clock x ^ 4 * sdot V V := by
  rw [g_apply, clock]
  have h1 : (-Real.exp (x 0) * V 0) ^ 2 = Real.exp (2 * x 0) * V 0 ^ 2 := by
    rw [mul_pow, neg_sq, exp_sq]
  have h2 : (-Real.exp (x 0)) ^ 4 = Real.exp (4 * x 0) := by
    rw [show (-Real.exp (x 0)) ^ 4 = Real.exp (x 0) ^ 4 by ring, exp_four]
  rw [h1, h2]; ring

/-! ### Actual failure of `RicciConvergence`, and pointwise null convergence -/

theorem negRicci_witness : spacetime.TCone 0 (-ev 0) ∧
    (spacetime.met 0).ricci (chartAt E4 (0 : E4) 0) (-ev 0) (-ev 0) = -6 ∧ clock 0 = -1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [met_g_apply, g_apply]; simp [ev, sdot]
  · rw [isFutureVec_iff]; simp [ev]
  · rw [met_ricci]; simp [ev, sdot]
  · simp [clock]

/-- **`Old` fails on `S₂` itself.** -/
theorem not_ricciConvergence : ¬ spacetime.RicciConvergence := fun h => by
  have := h 0 (-ev 0) (negRicci_witness.1.cCone spacetime)
  rw [negRicci_witness.2.1] at this
  norm_num at this

theorem ricci_null (x v : E4) (hv : spacetime.CCone x v)
    (h0 : (spacetime.met x).g (chartAt E4 x x) v v = 0) :
    (spacetime.met x).ricci (chartAt E4 x x) v v = 4 * v 0 ^ 2 ∧
      0 < (spacetime.met x).ricci (chartAt E4 x x) v v := by
  have hf : v 0 < 0 := (isFutureVec_iff x v).1 hv.2.2
  rw [met_g_apply, g_apply, exp4_eq] at h0
  have he := Real.exp_pos (2 * x 0)
  have hs : Real.exp (2 * x 0) * sdot v v = v 0 ^ 2 := by
    apply mul_left_cancel₀ he.ne'
    linear_combination h0
  have hr : (spacetime.met x).ricci (chartAt E4 x x) v v = 4 * v 0 ^ 2 := by
    rw [met_ricci]; linear_combination (10 : ℝ) * hs
  refine ⟨hr, ?_⟩
  rw [hr]; nlinarith

/-- **Pointwise NCC holds on `S₂`** (`Ric(v,v) = 4(v⁰)² > 0` on future null `v`). -/
theorem nullRicciConvergence : spacetime.NullRicciConvergence :=
  fun x v hv h0 => (ricci_null x v hv h0).2.le

end Flrw

end SingularityLab.Geometry
