import SingularityLab.Geometry.Spacetime

/-!
# SG-07 A: the plane-wave metric, its Lorentz signature and the actual space-time

Coordinates on `E4 = Fin 4 → ℝ` are ordered `(0, 1, 2, 3) = (u, v, x, y)` (this is **not** the
Minkowski time-first reading of `Minkowski.E4`; only the type is shared).  For a smooth profile
`q : ℝ → ℝ` put `H_q(z) = q(u)(x² + y²)/2` and

  `g_q|_z(V, W) = −H_q(z) VᵘWᵘ − VᵘWᵛ − VᵛWᵘ + VˣWˣ + VʸWʸ`,

i.e. `g_q = −2 du dv − H_q du² + dx² + dy²` (Brinkmann plane wave; the Harte–Drivas form
`−2 du dv + H_lit du² + dx² + dy²` with `H_lit = −H_q`).  We prove, from the definition only:

* `g_q z` is a genuine continuous bilinear form, symmetric, and `z ↦ g_q z` is `C^∞` on `E4`;
* the field `τ(z) = ∂_u + ½(1 − H_q(z)) ∂_v` has `g_q(τ, τ) = −1`, and `g_q(τ, w) = 0` forces
  `g_q(w, w) = (wᵘ)² + (wˣ)² + (wʸ)²`, strictly positive for `w ≠ 0` — exactly the definition
  `IsLorentzian` (`isLorentzian_g`);
* the resulting `LorentzMetric E4` (`U = univ`) and the single-global-chart `LorentzSpacetime`
  (`spacetime q hq`), built by the reusable wrapper `LorentzMetric.globalSpacetime`, whose only
  inputs are `U = univ`, the metric and a continuous timelike field (no curvature, geodesic or
  average-condition fields).
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open ContinuousLinearMap Set

/-! ### Reusable single-global-chart wrapper -/

namespace LorentzMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 4)] in
theorem transition_refl_eq_id :
    (transition (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E) : E → E) = id := by
  ext z; simp [transition]

/-- **Single global chart space-time** from a Lorentz metric on all of `E` and a continuous
timelike field (the time orientation). -/
noncomputable def globalSpacetime (M : LorentzMetric E) (hU : M.U = univ) (T : E → E)
    (hT : Continuous T) (hTt : ∀ y, M.g y (T y) (T y) < 0) : LorentzSpacetime E E where
  metric := fun _ _ => M
  domain := fun e he => by
    rw [chartedSpaceSelf_atlas.1 he, hU]; rfl
  compat := fun e he e' he' y _ => by
    rw [chartedSpaceSelf_atlas.1 he, chartedSpaceSelf_atlas.1 he', transition_refl_eq_id,
      fderiv_id]
    ext u v
    simp
  timeField := fun _ _ => T
  timeField_timelike := fun _ _ y _ => hTt y
  timeField_cont := fun _ _ => hT.continuousOn
  timeField_compat := fun e he e' he' y _ => by
    rw [chartedSpaceSelf_atlas.1 he, chartedSpaceSelf_atlas.1 he', transition_refl_eq_id,
      fderiv_id]
    exact hTt y

end LorentzMetric

namespace PlaneWave

open Minkowski (E4 ev)

/-- Coordinate product form `(V, W) ↦ Vᵃ Wᵇ`. -/
noncomputable def cf (a b : Fin 4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj a)
    (ContinuousLinearMap.proj b)

@[simp] theorem cf_apply (a b : Fin 4) (V W : E4) : cf a b V W = V a * W b := rfl

/-- The profile function `H_q(u, v, x, y) = q(u)(x² + y²)/2`. -/
noncomputable def H (q : ℝ → ℝ) (z : E4) : ℝ := q (z 0) * (z 2 ^ 2 + z 3 ^ 2) / 2

/-- The flat Brinkmann part `−2 du dv + dx² + dy²`. -/
noncomputable def g0 : E4 →L[ℝ] E4 →L[ℝ] ℝ := -(cf 0 1 + cf 1 0) + cf 2 2 + cf 3 3

/-- **The plane-wave metric** `g_q|_z = g0 − H_q(z) du²`. -/
noncomputable def g (q : ℝ → ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ := g0 - H q z • cf 0 0

theorem g_apply (q : ℝ → ℝ) (z V W : E4) :
    g q z V W = -H q z * V 0 * W 0 - V 0 * W 1 - V 1 * W 0 + V 2 * W 2 + V 3 * W 3 := by
  simp only [g, g0, sub_apply, add_apply, neg_apply, smul_apply, cf_apply, smul_eq_mul]
  ring

theorem g_symm (q : ℝ → ℝ) (z : E4) : IsSymmForm (g q z) := fun V W => by
  rw [g_apply, g_apply]; ring

/-- The time field `τ = ∂_u + ½(1 − H) ∂_v`. -/
noncomputable def tau (q : ℝ → ℝ) (z : E4) : E4 := ev 0 + ((1 - H q z) / 2) • ev 1

@[simp] theorem tau_zero (q : ℝ → ℝ) (z : E4) : tau q z 0 = 1 := by simp [tau, ev]
@[simp] theorem tau_one (q : ℝ → ℝ) (z : E4) : tau q z 1 = (1 - H q z) / 2 := by simp [tau, ev]
@[simp] theorem tau_two (q : ℝ → ℝ) (z : E4) : tau q z 2 = 0 := by simp [tau, ev]
@[simp] theorem tau_three (q : ℝ → ℝ) (z : E4) : tau q z 3 = 0 := by simp [tau, ev]

theorem g_tau_tau (q : ℝ → ℝ) (z : E4) : g q z (tau q z) (tau q z) = -1 := by
  rw [g_apply]; simp only [tau_zero, tau_one, tau_two, tau_three]; ring

theorem g_tau_left (q : ℝ → ℝ) (z w : E4) :
    g q z (tau q z) w = -w 1 - (1 + H q z) / 2 * w 0 := by
  rw [g_apply]; simp only [tau_zero, tau_one, tau_two, tau_three]; ring

/-- On `τ⊥` the metric is the sum of squares `(wᵘ)² + (wˣ)² + (wʸ)²`. -/
theorem g_self_of_perp (q : ℝ → ℝ) (z w : E4) (h : g q z (tau q z) w = 0) :
    g q z w w = w 0 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [g_tau_left] at h
  have h1 : w 1 = -((1 + H q z) / 2 * w 0) := by linarith
  rw [g_apply, h1]; ring

/-- **Lorentz signature** of `g_q z`, matching the library definition `IsLorentzian`. -/
theorem isLorentzian_g (q : ℝ → ℝ) (z : E4) : IsLorentzian (g q z) := by
  refine ⟨g_symm q z, tau q z, by rw [g_tau_tau]; norm_num, fun w hw hw0 => ?_⟩
  rw [g_self_of_perp q z w hw]
  have h1 : w 1 = -((1 + H q z) / 2 * w 0) := by rw [g_tau_left] at hw; linarith
  by_contra hle
  push Not at hle
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
  have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
  have h3 : w 3 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
  apply hw0
  ext i
  fin_cases i
  · exact h0
  · simp [h1, h0]
  · exact h2
  · exact h3

theorem contDiff_H {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) : ContDiff ℝ (⊤ : ℕ∞) (H q) := by
  unfold H
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 0) := contDiff_apply ℝ ℝ 0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 2) := contDiff_apply ℝ ℝ 2
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 3) := contDiff_apply ℝ ℝ 3
  exact ((hq.comp h0).mul ((h2.pow 2).add (h3.pow 2))).div_const 2

theorem contDiff_g {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) : ContDiff ℝ (⊤ : ℕ∞) (g q) :=
  contDiff_const.sub ((contDiff_H hq).smul contDiff_const)

theorem continuous_tau {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Continuous (tau q) :=
  continuous_const.add (((continuous_const.sub (contDiff_H hq).continuous).div_const 2).smul
    continuous_const)

theorem contDiff_tau {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) : ContDiff ℝ (⊤ : ℕ∞) (tau q) :=
  contDiff_const.add (((contDiff_const.sub (contDiff_H hq)).div_const 2).smul contDiff_const)

/-- Coordinate matrix `(g_ab) = g_q(∂_a, ∂_b)`. -/
noncomputable def gMat (q : ℝ → ℝ) (z : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => g q z (ev a) (ev b)

/-- The inverse matrix `(gᵃᵇ)`: `gᵘᵛ = gᵛᵘ = −1`, `gᵛᵛ = H`, `gˣˣ = gʸʸ = 1`. -/
noncomputable def ginvMat (q : ℝ → ℝ) (z : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; -1, H q z, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem gMat_mul_ginvMat (q : ℝ → ℝ) (z : E4) : gMat q z * ginvMat q z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, ginvMat, Matrix.mul_apply, Fin.sum_univ_four, g_apply, ev]

/-- **The plane-wave Lorentz metric** on the global coordinate domain `U = univ`. -/
noncomputable def metric (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) : LorentzMetric E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := g q
  smooth := (contDiff_g hq).contDiffOn
  lorentz := fun z _ => isLorentzian_g q z

@[simp] theorem metric_U (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) : (metric q hq).U = univ := rfl
@[simp] theorem metric_g (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) : (metric q hq).g = g q := rfl

/-- **The plane-wave space-time** `S_q` (single global chart, time orientation `τ`). -/
noncomputable def spacetime (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    LorentzSpacetime E4 E4 :=
  (metric q hq).globalSpacetime rfl (tau q) (continuous_tau hq) fun y => by
    rw [metric_g, g_tau_tau]; norm_num

end PlaneWave

end SingularityLab.Geometry
