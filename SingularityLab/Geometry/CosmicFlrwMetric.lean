import SingularityLab.Geometry.FlrwCurvature

/-!
# SG-14 A: spatially flat FLRW in full cosmic proper time (transparent definitions)

For an arbitrary scale function `a : ℝ → ℝ` (the later files assume only
`ContDiff ℝ (⊤ : ℕ∞) a` and `∀ t, 0 < a t`) the metric on **all** of `E4 = Fin 4 → ℝ`,
coordinates `(0,1,2,3) = (t, x¹, x², x³)`, is

  `g|_z(V, W) = −V⁰W⁰ + a(t)² (V¹W¹ + V²W² + V³W³)`,  `t = z 0`,

i.e. `g = −dt² + a(t)² d𝐱²`: lapse `1`, so `t ∈ ℝ` is the cosmic **proper** time on the whole
real line.  The time orientation is the constant field `e₀ = ∂_t` (`g(e₀, e₀) = −1`).

This file contains only the **data** of the model and the facts needed by the structure fields
(`LorentzMetric` needs the Lorentz signature, which uses `a t ≠ 0`, and smoothness of `g`, which
uses smoothness of `a`; `globalSpacetime` needs the timelike field).  No Christoffel symbol,
curvature, geodesic, Jacobi, average or genericity statement is assumed or stored anywhere; the
space-time `spacetime a ha hpos` is the library wrapper `LorentzMetric.globalSpacetime` (single
global chart `refl`).  It is a new model in its own namespace: the SG-13 model `Flrw.spacetime`
(log-time `τ`, lapse `e^{τ}`, proper clock `T = −e^{τ} < 0`) is not changed and not used here.

Further transparent data, nowhere asserted to have any property in this file:
* the comoving lines `line y s = (s, y)` (`y ∈ ℝ³`);
* explicit Christoffel/curvature candidates `Gam`, `DGam`, `Rf` (later files **prove** that the
  constructed objects equal them);
* the matrix data `matA = a I₃`, `matP = a′ I₃`, `matK = −(a″/a) I₃` (regular homogeneous data of
  the matrix layer, not a point-source Jacobi tensor) and the screen frame `scr z i = a⁻¹ e_i`.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace CosmicFlrw

open ContinuousLinearMap Set
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply)
open Flrw (sdot sdot_self_nonneg sp sp_apply)

variable (a : ℝ → ℝ)

/-- **The metric** `g|_z = −dt² + a(t)² (dx¹² + dx²² + dx³²)`, `t = z 0`. -/
noncomputable def g (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ := -cf 0 0 + a (z 0) ^ 2 • sp

theorem g_apply (z V W : E4) : g a z V W = -(V 0 * W 0) + a (z 0) ^ 2 * sdot V W := by
  simp only [g, add_apply, neg_apply, smul_apply, cf_apply, sp_apply, smul_eq_mul]

theorem g_symm (z : E4) : IsSymmForm (g a z) := fun V W => by
  rw [g_apply, g_apply]; simp only [sdot]; ring

variable {a}

/-- **Lorentz signature** (definition `IsLorentzian`, with `e₀ = ∂_t`); uses only `a(t) ≠ 0`. -/
theorem isLorentzian_g {z : E4} (hz : a (z 0) ≠ 0) : IsLorentzian (g a z) := by
  refine ⟨g_symm a z, ev 0, ?_, fun w hw hw0 => ?_⟩
  · rw [g_apply]; simp [ev, sdot]
  · rw [g_apply] at hw ⊢
    have h0 : w 0 = 0 := by
      have e0 : sdot (ev 0) w = 0 := by simp [ev, sdot]
      have e1 : (ev 0 : E4) 0 = 1 := by simp [ev]
      rw [e0, e1, mul_zero, add_zero, one_mul, neg_eq_zero] at hw
      exact hw
    have hpos : 0 < sdot w w := by
      rcases (sdot_self_nonneg w).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hw0
        simp only [sdot] at h
        have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    rw [h0]
    have := pow_pos (abs_pos.2 hz) 2
    rw [sq_abs] at this
    nlinarith

theorem contDiff_g (ha : ContDiff ℝ (⊤ : ℕ∞) a) : ContDiff ℝ (⊤ : ℕ∞) (g a) :=
  contDiff_const.add (((ha.comp (contDiff_apply ℝ ℝ 0)).pow 2).smul contDiff_const)

variable (a)

/-- **The cosmic-time FLRW Lorentz metric** on the global coordinate domain `U = univ`. -/
noncomputable def metric (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) : LorentzMetric E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := g a
  smooth := (contDiff_g ha).contDiffOn
  lorentz := fun z _ => isLorentzian_g (hpos (z 0)).ne'

/-- The time-orientation field `e₀ = ∂_t` (constant). -/
def tf (_z : E4) : E4 := ev 0

theorem g_tf_tf (z : E4) : g a z (tf z) (tf z) = -1 := by
  rw [g_apply]; simp [tf, ev, sdot]

/-- **The space-time `S_a`**: single global chart, time orientation `e₀`. -/
noncomputable def spacetime (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    LorentzSpacetime E4 E4 :=
  (metric a ha hpos).globalSpacetime rfl tf continuous_const fun y => by
    show g a y (tf y) (tf y) < 0
    rw [g_tf_tf]; norm_num

/-- The comoving line through the spatial point `y`: `line y s = (s, y¹, y², y³)`. -/
def line (y : Fin 3 → ℝ) (s : ℝ) : E4 := ![s, y 0, y 1, y 2]

/-! ### Explicit candidates (proved equal to the constructed objects later) -/

/-- Christoffel candidate: `Γ⁰(u,v) = a a′ 𝐮·𝐯`, `Γⁱ(u,v) = (a′/a)(u⁰vⁱ + uⁱv⁰)`. -/
noncomputable def Gam (z u v : E4) : E4 :=
  ![a (z 0) * deriv a (z 0) * sdot u v,
    deriv a (z 0) / a (z 0) * (u 0 * v 1 + u 1 * v 0),
    deriv a (z 0) / a (z 0) * (u 0 * v 2 + u 2 * v 0),
    deriv a (z 0) / a (z 0) * (u 0 * v 3 + u 3 * v 0)]

/-- Derivative candidate `(∂_d Γ)(u,v)`:
`(d⁰ (a′² + a a″) 𝐮·𝐯, d⁰ ((a″a − a′²)/a²)(u⁰vⁱ + uⁱv⁰))`. -/
noncomputable def DGam (z d u v : E4) : E4 :=
  ![d 0 * (deriv a (z 0) ^ 2 + a (z 0) * deriv (deriv a) (z 0)) * sdot u v,
    d 0 * ((deriv (deriv a) (z 0) * a (z 0) - deriv a (z 0) ^ 2) / a (z 0) ^ 2) *
      (u 0 * v 1 + u 1 * v 0),
    d 0 * ((deriv (deriv a) (z 0) * a (z 0) - deriv a (z 0) ^ 2) / a (z 0) ^ 2) *
      (u 0 * v 2 + u 2 * v 0),
    d 0 * ((deriv (deriv a) (z 0) * a (z 0) - deriv a (z 0) ^ 2) / a (z 0) ^ 2) *
      (u 0 * v 3 + u 3 * v 0)]

/-- Curvature candidate `R(u,v)w`:
`R⁰ = a a″ (u⁰ 𝐯·𝐰 − v⁰ 𝐮·𝐰)`,
`Rⁱ = (a″/a) w⁰ (u⁰vⁱ − v⁰uⁱ) + a′² (uⁱ 𝐯·𝐰 − vⁱ 𝐮·𝐰)`. -/
noncomputable def Rf (z u v w : E4) : E4 :=
  ![a (z 0) * deriv (deriv a) (z 0) * (u 0 * sdot v w - v 0 * sdot u w),
    deriv (deriv a) (z 0) / a (z 0) * w 0 * (u 0 * v 1 - v 0 * u 1) +
      deriv a (z 0) ^ 2 * (u 1 * sdot v w - v 1 * sdot u w),
    deriv (deriv a) (z 0) / a (z 0) * w 0 * (u 0 * v 2 - v 0 * u 2) +
      deriv a (z 0) ^ 2 * (u 2 * sdot v w - v 2 * sdot u w),
    deriv (deriv a) (z 0) / a (z 0) * w 0 * (u 0 * v 3 - v 0 * u 3) +
      deriv a (z 0) ^ 2 * (u 3 * sdot v w - v 3 * sdot u w)]

/-! ### Matrix data and screen frame -/

/-- `A(t) = a(t) I₃`. -/
noncomputable def matA (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := a t • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- `P(t) = a′(t) I₃`. -/
noncomputable def matP (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  deriv a t • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- `K(t) = −(a″(t)/a(t)) I₃`. -/
noncomputable def matK (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-(deriv (deriv a) t / a t)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Screen frame `E_i = a(t)⁻¹ e_i` at `z` (`t = z 0`). -/
noncomputable def scr (z : E4) (i : Fin 3) : E4 := (a (z 0))⁻¹ • ev i.succ

end CosmicFlrw

end SingularityLab.Geometry
