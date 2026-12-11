import SingularityLab.Geometry.PlaneWaveGeodesic
import SingularityLab.Geometry.TrappedSurface

/-!
# SG-13 A: the contracting power-law FLRW model `S₂` (transparent definitions)

Coordinates on `E4 = Fin 4 → ℝ` are `(0, 1, 2, 3) = (τ, x¹, x², x³)` (time first, as in
`Minkowski.E4`).  The metric on **all** of `E4` is

  `g|_z(V, W) = −e^{2τ} V⁰W⁰ + e^{4τ} (V¹W¹ + V²W² + V³W³)`,

i.e. `g = −e^{2τ} dτ² + e^{4τ} d𝐱²`.  With the cosmic clock `T = −e^{τ} < 0` one has
`dT = −e^{τ} dτ`, hence `g = −dT² + T⁴ d𝐱²`: a spatially flat FLRW metric with scale factor
`a(T) = T²` on `T ∈ (−∞, 0)`, contracting towards `T = 0⁻`.

The time orientation is the constant field `−∂_τ` (`g(−∂_τ, −∂_τ) = −e^{2τ} < 0`); future
vectors therefore have `V⁰ < 0`, i.e. `T` increases towards the future.

This file contains only the **data** of the model and the three facts needed to build the
space-time structure (`LorentzMetric` needs the Lorentz signature and smoothness of `g`,
`globalSpacetime` needs the timelike field): no curvature, no geodesic, no causal, no
trapped-surface or average statement is assumed or stored anywhere.  The space-time `spacetime` is
the library wrapper `LorentzMetric.globalSpacetime` (single global chart `refl`).

Further transparent data, used by later files and nowhere asserted to have any property here:
* `clock` (`T = −e^{τ}`), `sphere r = {τ = 0, |𝐱|² = r²}`;
* the stereographic parametrisations `stPhi σ r`, their inverses `stPsi σ r` and domains
  `stU σ r` (`σ = ±1`), the explicit null normal fields `kOut r`, `kIn r`;
* the explicit Christoffel/curvature candidates `Gam`, `DGam`, `Rf` and the coordinate matrices
  `gMat`, `ginvMat` (the later files **prove** that the constructed objects equal them);
* the local control curve `ctrlG s = (log(−s), 0, 0, 0)`.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace Flrw

open ContinuousLinearMap Set
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply)

/-- Spatial Euclidean product `V¹W¹ + V²W² + V³W³`. -/
def sdot (V W : E4) : ℝ := V 1 * W 1 + V 2 * W 2 + V 3 * W 3

/-- **The metric** `g|_z = −e^{2τ} dτ² + e^{4τ} (dx¹² + dx²² + dx³²)`. -/
noncomputable def g (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (-Real.exp (2 * z 0)) • cf 0 0 + Real.exp (4 * z 0) • (cf 1 1 + cf 2 2 + cf 3 3)

theorem g_apply (z V W : E4) :
    g z V W = -Real.exp (2 * z 0) * (V 0 * W 0) + Real.exp (4 * z 0) * sdot V W := by
  simp only [g, add_apply, smul_apply, cf_apply, smul_eq_mul, sdot]

theorem g_symm (z : E4) : IsSymmForm (g z) := fun V W => by
  rw [g_apply, g_apply]; simp only [sdot]; ring

theorem sdot_self_nonneg (V : E4) : 0 ≤ sdot V V := by
  simp only [sdot]; nlinarith [mul_self_nonneg (V 1), mul_self_nonneg (V 2), mul_self_nonneg (V 3)]

/-- **Lorentz signature** (definition `IsLorentzian`, with `e₀ = ∂_τ`). -/
theorem isLorentzian_g (z : E4) : IsLorentzian (g z) := by
  refine ⟨g_symm z, ev 0, ?_, fun w hw hw0 => ?_⟩
  · rw [g_apply]; simp [ev, sdot, Real.exp_pos]
  · rw [g_apply] at hw ⊢
    have h0 : w 0 = 0 := by
      have he := Real.exp_pos (2 * z 0)
      have e0 : sdot (ev 0) w = 0 := by simp [ev, sdot]
      have e1 : (ev 0 : E4) 0 = 1 := by simp [ev]
      rw [e0, e1, mul_zero, add_zero, one_mul, neg_mul, neg_eq_zero] at hw
      exact (mul_eq_zero.1 hw).resolve_left he.ne'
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
    have := Real.exp_pos (4 * z 0)
    nlinarith

theorem contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 0) := contDiff_apply ℝ ℝ 0
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => -Real.exp (2 * z 0)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul h0)).neg
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => Real.exp (4 * z 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul h0)
  exact (hA.smul contDiff_const).add (hB.smul contDiff_const)

/-- **The FLRW Lorentz metric** on the global coordinate domain `U = univ`. -/
noncomputable def metric : LorentzMetric E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := g
  smooth := contDiff_g.contDiffOn
  lorentz := fun z _ => isLorentzian_g z

/-- The time-orientation field `−∂_τ` (constant). -/
noncomputable def tf (_z : E4) : E4 := -ev 0

theorem g_tf_tf (z : E4) : g z (tf z) (tf z) = -Real.exp (2 * z 0) := by
  rw [g_apply]; simp [tf, ev, sdot]

/-- **The space-time `S₂`**: single global chart, time orientation `−∂_τ`. -/
noncomputable def spacetime : LorentzSpacetime E4 E4 :=
  metric.globalSpacetime rfl tf continuous_const fun y => by
    show g y (tf y) (tf y) < 0
    rw [g_tf_tf]; exact neg_neg_of_pos (Real.exp_pos _)

/-- The cosmic clock `T = −e^{τ}` (`T < 0`; `g = −dT² + T⁴ d𝐱²`). -/
noncomputable def clock (x : E4) : ℝ := -Real.exp (x 0)

/-- The round sphere `{τ = 0, |𝐱|² = r²}` (cosmic time `T = −1`). -/
def sphere (r : ℝ) : Set E4 := {x | x 0 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = r ^ 2}

/-! ### Stereographic parametrisations of `sphere r` -/

/-- `1 + |y|²`. -/
noncomputable def stQ (y : LorentzSpacetime.F2) : ℝ := 1 + y 0 ^ 2 + y 1 ^ 2

/-- Stereographic parametrisation (`σ = 1`: misses `(0,0,0,r)`; `σ = −1`: misses `(0,0,0,−r)`). -/
noncomputable def stPhi (σ r : ℝ) (y : LorentzSpacetime.F2) : E4 :=
  ![0, 2 * r * y 0 / stQ y, 2 * r * y 1 / stQ y, σ * r * (y 0 ^ 2 + y 1 ^ 2 - 1) / stQ y]

/-- Its inverse (stereographic projection). -/
noncomputable def stPsi (σ r : ℝ) (x : E4) : LorentzSpacetime.F2 :=
  !₂[x 1 / (r - σ * x 3), x 2 / (r - σ * x 3)]

/-- The open set covered by `stPhi σ r` (in the sphere). -/
def stU (σ r : ℝ) : Set E4 := {x | σ * x 3 < r}

/-- Outward null normal `(−1, 𝐱/r)` at a point of `sphere r`. -/
noncomputable def kOut (r : ℝ) (x : E4) : E4 := ![-1, x 1 / r, x 2 / r, x 3 / r]

/-- Inward null normal `(−½, −𝐱/(2r))` (`g(kOut, kIn) = −1` on `sphere r`). -/
noncomputable def kIn (r : ℝ) (x : E4) : E4 := ![-1 / 2, -(x 1 / (2 * r)), -(x 2 / (2 * r)),
  -(x 3 / (2 * r))]

/-! ### Explicit candidates (proved equal to the constructed objects later) -/

/-- Christoffel candidate: `Γ⁰(a,b) = a⁰b⁰ + 2e^{2τ} 𝐚·𝐛`, `Γⁱ(a,b) = 2(a⁰bⁱ + aⁱb⁰)`. -/
noncomputable def Gam (z a b : E4) : E4 :=
  ![a 0 * b 0 + 2 * Real.exp (2 * z 0) * sdot a b, 2 * (a 0 * b 1 + a 1 * b 0),
    2 * (a 0 * b 2 + a 2 * b 0), 2 * (a 0 * b 3 + a 3 * b 0)]

/-- Derivative candidate `(∂_d Γ)(a, b) = (4e^{2τ} d⁰ 𝐚·𝐛, 0, 0, 0)`. -/
noncomputable def DGam (z d a b : E4) : E4 :=
  ![4 * Real.exp (2 * z 0) * d 0 * sdot a b, 0, 0, 0]

/-- Curvature candidate `R(u,v)w`. -/
noncomputable def Rf (z u v w : E4) : E4 :=
  ![2 * Real.exp (2 * z 0) * (u 0 * sdot v w - v 0 * sdot u w),
    2 * w 0 * (u 0 * v 1 - v 0 * u 1) + 4 * Real.exp (2 * z 0) * (sdot v w * u 1 - sdot u w * v 1),
    2 * w 0 * (u 0 * v 2 - v 0 * u 2) + 4 * Real.exp (2 * z 0) * (sdot v w * u 2 - sdot u w * v 2),
    2 * w 0 * (u 0 * v 3 - v 0 * u 3) + 4 * Real.exp (2 * z 0) * (sdot v w * u 3 - sdot u w * v 3)]

/-- Coordinate matrix `(g_ab) = g(∂_a, ∂_b)`. -/
noncomputable def gMat (z : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => g z (ev a) (ev b)

/-- Inverse candidate `diag(−e^{−2τ}, e^{−4τ}, e^{−4τ}, e^{−4τ})`. -/
noncomputable def ginvMat (z : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (-2 * z 0), Real.exp (-4 * z 0), Real.exp (-4 * z 0),
    Real.exp (-4 * z 0)]

/-! ### A local control curve -/

/-- `G(s) = (log(−s), 0, 0, 0)`, considered on `s < 0` (a unit future timelike geodesic there). -/
noncomputable def ctrlG (s : ℝ) : E4 := ![Real.log (-s), 0, 0, 0]

end Flrw

end SingularityLab.Geometry
