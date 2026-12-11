import SingularityLab.Geometry.C2Defs

/-!
# SG-17: the strict `C²` four-dimensional control metric — transparent data

On `E₄ = Fin 4 → ℝ` (standard basis `ev 0, …, ev 3`, `t = x⁰`) and the whole coordinate space:

  `a(t) = 1 + |t|³`,     `g = −dt² + a(t)² dx² + dy² + dz²`.

This file contains only the transparent data and the two facts **required to form the object**
`metric : LorentzMetricC2 E₄` (the `C²` regularity and the Lorentz signature of the same `g`).
The scalar regularity chain is proved here from scratch:
`d/dt (t|t|) = 2|t|` (two-sided at `0` by an `o(t)` bound), `|t|³ = t·(t|t|)`,
hence `d/dt |t|³ = 3t|t|` and `|t|³ ∈ C²`; and `|t|³ ∉ C³` at `0` (else `|t|` would be
differentiable at `0`).

The explicit candidates `Gam`, `DGam` (Christoffel map and its derivative), the curve `gam` and the
Ricci value `ric00` are transparent definitions only; the later file `C2Example` **proves** that the
objects constructed by the general `C²` layer from `g` equal them.  Nothing here asserts a property
of `Γ`, curvature, or geodesics.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace StrictC2

open ContinuousLinearMap Filter Topology Set Asymptotics

/-- The four-dimensional coordinate space. -/
abbrev E4 := Fin 4 → ℝ

/-- Standard basis vector. -/
def ev (i : Fin 4) : E4 := Pi.single i 1

/-- Scale factor `a(t) = 1 + |t|³`. -/
noncomputable def a (t : ℝ) : ℝ := 1 + |t| ^ 3

/-- `a'(t) = 3t|t|` (proved to be the derivative in `hasDerivAt_a`). -/
noncomputable def da (t : ℝ) : ℝ := 3 * t * |t|

/-- `a''(t) = 6|t|` (proved to be the derivative of `da` in `C2Example`). -/
noncomputable def dda (t : ℝ) : ℝ := 6 * |t|

/-- Coordinate bilinear form `(u, v) ↦ uⁱ vʲ`. -/
noncomputable def cf (i j : Fin 4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    (ContinuousLinearMap.proj j)

@[simp] theorem cf_apply (i j : Fin 4) (u v : E4) : cf i j u v = u i * v j := rfl

/-- **The metric** `g|_x = −dt² + a(x⁰)² dx² + dy² + dz²`. -/
noncomputable def g (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  -cf 0 0 + (a (x 0) ^ 2) • cf 1 1 + cf 2 2 + cf 3 3

theorem g_apply (x u v : E4) :
    g x u v = -(u 0 * v 0) + a (x 0) ^ 2 * (u 1 * v 1) + u 2 * v 2 + u 3 * v 3 := by
  simp only [g, add_apply, neg_apply, smul_apply, cf_apply, smul_eq_mul]

theorem a_pos (t : ℝ) : 0 < a t := by
  unfold a; positivity

/-! ### Scalar regularity of `|t|³` -/

theorem hasDerivAt_mulAbs (t : ℝ) : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h : (fun s : ℝ => s * |s|) =ᶠ[𝓝 t] fun s => -(s ^ 2) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]; ring
    have hd := (hasDerivAt_pow 2 t).neg
    rw [abs_of_neg ht]
    exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq h
  · subst ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_ (isLittleO_pow_id one_lt_two)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    simp [sq]
  · have h : (fun s : ℝ => s * |s|) =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]; ring
    have hd := hasDerivAt_pow 2 t
    rw [abs_of_pos ht]
    exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq h

theorem deriv_mulAbs : deriv (fun s : ℝ => s * |s|) = fun s => 2 * |s| :=
  funext fun t => (hasDerivAt_mulAbs t).deriv

theorem abs_cube_eq (s : ℝ) : |s| ^ 3 = s * (s * |s|) := by
  have : s * s = |s| * |s| := (abs_mul_abs_self s).symm
  calc |s| ^ 3 = (|s| * |s|) * |s| := by ring
    _ = (s * s) * |s| := by rw [this]
    _ = s * (s * |s|) := by ring

theorem hasDerivAt_absCube (t : ℝ) : HasDerivAt (fun s : ℝ => |s| ^ 3) (3 * t * |t|) t := by
  have h := (hasDerivAt_id t).mul (hasDerivAt_mulAbs t)
  have e : (fun s : ℝ => |s| ^ 3) = fun s => id s * (s * |s|) := funext fun s => abs_cube_eq s
  rw [e]
  exact h.congr_deriv (by simp; ring)

theorem deriv_absCube : deriv (fun s : ℝ => |s| ^ 3) = fun s => 3 * (s * |s|) :=
  funext fun t => (hasDerivAt_absCube t).deriv.trans (by ring)

theorem contDiff_mulAbs : ContDiff ℝ 1 (fun s : ℝ => s * |s|) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_mulAbs t).differentiableAt, by simp, ?_⟩
  rw [deriv_mulAbs]
  exact contDiff_zero.2 (continuous_const.mul continuous_abs)

/-- `|t|³` is `C²` on `ℝ`. -/
theorem contDiff_absCube : ContDiff ℝ 2 (fun s : ℝ => |s| ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_absCube t).differentiableAt, by simp, ?_⟩
  rw [deriv_absCube]
  exact contDiff_const.mul contDiff_mulAbs

theorem contDiffAt_deriv_of_succ {f : ℝ → ℝ} {x : ℝ} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  have h1 := (h.fderiv_right (m := n) le_rfl).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have e : (fun y => fderiv ℝ f y 1) = deriv f := funext fun y => fderiv_apply_one_eq_deriv
  rwa [e] at h1

/-- `|t|³` is **not** `C³` at `0` (on any neighbourhood of `0`). -/
theorem not_contDiffAt_absCube : ¬ ContDiffAt ℝ 3 (fun s : ℝ => |s| ^ 3) 0 := by
  intro h
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ => 3 * (s * |s|)) 0 := by
    rw [← deriv_absCube]; exact contDiffAt_deriv_of_succ (n := 2) h
  have h2 : ContDiffAt ℝ 2 (fun s : ℝ => s * |s|) 0 := by
    have := h1.const_smul (1 / 3 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [smul_eq_mul]; ring
  have h3 : ContDiffAt ℝ 1 (fun s : ℝ => 2 * |s|) 0 := by
    rw [← deriv_mulAbs]; exact contDiffAt_deriv_of_succ (n := 1) h2
  have h4 : DifferentiableAt ℝ (fun s : ℝ => 2 * |s|) 0 := h3.differentiableAt (by simp)
  have h5 : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 := by
    have := h4.const_mul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only; ring
  exact not_differentiableAt_abs_zero h5

/-! ### The two facts needed to form the metric object -/

theorem contDiff_a : ContDiff ℝ 2 a := contDiff_const.add contDiff_absCube

/-- The metric field is `C²` on the whole coordinate space. -/
theorem contDiff_g : ContDiff ℝ 2 g := by
  have h0 : ContDiff ℝ 2 (fun x : E4 => x 0) := contDiff_apply ℝ ℝ 0
  have hA : ContDiff ℝ 2 (fun x : E4 => a (x 0) ^ 2) := (contDiff_a.comp h0).pow 2
  exact ((contDiff_const.add (hA.smul contDiff_const)).add contDiff_const).add contDiff_const

/-- **Lorentz signature** at every point (`e₀ = ev 0`). -/
theorem isLorentzian_g (x : E4) : IsLorentzian (g x) := by
  have ha := a_pos (x 0)
  refine ⟨fun u v => by rw [g_apply, g_apply]; ring, ev 0, ?_, fun w hw hw0 => ?_⟩
  · rw [g_apply]; simp [ev]
  · rw [g_apply] at hw ⊢
    have h0 : w 0 = 0 := by simpa [ev] using hw
    rw [h0]
    by_contra hle
    push Not at hle
    have hA : 0 < a (x 0) ^ 2 := by positivity
    have q1 : a (x 0) ^ 2 * (w 1 * w 1) ≤ 0 := by
      nlinarith [mul_self_nonneg (w 2), mul_self_nonneg (w 3)]
    have r1 : w 1 * w 1 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hA hc]
    have r2 : w 2 * w 2 ≤ 0 := by
      nlinarith [mul_nonneg hA.le (mul_self_nonneg (w 1)), mul_self_nonneg (w 3)]
    have r3 : w 3 * w 3 ≤ 0 := by
      nlinarith [mul_nonneg hA.le (mul_self_nonneg (w 1)), mul_self_nonneg (w 2)]
    have h1 : w 1 = 0 := mul_self_eq_zero.1 (le_antisymm r1 (mul_self_nonneg _))
    have h2 : w 2 = 0 := mul_self_eq_zero.1 (le_antisymm r2 (mul_self_nonneg _))
    have h3 : w 3 = 0 := mul_self_eq_zero.1 (le_antisymm r3 (mul_self_nonneg _))
    exact hw0 (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])

/-- **The strict `C²` control metric** on the global coordinate domain `U = univ`. -/
noncomputable def metric : LorentzMetricC2 E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := g
  c2 := contDiff_g.contDiffOn
  lorentz := fun x _ => isLorentzian_g x

/-! ### Explicit candidates (proved equal to the constructed objects in `C2Example`) -/

/-- Christoffel candidate
`Γ(u,v) = (a a' u¹v¹, (a'/a)(u⁰v¹ + u¹v⁰), 0, 0)` at `t = x⁰`. -/
noncomputable def Gam (x u v : E4) : E4 :=
  ![a (x 0) * da (x 0) * (u 1 * v 1), da (x 0) / a (x 0) * (u 0 * v 1 + u 1 * v 0), 0, 0]

/-- Derivative candidate `(∂_d Γ)(u,v) = d⁰ ((a a')' u¹v¹, (a'/a)' (u⁰v¹ + u¹v⁰), 0, 0)`. -/
noncomputable def DGam (x d u v : E4) : E4 :=
  ![d 0 * (da (x 0) * da (x 0) + a (x 0) * dda (x 0)) * (u 1 * v 1),
    d 0 * ((dda (x 0) * a (x 0) - da (x 0) * da (x 0)) / a (x 0) ^ 2) * (u 0 * v 1 + u 1 * v 0),
    0, 0]

/-- The control curve `γ(s) = s e₀`. -/
noncomputable def gam (s : ℝ) : E4 := s • ev 0

/-- The expected value `−a''(t)/a(t) = −6|t|/(1+|t|³)`. -/
noncomputable def ric00 (t : ℝ) : ℝ := -(6 * |t|) / (1 + |t| ^ 3)

end StrictC2

end SingularityLab.Geometry
