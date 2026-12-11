import SingularityLab.Geometry.C2ChartDefs
import SingularityLab.Geometry.C2ExampleDefs

/-!
# SG-18: the strict `C³` shear `Φ(t,x,y,z) = (t, x + h(t), y, z)`, `h(t) = t|t|³`

Transparent data and finite-order regularity for the two controls of the contract (§5).  On
`E₄ = Fin 4 → ℝ`:

* `h t = t|t|³`, with `h' = 4|t|³`, `h'' = 12t|t|`, `h''' = 24|t|`; `h ∈ C³` and `h ∉ C⁴` at `0`
  (reusing the SG-17 scalar tools `|t|³ ∈ C² ∖ C³`; nothing is re-proved);
* `Φ y = y + h(y₀)·e₁`: `Φ ∈ C³`, `Φ ∉ C⁴` at the origin, and its derivative at `y` is the
  triangular shear `L_y u = u + h'(y₀)u₀ e₁` with the explicit two-sided inverse
  `L_y⁻¹ w = w − h'(y₀)w₀ e₁`; the global inverse `Ψ y = y − h(y₀)e₁` is given as a control only
  (the general covariance theorem never consumes a global inverse);
* `D²Φ_y(u,v) = h''(y₀)u₀v₀ e₁` (symmetric) and the control curve
  `c(s) = s e₀ − h(s) e₁` with `Φ ∘ c = s e₀`, `c' = e₀ − h'(s)e₁`, `DΦ_{c(s)}c'(s) = e₀`.

No metric, connection, curvature or geodesic statement is made here; the two controls
(`C3ShearFlat`, `C3ShearStrict`) prove those from the general theorems of `C2Chart`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Asymptotics

namespace Shear

abbrev E4 := StrictC2.E4

/-- Standard basis vector (the SG-17 control basis). -/
def ev (i : Fin 4) : E4 := StrictC2.ev i

/-- The shear profile `h(t) = t|t|³`. -/
noncomputable def h (t : ℝ) : ℝ := t * |t| ^ 3

/-- `h'(t) = 4|t|³`. -/
noncomputable def dh (t : ℝ) : ℝ := 4 * |t| ^ 3

/-- `h''(t) = 12t|t|`. -/
noncomputable def ddh (t : ℝ) : ℝ := 12 * (t * |t|)

/-- `h'''(t) = 24|t|`. -/
noncomputable def dddh (t : ℝ) : ℝ := 24 * |t|

theorem hasDerivAt_h (t : ℝ) : HasDerivAt h (dh t) t := by
  have hsq : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  have := (hasDerivAt_id t).mul (StrictC2.hasDerivAt_absCube t)
  refine this.congr_deriv ?_
  show 1 * |t| ^ 3 + t * (3 * t * |t|) = 4 * |t| ^ 3
  calc 1 * |t| ^ 3 + t * (3 * t * |t|) = |t| ^ 3 + 3 * (t * t) * |t| := by ring
    _ = |t| ^ 3 + 3 * (|t| * |t|) * |t| := by rw [hsq]
    _ = 4 * |t| ^ 3 := by ring

theorem deriv_h : deriv h = fun t => 4 * |t| ^ 3 :=
  funext fun t => (hasDerivAt_h t).deriv

theorem hasDerivAt_dh (t : ℝ) : HasDerivAt dh (ddh t) t := by
  have := (StrictC2.hasDerivAt_absCube t).const_mul 4
  refine this.congr_deriv ?_
  show 4 * (3 * t * |t|) = 12 * (t * |t|)
  ring

theorem deriv_dh : deriv dh = ddh :=
  funext fun t => (hasDerivAt_dh t).deriv

theorem hasDerivAt_ddh (t : ℝ) : HasDerivAt ddh (dddh t) t := by
  have := (StrictC2.hasDerivAt_mulAbs t).const_mul 12
  refine this.congr_deriv ?_
  show 12 * (2 * |t|) = 24 * |t|
  ring

theorem deriv_ddh : deriv ddh = fun t => 24 * |t| :=
  funext fun t => (hasDerivAt_ddh t).deriv

/-- `h ∈ C³`. -/
theorem contDiff_h : ContDiff ℝ 3 h := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_h t).differentiableAt, by simp, ?_⟩
  rw [deriv_h]
  exact contDiff_const.mul StrictC2.contDiff_absCube

/-- `h` is not `C⁴` at `0`. -/
theorem not_contDiffAt_four_h : ¬ ContDiffAt ℝ 4 h 0 := by
  intro hh
  have h1 : ContDiffAt ℝ 3 (deriv h) 0 := StrictC2.contDiffAt_deriv_of_succ (n := 3) hh
  rw [deriv_h] at h1
  have h2 : ContDiffAt ℝ 3 (fun t : ℝ => |t| ^ 3) 0 := by
    have h3 := h1.const_smul (1 / 4 : ℝ)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]; ring
  exact StrictC2.not_contDiffAt_absCube h2

/-! ### The shear map and its derivative -/

/-- The shear `Φ(t,x,y,z) = (t, x + h(t), y, z)`. -/
noncomputable def Phi (y : E4) : E4 := y + (h (y 0)) • ev 1

/-- The global inverse `Ψ(t,x,y,z) = (t, x − h(t), y, z)` (control only). -/
noncomputable def Psi (y : E4) : E4 := y - (h (y 0)) • ev 1

/-- The `0`-th coordinate functional. -/
noncomputable def P0 : E4 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)

theorem P0_apply (u : E4) : P0 u = u 0 := rfl

/-- The shear part `u ↦ (u₀ • e₁)` of the derivative. -/
noncomputable def K : E4 →L[ℝ] E4 := P0.smulRight (ev 1)

/-- The derivative of `Φ` at `y`: `L_y u = u + h'(y₀)u₀ e₁`. -/
noncomputable def L (y : E4) : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 + (dh (y 0)) • K

/-- Its explicit inverse `L_y⁻¹ w = w − h'(y₀)w₀ e₁`. -/
noncomputable def Linv (y : E4) : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 - (dh (y 0)) • K

@[simp] theorem ev_zero : (ev 0 : E4) 0 = 1 := by simp [ev, StrictC2.ev]

@[simp] theorem ev_one_zero : (ev 1 : E4) 0 = 0 := by simp [ev, StrictC2.ev]

@[simp] theorem K_apply (u : E4) : K u = (u 0) • ev 1 := by
  simp [K, P0, ContinuousLinearMap.smulRight_apply]

theorem toSpan_comp (c : ℝ) (f : E4 →L[ℝ] ℝ) : toSpanSingleton ℝ c ∘SL f = c • f := by
  ext u
  simp [toSpanSingleton_apply, smul_apply, mul_comm]

theorem smul_smulRight (c : ℝ) (f : E4 →L[ℝ] ℝ) (v : E4) :
    (c • f).smulRight v = c • f.smulRight v := by
  ext u i
  simp [smul_apply, ContinuousLinearMap.smulRight_apply]; ring

/-- The coordinate composition `z ↦ h(z₀)` has the expected derivative. -/
theorem hasFDerivAt_h_apply (y : E4) :
    HasFDerivAt (fun z : E4 => h (z 0)) ((dh (y 0)) • P0) y := by
  have h1 : HasFDerivAt h (toSpanSingleton ℝ (dh (y 0))) (y 0) :=
    (hasDerivAt_h (y 0)).hasFDerivAt
  have h0 : HasFDerivAt (fun w : E4 => w 0) (P0 : E4 →L[ℝ] ℝ) y :=
    (P0 : E4 →L[ℝ] ℝ).hasFDerivAt
  have h2 := h1.comp y h0
  rw [toSpan_comp] at h2
  simpa [Function.comp_def, P0] using h2

theorem L_apply (y u : E4) : L y u = u + (dh (y 0) * u 0) • ev 1 := by
  rw [L, add_apply, ContinuousLinearMap.id_apply, smul_apply, K_apply,
    ← smul_smul]

theorem Linv_apply (y w : E4) : Linv y w = w - (dh (y 0) * w 0) • ev 1 := by
  rw [Linv, sub_apply, ContinuousLinearMap.id_apply, smul_apply, K_apply,
    ← smul_smul]

theorem Linv_L_apply (y w : E4) : Linv y (L y w) = w := by
  ext i
  fin_cases i <;> simp [L_apply, Linv_apply, ev, StrictC2.ev]

theorem L_Linv_apply (y u : E4) : L y (Linv y u) = u := by
  ext i
  fin_cases i <;> simp [L_apply, Linv_apply, ev, StrictC2.ev]

/-- The shear derivative is invertible at every point (explicit two-sided inverse). -/
theorem invertible_L (y : E4) : (L y).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (L y) (Linv y) (fun w => Linv_L_apply y w)
    (fun u => L_Linv_apply y u), rfl⟩

/-- `Φ ∈ C³`. -/
theorem contDiff_Phi : ContDiff ℝ 3 Phi := by
  have h1 : ContDiff ℝ 3 (fun y : E4 => h (y 0)) := by
    have := contDiff_h.comp (contDiff_apply ℝ ℝ (0 : Fin 4))
    simpa [Function.comp_def] using this
  exact contDiff_id.add (h1.smul_const (ev 1))

/-- `Φ` is not `C⁴` at the origin. -/
theorem not_contDiffAt_four_Phi : ¬ ContDiffAt ℝ 4 Phi 0 := by
  intro hh
  have hline : ContDiff ℝ 4 (fun t : ℝ => t • ev 0) := contDiff_id.smul_const (ev 0)
  have hcomp : ContDiffAt ℝ 4 (fun t : ℝ => Phi (t • ev 0)) 0 := by
    have h0 : ContDiffAt ℝ 4 Phi ((fun t : ℝ => t • ev 0) 0) := by simpa using hh
    have := h0.comp 0 hline.contDiffAt
    simpa [Function.comp_def] using this
  have heq : (fun t : ℝ => (Phi (t • ev 0) : E4) 1) = fun t : ℝ => h t := by
    funext t
    simp [Phi, ev, StrictC2.ev]
  have h1 : ContDiffAt ℝ 4 (fun t : ℝ => (Phi (t • ev 0) : E4) 1) 0 := by
    have := ((ContinuousLinearMap.proj (1 : Fin 4) : E4 →L[ℝ] ℝ)).contDiff.contDiffAt.comp 0 hcomp
    simpa [Function.comp_def] using this
  rw [heq] at h1
  exact not_contDiffAt_four_h h1

theorem hasFDerivAt_Phi (y : E4) : HasFDerivAt Phi (L y) y := by
  have h1 : HasFDerivAt (fun z : E4 => (h (z 0)) • ev 1) (((dh (y 0)) • P0).smulRight (ev 1)) y :=
    (hasFDerivAt_h_apply y).smul_const (ev 1)
  have h2 := (hasFDerivAt_id y : HasFDerivAt (id : E4 → E4) (ContinuousLinearMap.id ℝ E4) y).add h1
  refine h2.congr_fderiv ?_
  rw [smul_smulRight]
  simp [L, K]

theorem fderiv_Phi (y : E4) : fderiv ℝ Phi y = L y := (hasFDerivAt_Phi y).fderiv

theorem phi_invertible (y : E4) : (fderiv ℝ Phi y).IsInvertible := by
  rw [fderiv_Phi]; exact invertible_L y

/-! ### Second derivative -/

/-- The second-derivative candidate of the shear `u v ↦ h''(y₀)u₀v₀ e₁`. -/
noncomputable def D2 (y : E4) : E4 →L[ℝ] E4 →L[ℝ] E4 :=
  ((ddh (y 0)) • P0).smulRight K

theorem hasFDerivAt_L (y : E4) : HasFDerivAt L (D2 y) y := by
  have hproj : HasFDerivAt (fun z : E4 => dh (z 0)) ((ddh (y 0)) • P0) y := by
    have h1 : HasFDerivAt dh (toSpanSingleton ℝ (ddh (y 0))) (y 0) :=
      (hasDerivAt_dh (y 0)).hasFDerivAt
    have h0 : HasFDerivAt (fun w : E4 => w 0) (P0 : E4 →L[ℝ] ℝ) y :=
      (P0 : E4 →L[ℝ] ℝ).hasFDerivAt
    have h2 := h1.comp y h0
    rw [toSpan_comp] at h2
    simpa [Function.comp_def, P0] using h2
  have h1 : HasFDerivAt (fun z : E4 => (dh (z 0)) • K) (D2 y) y := hproj.smul_const K
  have := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E4) y).add h1
  refine this.congr_fderiv ?_
  simp [D2]

theorem fderiv_L (y : E4) : fderiv ℝ L y = D2 y := (hasFDerivAt_L y).fderiv

/-- The second derivative of `Φ` in explicit form. -/
theorem fderiv_fderiv_Phi_apply (y u v : E4) :
    fderiv ℝ (fderiv ℝ Phi) y u v = (ddh (y 0) * u 0 * v 0) • ev 1 := by
  have hev : fderiv ℝ (fderiv ℝ Phi) = fderiv ℝ L := by
    rw [show fderiv ℝ Phi = L from funext fderiv_Phi]
  rw [hev, fderiv_L, D2]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, K_apply, P0_apply, smul_smul,
    smul_eq_mul, mul_assoc]


theorem D2Phi_symm (y u v : E4) :
    fderiv ℝ (fderiv ℝ Phi) y u v = fderiv ℝ (fderiv ℝ Phi) y v u := by
  rw [fderiv_fderiv_Phi_apply, fderiv_fderiv_Phi_apply]
  congr 1
  ring

/-! ### The control curve `c(s) = s e₀ − h(s) e₁` -/

/-- The control curve. -/
noncomputable def c (s : ℝ) : E4 := s • ev 0 - (h s) • ev 1

theorem hasDerivAt_c (s : ℝ) : HasDerivAt c (ev 0 - (dh s) • ev 1) s := by
  have h1 : HasDerivAt (fun t : ℝ => t • (ev 0 : E4)) (ev 0) s := by
    simpa using (hasDerivAt_id s).smul_const (ev 0)
  have h2 : HasDerivAt (fun t : ℝ => (h t) • (ev 1 : E4)) ((dh s) • ev 1) s :=
    (hasDerivAt_h s).smul_const (ev 1)
  exact h1.sub h2

theorem deriv_c : deriv c = fun s => ev 0 - (dh s) • ev 1 :=
  funext fun s => (hasDerivAt_c s).deriv

theorem c_zero (s : ℝ) : (c s) 0 = s := by simp [c, ev, StrictC2.ev]

theorem deriv_c_zero (s : ℝ) : (deriv c s) 0 = 1 := by
  rw [deriv_c]; simp [ev, StrictC2.ev]

theorem contDiff_c : ContDiff ℝ 3 c := by
  have h1 : ContDiff ℝ 3 (fun s : ℝ => (h s) • ev 1) := contDiff_h.smul_const (ev 1)
  exact (contDiff_id.smul_const (ev 0)).sub h1

/-- `Φ` undoes the shear along the control curve. -/
theorem Phi_c (s : ℝ) : Phi (c s) = s • ev 0 := by
  have h1 : (c s) 0 = s := c_zero s
  rw [Phi, h1, c]
  abel

/-- The derivative of `Φ` along the control curve sends `c'` to `e₀`. -/
theorem deriv_Phi_at_c (s : ℝ) : fderiv ℝ Phi (c s) (deriv c s) = ev 0 := by
  have h0 : (c s) 0 = s := c_zero s
  have h1 : (deriv c s) 0 = 1 := by
    rw [deriv_c]; simp [ev, StrictC2.ev]
  rw [fderiv_Phi, L_apply, h0, h1, deriv_c]
  simp only [mul_one]
  abel

end Shear

end SingularityLab.Geometry
