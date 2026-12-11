import SingularityLab.Geometry.FlrwCurvature
import SingularityLab.Geometry.NullNormalPair
import SingularityLab.Geometry.ClassicalHP

/-!
# SG-13 D: the actual trapped unit sphere of `S₂` and the radius-`1/4` negative control

`sphere r = {τ = 0, |𝐱|² = r²}` (cosmic time `T = −1`).

* `sphere_nonempty`, `isCompact_sphere`.
* Stereographic patches `stPatch σ r` (`σ = ±1`, `V = ℝ²`, chart `refl`): smooth, spacelike
  (`|Dφ(u)|² = 4r²|u|²/(1+|y|²)²`, from the explicit derivative `fderiv_stPhi`), with the actual
  image identity and continuous inverse; `isSpacelikeSubmanifold_sphere` (every point is covered).
* For an **arbitrary** spacelike patch `P` of `sphere r` (any parametrisation, any open `V`):
  `patch_d0`, `patch_dd0`, `patch_sdot_d`, `patch_second` (`τ ∘ φ ≡ 0`, `|φ|² ≡ r²` differentiated
  once and twice); `secondFF_diag` (the actual second fundamental form from the parametrisation and
  the constructed `Γ`, `II_k(u,u) = −2k⁰|Du|² + 𝐤·D²φ(u,u)`); `null_normal_cases` (every null
  normal is a multiple of `kOut` or `kIn`, by the library `null_normal_dichotomy`).
* `normal_trace`: for every null normal `k` and **every** induced-orthonormal pair `u`,
  `Σᵢ II_k(uᵢ,uᵢ) = −4k⁰ − 2(𝐤·𝐱)/r²`; `future_null_normal_trace`: for future `k` (`λ = −k⁰ > 0`)
  the trace is `λ(4 − 2/r)` (outward) or `λ(4 + 2/r)` (inward), i.e. the expansions are
  `θ = λ(−4 ± 2/r)`; at `r = 1`: `−2λ`, `−6λ`.
* `isTrappedPatch_one` (every patch of the unit sphere), `isClosedTrappedSurface_one`,
  `hpTrappingCondition` (first branch of the original HP alternative).
* Negative control `r = 1/4`: `quarter_bad` (the actual outward future null normal `kOut` and an
  actual orthonormal pair with trace `−4`, i.e. outward expansion `+4`), `not_isTrappedPatch_quarter`
  (no patch with a point is trapped), `not_isClosedTrappedSurface_quarter`.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace Flrw

open ContinuousLinearMap Filter Topology Set
open Minkowski (E4 ev)
open PlaneWave (refl_mem_atlas)
open LorentzSpacetime (F2)

/-! ### The sphere -/

theorem sphere_nonempty (r : ℝ) (_hr : 0 ≤ r) : (sphere r).Nonempty :=
  ⟨![0, r, 0, 0], by simp [sphere]⟩

theorem sphere_sq_le {r : ℝ} {x : E4} (hx : x ∈ sphere r) (i : Fin 4) : x i ^ 2 ≤ r ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  fin_cases i <;> simp [h0] <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3),
    sq_nonneg r]

theorem isCompact_sphere (r : ℝ) : IsCompact (sphere r) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h0 : Continuous fun x : E4 => x 0 := continuous_apply 0
    have h1 : Continuous fun x : E4 => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by fun_prop
    exact (isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|r|, fun x hx => (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2 fun i => ?_⟩
    rw [Real.norm_eq_abs]
    exact sq_le_sq.1 (sphere_sq_le hx i)

/-! ### Stereographic patches -/

theorem stQ_pos (y : F2) : 0 < stQ y := by unfold stQ; positivity

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun y : F2 => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_stQ : ContDiff ℝ (⊤ : ℕ∞) stQ :=
  (contDiff_const.add ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2)

theorem contDiff_stPhi (σ r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stPhi σ r) := by
  have hq0 : ∀ y, stQ y ≠ 0 := fun y => (stQ_pos y).ne'
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact (contDiff_const.mul (contDiff_coord 0)).div contDiff_stQ hq0
  · exact (contDiff_const.mul (contDiff_coord 1)).div contDiff_stQ hq0
  · exact (contDiff_const.mul (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2) |>.sub
      contDiff_const)).div contDiff_stQ hq0

/-- `y·u`. -/
noncomputable def ydot (y u : F2) : ℝ := y 0 * u 0 + y 1 * u 1

/-- The explicit derivative of `stPhi σ r` at `y` in direction `u`. -/
noncomputable def stD (σ r : ℝ) (y u : F2) : E4 :=
  ![0, (2 * r * u 0 * stQ y - 2 * r * y 0 * (2 * ydot y u)) / stQ y ^ 2,
    (2 * r * u 1 * stQ y - 2 * r * y 1 * (2 * ydot y u)) / stQ y ^ 2,
    (σ * r * (2 * ydot y u) * stQ y - σ * r * (y 0 ^ 2 + y 1 ^ 2 - 1) * (2 * ydot y u)) /
      stQ y ^ 2]

theorem line_coord (y u : F2) (s : ℝ) (i : Fin 2) : (y + s • u) i = y i + s * u i := by simp

theorem hasDerivAt_stQ_line (y u : F2) :
    HasDerivAt (fun s : ℝ => stQ (y + s • u)) (2 * ydot y u) 0 := by
  have e : (fun s : ℝ => stQ (y + s • u)) =
      fun s => 1 + (y 0 + s * u 0) ^ 2 + (y 1 + s * u 1) ^ 2 := by
    funext s; simp only [stQ, line_coord]
  rw [e]
  have h := (((PlaneWave.hasDerivAt_affine (y 0) (u 0)).pow 2).const_add 1).add
    ((PlaneWave.hasDerivAt_affine (y 1) (u 1)).pow 2)
  refine h.congr_deriv ?_
  simp [ydot]; ring

theorem stQ_line_zero (y u : F2) : stQ (y + (0 : ℝ) • u) = stQ y := by simp

theorem hasDerivAt_stPhi_line (σ r : ℝ) (y u : F2) :
    HasDerivAt (fun s : ℝ => stPhi σ r (y + s • u)) (stD σ r y u) 0 := by
  have hq := hasDerivAt_stQ_line y u
  have hq0 : stQ (y + (0 : ℝ) • u) ≠ 0 := (stQ_pos _).ne'
  have a0 := PlaneWave.hasDerivAt_affine (y 0) (u 0)
  have a1 := PlaneWave.hasDerivAt_affine (y 1) (u 1)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => 2 * r * (y + s • u) 0 / stQ (y + s • u)) _ 0
    simp only [line_coord]
    have h := (a0.const_mul (2 * r)).div hq hq0
    refine h.congr_deriv ?_
    simp [stD]
  · show HasDerivAt (fun s : ℝ => 2 * r * (y + s • u) 1 / stQ (y + s • u)) _ 0
    simp only [line_coord]
    have h := (a1.const_mul (2 * r)).div hq hq0
    refine h.congr_deriv ?_
    simp [stD]
  · show HasDerivAt (fun s : ℝ =>
      σ * r * ((y + s • u) 0 ^ 2 + (y + s • u) 1 ^ 2 - 1) / stQ (y + s • u)) _ 0
    simp only [line_coord]
    have hn := ((((a0.pow 2).add (a1.pow 2)).sub_const 1).const_mul (σ * r))
    have h := hn.div hq hq0
    refine h.congr_deriv ?_
    simp [stD, ydot]
    ring

/-- **The explicit derivative of the stereographic parametrisation.** -/
theorem fderiv_stPhi (σ r : ℝ) (y u : F2) : fderiv ℝ (stPhi σ r) y u = stD σ r y u :=
  (hasDerivAt_line ((contDiff_stPhi σ r).differentiable (by simp) y) u).unique
    (hasDerivAt_stPhi_line σ r y u)

theorem stD_sq (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    sdot (stD σ r y u) (stD σ r y u) = 4 * r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) / stQ y ^ 2 := by
  have hq := (stQ_pos y).ne'
  rcases hσ with rfl | rfl <;> simp only [sdot, stD, ydot] <;> simp <;> unfold stQ at hq ⊢ <;>
    field_simp <;> ring

theorem stPhi_zero (σ r : ℝ) (y : F2) : stPhi σ r y 0 = 0 := rfl

/-- **The stereographic parametrisation is spacelike.** -/
theorem stPhi_spacelike (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (y u : F2) (hu : u ≠ 0) :
    0 < g (stPhi σ r y) (fderiv ℝ (stPhi σ r) y u) (fderiv ℝ (stPhi σ r) y u) := by
  rw [fderiv_stPhi, g_apply, stPhi_zero, stD_sq σ r hσ]
  have hd0 : stD σ r y u 0 = 0 := rfl
  rw [hd0]
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i
    · simp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    · simp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hq := stQ_pos y
  simp only [mul_zero, Real.exp_zero, one_mul, zero_add]
  positivity

theorem stPhi_mem (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (y : F2) :
    stPhi σ r y ∈ sphere r ∩ stU σ r := by
  have hq := stQ_pos y
  unfold stQ at hq
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · rcases hσ with rfl | rfl <;> simp [stPhi, stQ] <;> field_simp <;> ring
  · rcases hσ with rfl | rfl <;> simp [stPhi, stQ, stU]
    · rw [div_lt_iff₀ hq]; nlinarith
    · rw [neg_div, neg_neg, div_lt_iff₀ hq]; nlinarith

theorem stPhi_stPsi (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) {x : E4} (hx : x ∈ sphere r)
    (hxU : x ∈ stU σ r) : stPhi σ r (stPsi σ r x) = x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hxU' : σ * x 3 < r := hxU
  have hd : r - σ * x 3 ≠ 0 := by linarith
  ext i
  fin_cases i
  · simp [stPhi, hx0]
  all_goals rcases hσ with rfl | rfl <;> simp [stPhi, stPsi, stQ] at hd ⊢ <;> field_simp
  · linear_combination (-(x 1)) * hx1
  · linear_combination (-(x 1)) * hx1
  · linear_combination (-(x 2)) * hx1
  · linear_combination (-(x 2)) * hx1
  · linear_combination (r - x 3) * hx1
  · linear_combination (-(r + x 3)) * hx1

theorem stPhi_den (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    r - σ * stPhi σ r y 3 = 2 * r / stQ y := by
  have hq := (stQ_pos y).ne'
  rcases hσ with rfl | rfl <;> simp [stPhi] <;> unfold stQ at hq ⊢ <;> field_simp <;> ring

theorem stPsi_stPhi (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (y : F2) :
    stPsi σ r (stPhi σ r y) = y := by
  have hq := (stQ_pos y).ne'
  have hden := stPhi_den σ r hσ y
  ext i
  fin_cases i
  · show stPhi σ r y 1 / (r - σ * stPhi σ r y 3) = y 0
    rw [hden]; simp [stPhi]; field_simp
  · show stPhi σ r y 2 / (r - σ * stPhi σ r y 3) = y 1
    rw [hden]; simp [stPhi]; field_simp

theorem isOpen_stU (σ r : ℝ) : IsOpen (stU σ r) :=
  isOpen_lt (continuous_const.mul (continuous_apply 3)) continuous_const

theorem stPsi_continuousOn (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) :
    ContinuousOn (stPsi σ r) (stPhi σ r '' univ) := by
  have hne : ∀ x ∈ stPhi σ r '' univ, r - σ * x 3 ≠ 0 := by
    rintro x ⟨y, -, rfl⟩
    have := (stPhi_mem σ r hσ hr y).2
    have : σ * stPhi σ r y 3 < r := this
    linarith
  have h3 : Continuous fun x : E4 => r - σ * x 3 :=
    continuous_const.sub (continuous_const.mul (continuous_apply 3))
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact ((continuous_apply 1).continuousOn.div h3.continuousOn hne)
  · exact ((continuous_apply 2).continuousOn.div h3.continuousOn hne)

theorem stPhi_image (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) :
    sphere r ∩ stU σ r = (OpenPartialHomeomorph.refl E4).symm '' (stPhi σ r '' univ) := by
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    exact ⟨x, ⟨stPsi σ r x, mem_univ _, stPhi_stPsi σ r hσ hx hxU⟩, rfl⟩
  · rintro ⟨w, ⟨y, -, rfl⟩, rfl⟩
    exact stPhi_mem σ r hσ hr y

/-- **The stereographic spacelike patch** `stPatch σ r` of `sphere r`. -/
noncomputable def stPatch (σ r : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) :
    spacetime.SpacelikePatch (sphere r) F2 where
  e := OpenPartialHomeomorph.refl E4
  he := refl_mem_atlas
  V := univ
  isOpen_V := isOpen_univ
  φ := stPhi σ r
  smooth := (contDiff_stPhi σ r).contDiffOn
  mem_target := fun _ _ => mem_univ _
  spacelike := fun y _ u hu => stPhi_spacelike σ r hσ hr y u hu
  U := stU σ r
  isOpen_U := isOpen_stU σ r
  image := stPhi_image σ r hσ hr
  ψ := stPsi σ r
  cont_ψ := stPsi_continuousOn σ r hσ hr
  left_inv := fun y _ => stPsi_stPhi σ r hσ hr y

/-- **`sphere r` is a boundaryless embedded spacelike surface** (two stereographic patches). -/
theorem isSpacelikeSubmanifold_sphere (r : ℝ) (hr : 0 < r) :
    spacetime.IsSpacelikeSubmanifold (sphere r) F2 := by
  intro x hx
  by_cases h : x 3 < r
  · exact ⟨stPatch 1 r (Or.inl rfl) hr, show (1 : ℝ) * x 3 < r by linarith⟩
  · refine ⟨stPatch (-1) r (Or.inr rfl) hr, ?_⟩
    show (-1 : ℝ) * x 3 < r
    have := sphere_sq_le hx 3
    nlinarith

/-! ### Arbitrary patches of `sphere r`: differentiated constraints -/

section Patch

variable {r : ℝ} (P : spacetime.SpacelikePatch (sphere r) F2)

theorem patch_e : P.e = OpenPartialHomeomorph.refl E4 := chartedSpaceSelf_atlas.1 P.he

theorem patch_mem {y : F2} (hy : y ∈ P.V) : P.φ y ∈ sphere r := by
  have h := P.mem_Sg hy
  rw [patch_e P] at h
  simpa using h

theorem patch_hasFDerivAt {z : F2} (hz : z ∈ P.V) :
    HasFDerivAt P.φ (fderiv ℝ P.φ z) z :=
  ((P.smooth.contDiffAt (P.isOpen_V.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

theorem patch_hasFDerivAt2 {y : F2} (hy : y ∈ P.V) :
    HasFDerivAt (fderiv ℝ P.φ) (fderiv ℝ (fderiv ℝ P.φ) y) y :=
  (((P.smooth.contDiffAt (P.isOpen_V.mem_nhds hy)).fderiv_right (m := 1)
    (by norm_cast)).differentiableAt (by simp)).hasFDerivAt

/-- `τ ∘ φ ≡ 0` differentiated once. -/
theorem patch_d0 {z : F2} (hz : z ∈ P.V) (u : F2) : fderiv ℝ P.φ z u 0 = 0 := by
  have hev : (fun w => P.φ w 0) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
    mem_of_superset (P.isOpen_V.mem_nhds hz) fun w hw => (patch_mem P hw).1
  have h1 : HasFDerivAt (fun w => P.φ w 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
        (fderiv ℝ P.φ z)) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.comp z
      (patch_hasFDerivAt P hz)
  have h2 : HasFDerivAt (fun w => P.φ w 0) (0 : F2 →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  have := congrArg (fun L => L u) (h1.unique h2)
  simpa using this

/-- `τ ∘ φ ≡ 0` differentiated twice. -/
theorem patch_dd0 {y : F2} (hy : y ∈ P.V) (u v : F2) :
    fderiv ℝ (fderiv ℝ P.φ) y v u 0 = 0 := by
  set L : (F2 →L[ℝ] E4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
      (ContinuousLinearMap.apply ℝ E4 u)
  have hev : (fun w => L (fderiv ℝ P.φ w)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    mem_of_superset (P.isOpen_V.mem_nhds hy) fun w hw => patch_d0 P hw u
  have h1 : HasFDerivAt (fun w => L (fderiv ℝ P.φ w)) (L.comp (fderiv ℝ (fderiv ℝ P.φ) y)) y :=
    L.hasFDerivAt.comp y (patch_hasFDerivAt2 P hy)
  have h2 : HasFDerivAt (fun w => L (fderiv ℝ P.φ w)) (0 : F2 →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
  have := congrArg (fun T => T v) (h1.unique h2)
  simpa [L] using this

/-- `|φ|² ≡ r²` differentiated once: `𝐱·Dφ(u) = 0`. -/
theorem patch_sdot_d {z : F2} (hz : z ∈ P.V) (u : F2) :
    sdot (P.φ z) (fderiv ℝ P.φ z u) = 0 := by
  have hev : (fun w => sp (P.φ w) (P.φ w)) =ᶠ[𝓝 z] fun _ => r ^ 2 :=
    mem_of_superset (P.isOpen_V.mem_nhds hz) fun w hw => by
      show sp (P.φ w) (P.φ w) = r ^ 2
      rw [sp_apply]; have := (patch_mem P hw).2; simp only [sdot]; nlinarith
  have hc : HasFDerivAt (fun w => sp (P.φ w)) (sp.comp (fderiv ℝ P.φ z)) z :=
    sp.hasFDerivAt.comp z (patch_hasFDerivAt P hz)
  have h1 := hc.clm_apply (patch_hasFDerivAt P hz)
  have h2 : HasFDerivAt (fun w => sp (P.φ w) (P.φ w)) (0 : F2 →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (r ^ 2) z).congr_of_eventuallyEq hev
  have := congrArg (fun T => T u) (h1.unique h2)
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, sp_apply] at this
  have hs : sdot (fderiv ℝ P.φ z u) (P.φ z) = sdot (P.φ z) (fderiv ℝ P.φ z u) := by
    simp only [sdot]; ring
  rw [hs] at this
  linarith

/-- `|φ|² ≡ r²` differentiated twice: `|Dφ(u)|² + 𝐱·D²φ(u,u) = 0`. -/
theorem patch_second {y : F2} (hy : y ∈ P.V) (u : F2) :
    sdot (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y u) +
      sdot (P.φ y) (fderiv ℝ (fderiv ℝ P.φ) y u u) = 0 := by
  have hev : (fun w => sp (P.φ w) (ContinuousLinearMap.apply ℝ E4 u (fderiv ℝ P.φ w))) =ᶠ[𝓝 y]
      fun _ => (0 : ℝ) :=
    mem_of_superset (P.isOpen_V.mem_nhds hy) fun w hw => by
      show sp (P.φ w) (ContinuousLinearMap.apply ℝ E4 u (fderiv ℝ P.φ w)) = 0
      rw [ContinuousLinearMap.apply_apply, sp_apply]; exact patch_sdot_d P hw u
  have hc : HasFDerivAt (fun w => sp (P.φ w)) (sp.comp (fderiv ℝ P.φ y)) y :=
    sp.hasFDerivAt.comp y (patch_hasFDerivAt P hy)
  have hd : HasFDerivAt (fun w => ContinuousLinearMap.apply ℝ E4 u (fderiv ℝ P.φ w))
      ((ContinuousLinearMap.apply ℝ E4 u).comp (fderiv ℝ (fderiv ℝ P.φ) y)) y :=
    (ContinuousLinearMap.apply ℝ E4 u).hasFDerivAt.comp y (patch_hasFDerivAt2 P hy)
  have h1 := hc.clm_apply hd
  have h2 : HasFDerivAt (fun w => sp (P.φ w) (ContinuousLinearMap.apply ℝ E4 u (fderiv ℝ P.φ w)))
      (0 : F2 →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
  have := congrArg (fun T => T u) (h1.unique h2)
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, sp_apply,
    ContinuousLinearMap.apply_apply] at this
  linarith

theorem patch_sdot_dd {y : F2} (hy : y ∈ P.V) (u : F2) :
    sdot (P.φ y) (fderiv ℝ (fderiv ℝ P.φ) y u u) =
      -sdot (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y u) := by
  linarith [patch_second P hy u]

theorem g_sphere {x : E4} (hx0 : x 0 = 0) (V W : E4) : g x V W = -(V 0 * W 0) + sdot V W := by
  rw [g_apply, hx0]; simp

/-- The actual second fundamental form through the constructed `Γ`. -/
theorem secondFF_eq (y : F2) (k : E4) (u v : F2) :
    spacetime.secondFFv (he := P.he) P.φ y k u v = g (P.φ y) k
      (fderiv ℝ (fderiv ℝ P.φ) y u v + Gam (P.φ y) (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y v)) := by
  rw [← Γ_eq]; rfl

/-- **The actual second fundamental form on the diagonal**:
`II_k(u,u) = −2k⁰|Dφ(u)|² + 𝐤·D²φ(u,u)`. -/
theorem secondFF_diag {y : F2} (hy : y ∈ P.V) (k : E4) (u : F2) :
    spacetime.secondFFv (he := P.he) P.φ y k u u =
      -2 * k 0 * sdot (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y u) +
        sdot k (fderiv ℝ (fderiv ℝ P.φ) y u u) := by
  have hx0 := (patch_mem P hy).1
  rw [secondFF_eq, g_sphere hx0]
  have h1 := patch_d0 P hy u
  have h2 := patch_dd0 P hy u u
  simp only [Gam, sdot, hx0, h1, h2, Pi.add_apply]
  simp
  ring

theorem patch_injective {y : F2} (hy : y ∈ P.V) : Function.Injective (fderiv ℝ P.φ y) := by
  intro a b hab
  by_contra hne
  have := P.spacelike y hy (a - b) (sub_ne_zero.2 hne)
  rw [map_sub, hab, sub_self] at this
  simp at this

theorem sdot_kOut (x V : E4) : sdot (kOut r x) V = sdot x V / r := by
  simp [sdot, kOut]; ring

theorem sdot_kIn (x V : E4) : sdot (kIn r x) V = -(sdot x V / (2 * r)) := by
  simp [sdot, kIn]; ring

theorem sphere_sdot {x : E4} (hx : x ∈ sphere r) : sdot x x = r ^ 2 := by
  have := hx.2; simp only [sdot]; nlinarith

theorem kOut_null (hr : r ≠ 0) {x : E4} (hx : x ∈ sphere r) : g x (kOut r x) (kOut r x) = 0 := by
  rw [g_sphere hx.1, sdot_kOut]
  have h := sdot_kOut (r := r) x x
  rw [show sdot x (kOut r x) = sdot (kOut r x) x by simp only [sdot]; ring, h, sphere_sdot hx]
  simp [kOut]; field_simp; norm_num

theorem kIn_null (hr : r ≠ 0) {x : E4} (hx : x ∈ sphere r) : g x (kIn r x) (kIn r x) = 0 := by
  rw [g_sphere hx.1, sdot_kIn]
  have h := sdot_kIn (r := r) x x
  rw [show sdot x (kIn r x) = sdot (kIn r x) x by simp only [sdot]; ring, h, sphere_sdot hx]
  simp [kIn]; field_simp; ring

theorem kOut_kIn (hr : r ≠ 0) {x : E4} (hx : x ∈ sphere r) : g x (kOut r x) (kIn r x) = -1 := by
  rw [g_sphere hx.1, sdot_kOut]
  have h := sdot_kIn (r := r) x x
  rw [show sdot x (kIn r x) = sdot (kIn r x) x by simp only [sdot]; ring, h, sphere_sdot hx]
  simp [kOut, kIn]; field_simp; ring

theorem kOut_normal {y : F2} (hy : y ∈ P.V) (w : F2) :
    g (P.φ y) (kOut r (P.φ y)) (fderiv ℝ P.φ y w) = 0 := by
  rw [g_sphere (patch_mem P hy).1, sdot_kOut, patch_d0 P hy, patch_sdot_d P hy]; simp

theorem kIn_normal {y : F2} (hy : y ∈ P.V) (w : F2) :
    g (P.φ y) (kIn r (P.φ y)) (fderiv ℝ P.φ y w) = 0 := by
  rw [g_sphere (patch_mem P hy).1, sdot_kIn, patch_d0 P hy, patch_sdot_d P hy]; simp

/-- **Every null normal is a multiple of `kOut` or of `kIn`** (library `null_normal_dichotomy`). -/
theorem null_normal_cases (hr : r ≠ 0) {y : F2} (hy : y ∈ P.V) {n : E4}
    (hnn : g (P.φ y) n n = 0) (hnD : ∀ w, g (P.φ y) n (fderiv ℝ P.φ y w) = 0) :
    (∃ α : ℝ, n = α • kOut r (P.φ y)) ∨ ∃ β : ℝ, n = β • kIn r (P.φ y) :=
  IsLorentzian.null_normal_dichotomy (isLorentzian_g _) Minkowski.finrank_E4
    finrank_euclideanSpace_fin (D := fderiv ℝ P.φ y) (patch_injective P hy)
    (kOut_null hr (patch_mem P hy)) (kIn_null hr (patch_mem P hy))
    (kOut_kIn hr (patch_mem P hy)) (kOut_normal P hy) (kIn_normal P hy) hnD hnn

/-- A null normal is spatially parallel to the position vector. -/
theorem null_normal_parallel (hr : r ≠ 0) {y : F2} (hy : y ∈ P.V) {n : E4}
    (hnn : g (P.φ y) n n = 0) (hnD : ∀ w, g (P.φ y) n (fderiv ℝ P.φ y w) = 0) (V : E4) :
    sdot n V = sdot n (P.φ y) / r ^ 2 * sdot (P.φ y) V := by
  have hs := sphere_sdot (patch_mem P hy)
  rcases null_normal_cases P hr hy hnn hnD with ⟨α, rfl⟩ | ⟨β, rfl⟩
  · have e : ∀ W, sdot (α • kOut r (P.φ y)) W = α * sdot (kOut r (P.φ y)) W := fun W => by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, e, sdot_kOut, sdot_kOut, hs]; field_simp
  · have e : ∀ W, sdot (β • kIn r (P.φ y)) W = β * sdot (kIn r (P.φ y)) W := fun W => by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, e, sdot_kIn, sdot_kIn, hs]; field_simp

theorem orthonormal_sdot {y : F2} (hy : y ∈ P.V) {u : F2}
    (hu : g (P.φ y) (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y u) = 1) :
    sdot (fderiv ℝ P.φ y u) (fderiv ℝ P.φ y u) = 1 := by
  rw [g_sphere (patch_mem P hy).1, patch_d0 P hy] at hu; linarith

/-- An induced-orthonormal pair exists at every parameter. -/
theorem patch_exists_orthonormal {y : F2} (hy : y ∈ P.V) :
    ∃ u : Fin 2 → F2, ∀ i j, (spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0 := by
  classical
  set D := fderiv ℝ P.φ y
  set W : Submodule ℝ E4 := LinearMap.range (D : F2 →ₗ[ℝ] E4)
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < metric.g (P.φ y) w w := by
    rintro w ⟨u, rfl⟩ hw
    exact P.spacelike y hy u (fun h => hw (by simp [h]))
  have hWdim : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj (patch_injective P hy), finrank_euclideanSpace_fin]
  obtain ⟨fe, hfeW, hfe⟩ := metric.exists_orthonormal_of_posDef (mem_univ _) W hWpos hWdim
  choose u hu using fun j => (hfeW j : fe j ∈ LinearMap.range (D : F2 →ₗ[ℝ] E4))
  refine ⟨u, fun i j => ?_⟩
  rw [show D (u i) = fe i from hu i, show D (u j) = fe j from hu j]
  exact hfe i j

end Patch

/-! ### Traces of the second fundamental form over all orthonormal pairs -/

/-- **Trace over an arbitrary induced-orthonormal pair, for an arbitrary null normal**. -/
theorem normal_trace (r : ℝ) (hr : 0 < r) (P : spacetime.SpacelikePatch (sphere r) F2) (y : F2)
    (hy : y ∈ P.V) (k : E4) (hkk : (spacetime.metric P.e P.he).g (P.φ y) k k = 0)
    (hkD : ∀ w, (spacetime.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0)
    (u : Fin 2 → F2) (hu : ∀ i j, (spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) :
    ∑ i, spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) =
      -4 * k 0 - 2 * sdot k (P.φ y) / r ^ 2 := by
  have hpar := null_normal_parallel P hr.ne' hy hkk hkD
  have hone : ∀ i, sdot (fderiv ℝ P.φ y (u i)) (fderiv ℝ P.φ y (u i)) = 1 := fun i =>
    orthonormal_sdot P hy (by have := hu i i; rw [if_pos rfl] at this; exact this)
  have hterm : ∀ i, spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) =
      -2 * k 0 - sdot k (P.φ y) / r ^ 2 := by
    intro i
    rw [secondFF_diag P hy, hone i, hpar (fderiv ℝ (fderiv ℝ P.φ) y (u i) (u i)),
      patch_sdot_dd P hy (u i), hone i]
    ring
  rw [Fin.sum_univ_two, hterm, hterm]; ring

/-- **Future null normals**: `λ = −k⁰ > 0` and the trace is `λ(4 − 2/r)` (outward) or
`λ(4 + 2/r)` (inward); the expansions are `θ = −trace = λ(−4 ± 2/r)`. -/
theorem future_null_normal_trace (r : ℝ) (hr : 0 < r) (P : spacetime.SpacelikePatch (sphere r) F2)
    (y : F2) (hy : y ∈ P.V) (k : E4) (hkk : (spacetime.metric P.e P.he).g (P.φ y) k k = 0)
    (hkD : ∀ w, (spacetime.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0)
    (hfut : (spacetime.metric P.e P.he).g (P.φ y) (spacetime.timeField P.e P.he (P.φ y)) k < 0)
    (u : Fin 2 → F2) (hu : ∀ i j, (spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) :
    0 < -k 0 ∧ (∑ i, spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) = -k 0 * (4 - 2 / r) ∨
      ∑ i, spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) = -k 0 * (4 + 2 / r)) := by
  have hx := patch_mem P hy
  have hk0 : k 0 < 0 := by
    have h : g (P.φ y) (-ev 0) k < 0 := hfut
    rw [g_negev_left, hx.1] at h; simpa using h
  refine ⟨by linarith, ?_⟩
  rw [normal_trace r hr P y hy k hkk hkD u hu]
  have hs := sphere_sdot hx
  rcases null_normal_cases P hr.ne' hy hkk hkD with ⟨α, rfl⟩ | ⟨β, rfl⟩
  · left
    have e : sdot (α • kOut r (P.φ y)) (P.φ y) = α * sdot (kOut r (P.φ y)) (P.φ y) := by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, sdot_kOut, hs]
    simp [kOut]; field_simp
  · right
    have e : sdot (β • kIn r (P.φ y)) (P.φ y) = β * sdot (kIn r (P.φ y)) (P.φ y) := by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, sdot_kIn, hs]
    simp [kIn]; field_simp; ring

/-! ### The trapped unit sphere -/

/-- **Every spacelike patch of the unit sphere is trapped** (all future null normals, all
induced-orthonormal pairs). -/
theorem isTrappedPatch_one (P : spacetime.SpacelikePatch (sphere 1) F2) : P.IsTrappedPatch := by
  intro y hy k hkk hkD hfut u hu
  obtain ⟨hl, hcase⟩ := future_null_normal_trace 1 one_pos P y hy k hkk hkD hfut u hu
  rcases hcase with h | h <;> rw [h] <;> norm_num <;> linarith

/-- **The unit sphere at `T = −1` is a closed trapped surface of `S₂`.** -/
theorem isClosedTrappedSurface_one : spacetime.IsClosedTrappedSurface (sphere 1) := by
  refine ⟨sphere_nonempty 1 zero_le_one, isCompact_sphere 1, fun x hx => ?_⟩
  obtain ⟨P, hP⟩ := isSpacelikeSubmanifold_sphere 1 one_pos x hx
  exact ⟨P, hP, isTrappedPatch_one P⟩

/-- **The original HP trapping alternative holds on `S₂`** (first branch). -/
theorem hpTrappingCondition : spacetime.HPTrappingCondition :=
  Or.inl ⟨sphere 1, isClosedTrappedSurface_one⟩

/-! ### Negative control: the sphere of radius `1/4` -/

/-- **An actual bad future null normal and an actual orthonormal pair** at every point of every
patch of the radius-`1/4` sphere: outward trace `−4` (outward expansion `+4`). -/
theorem quarter_bad (P : spacetime.SpacelikePatch (sphere (1 / 4)) F2) (y : F2) (hy : y ∈ P.V) :
    (spacetime.metric P.e P.he).g (P.φ y) (kOut (1 / 4) (P.φ y)) (kOut (1 / 4) (P.φ y)) = 0 ∧
    (∀ w, (spacetime.metric P.e P.he).g (P.φ y) (kOut (1 / 4) (P.φ y)) (fderiv ℝ P.φ y w) = 0) ∧
    (spacetime.metric P.e P.he).g (P.φ y) (spacetime.timeField P.e P.he (P.φ y))
      (kOut (1 / 4) (P.φ y)) < 0 ∧
    ∃ u : Fin 2 → F2, (∀ i j, (spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
        (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) ∧
      ∑ i, spacetime.secondFFv (he := P.he) P.φ y (kOut (1 / 4) (P.φ y)) (u i) (u i) = -4 := by
  have hx := patch_mem P hy
  have hr : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hkk := kOut_null hr hx
  have hkD := kOut_normal P hy
  refine ⟨hkk, hkD, ?_, ?_⟩
  · show g (P.φ y) (-ev 0) (kOut (1 / 4) (P.φ y)) < 0
    rw [g_negev_left, hx.1]; simp [kOut]
  · obtain ⟨u, hu⟩ := patch_exists_orthonormal P hy
    refine ⟨u, hu, ?_⟩
    rw [normal_trace (1 / 4) (by norm_num) P y hy _ hkk hkD u hu, sdot_kOut, sphere_sdot hx]
    simp [kOut]; norm_num

/-- **No patch (with a point) of the radius-`1/4` sphere is trapped.** -/
theorem not_isTrappedPatch_quarter (P : spacetime.SpacelikePatch (sphere (1 / 4)) F2)
    (hV : P.V.Nonempty) : ¬ P.IsTrappedPatch := by
  intro hP
  obtain ⟨y, hy⟩ := hV
  obtain ⟨hkk, hkD, hfut, u, hu, hsum⟩ := quarter_bad P y hy
  have := hP y hy _ hkk hkD hfut u hu
  rw [hsum] at this
  norm_num at this

/-- **The radius-`1/4` sphere is not a closed (future) trapped surface.** -/
theorem not_isClosedTrappedSurface_quarter : ¬ spacetime.IsClosedTrappedSurface (sphere (1 / 4)) := by
  intro h
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨P, hxU, hP⟩ := h.2.2 x hx
  exact not_isTrappedPatch_quarter P ⟨_, (P.param hx hxU).1⟩ hP

end Flrw

end SingularityLab.Geometry
