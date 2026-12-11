import SingularityLab.Geometry.GeodesicFamily

/-!
# SG-02 closeout 7a: codimension-two spacelike surfaces with a null normal (chart level)

A `NullNormalPatch` is a smooth immersion `φ : V → U` of an open set of a 2-dimensional parameter
space with spacelike induced metric, together with a smooth **null normal** field `k`
(`g(k, Dφ u) = 0`, `g(k,k) = 0`, `k ≠ 0`).  This is the local initial datum of a trapped-surface
type argument, in contrast with the codimension-one `HypersurfacePatch` of `Focal`.

From the same connection:

* null Weingarten map `∇_u k = Dk(u) + Γ(Dφ u, k)` (it may have a component along `k`: only
  `g(k, ∇_u k) = 0` holds, `weingarten_perp`);
* `k`-component of the second fundamental form `II_k(u,v) = g(k, D²φ(u,v) + Γ(Dφ u, Dφ v))`,
  symmetric (`secondFF_symm`), with the Weingarten equation `g(∇_u k, Dφ v) = −II_k(u,v)`
  (`weingarten_secondFF`), hence the screen shape operator is symmetric (`weingarten_symm`);
* `accel_secondFF`: the covariant acceleration `D²φ(w,w) + Γ(Dφ w,Dφ w)` of the surface curve
  `s ↦ φ(y + s w)` has `k`-component `II_k(w,w)` (the origin of the boundary term of the focal index
  form);
* `weingarten_rescale`, `secondFF_rescale`: for `k' = f k` (`f > 0`), the screen part of `∇k'` and
  `II_{k'}` scale by `f(y)`, so the sign of the null expansion is independent of the
  normalisation of the null normal.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A spacelike 2-surface patch with a null normal field (coordinate-local). -/
structure NullNormalPatch (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] where
  V : Set F₂
  isOpen_V : IsOpen V
  φ : F₂ → E
  k : F₂ → E
  smooth_φ : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  smooth_k : ContDiffOn ℝ (⊤ : ℕ∞) k V
  finiteDimensional : FiniteDimensional ℝ F₂
  dim_two : Module.finrank ℝ F₂ = 2
  immersion : ∀ y ∈ V, Function.Injective (fderiv ℝ φ y)
  mem_U : ∀ y ∈ V, φ y ∈ M.U
  spacelike : ∀ y ∈ V, ∀ u, u ≠ 0 → 0 < M.g (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y u)
  normal : ∀ y ∈ V, ∀ u, M.g (φ y) (k y) (fderiv ℝ φ y u) = 0
  null : ∀ y ∈ V, M.g (φ y) (k y) (k y) = 0
  ne_zero : ∀ y ∈ V, k y ≠ 0

variable {M}

namespace NullNormalPatch

variable (P : M.NullNormalPatch F₂) {y : F₂}

/-- Null Weingarten map `∇_u k`. -/
noncomputable def weingarten (y : F₂) (u : F₂) : E :=
  fderiv ℝ P.k y u + M.Γ (P.φ y) (fderiv ℝ P.φ y u) (P.k y)

/-- `k`-component of the second fundamental form. -/
noncomputable def secondFF (y : F₂) (u v : F₂) : ℝ :=
  M.g (P.φ y) (P.k y) (fderiv ℝ (fderiv ℝ P.φ) y u v + M.Γ (P.φ y) (fderiv ℝ P.φ y u)
    (fderiv ℝ P.φ y v))

theorem contDiffAt_φ (hy : y ∈ P.V) : ContDiffAt ℝ (⊤ : ℕ∞) P.φ y :=
  P.smooth_φ.contDiffAt (P.isOpen_V.mem_nhds hy)

theorem contDiffAt_k (hy : y ∈ P.V) : ContDiffAt ℝ (⊤ : ℕ∞) P.k y :=
  P.smooth_k.contDiffAt (P.isOpen_V.mem_nhds hy)

theorem secondFF_symm (hy : y ∈ P.V) (u v : F₂) : P.secondFF y u v = P.secondFF y v u := by
  have hφ := (P.contDiffAt_φ hy).of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)
  have hs : fderiv ℝ (fderiv ℝ P.φ) y u v = fderiv ℝ (fderiv ℝ P.φ) y v u :=
    hφ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v
  simp only [secondFF, hs, M.Γ_symm (P.mem_U y hy)]

theorem weingarten_add (u v : F₂) : P.weingarten y (u + v) = P.weingarten y u + P.weingarten y v := by
  simp only [weingarten, map_add, _root_.add_apply]; abel

theorem weingarten_smul (c : ℝ) (u : F₂) : P.weingarten y (c • u) = c • P.weingarten y u := by
  simp only [weingarten, map_smul, _root_.smul_apply, smul_add]

theorem weingarten_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → F₂) :
    P.weingarten y (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • P.weingarten y (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weingarten]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weingarten_add, weingarten_smul, ih]

/-- Derivative of `y ↦ g(φ y)(X y)(Y y)` along a line. -/
theorem hasDerivAt_g_comp {X Y : F₂ → E} (hy : y ∈ P.V) (hX : DifferentiableAt ℝ X y)
    (hY : DifferentiableAt ℝ Y y) (u : F₂) :
    HasDerivAt (fun s : ℝ => M.g (P.φ (y + s • u)) (X (y + s • u)) (Y (y + s • u)))
      (M.g (P.φ y) (M.Γ (P.φ y) (fderiv ℝ P.φ y u) (X y)) (Y y) +
        M.g (P.φ y) (X y) (M.Γ (P.φ y) (fderiv ℝ P.φ y u) (Y y)) +
        M.g (P.φ y) (fderiv ℝ X y u) (Y y) + M.g (P.φ y) (X y) (fderiv ℝ Y y u)) 0 := by
  have hφd : DifferentiableAt ℝ P.φ y := (P.contDiffAt_φ hy).differentiableAt (by simp)
  have hgφ : DifferentiableAt ℝ (fun z => M.g (P.φ z)) y :=
    (M.differentiableAt_g (P.mem_U y hy)).comp y hφd
  have dg := hasDerivAt_line hgφ u
  have dX := hasDerivAt_line hX u
  have dY := hasDerivAt_line hY u
  have h := (dg.clm_apply dX).clm_apply dY
  refine h.congr_deriv ?_
  have hc : fderiv ℝ (fun z => M.g (P.φ z)) y u = fderiv ℝ M.g (P.φ y) (fderiv ℝ P.φ y u) := by
    have hcomp : HasFDerivAt (fun z => M.g (P.φ z))
        ((fderiv ℝ M.g (P.φ y)).comp (fderiv ℝ P.φ y)) y :=
      (M.differentiableAt_g (P.mem_U y hy)).hasFDerivAt.comp y hφd.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp only [_root_.add_apply, zero_smul, add_zero, hc, M.compat (P.mem_U y hy)]

theorem eventually_line (hy : y ∈ P.V) (u : F₂) : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • u ∈ P.V := by
  have hc : ContinuousAt (fun s : ℝ => y + s • u) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact hc.preimage_mem_nhds (by simpa using P.isOpen_V.mem_nhds hy)

/-- `∇_u k ⊥ k` (from `g(k,k) = 0`); a component along `k` is allowed. -/
theorem weingarten_perp (hy : y ∈ P.V) (u : F₂) : M.g (P.φ y) (P.k y) (P.weingarten y u) = 0 := by
  have hk : DifferentiableAt ℝ P.k y := (P.contDiffAt_k hy).differentiableAt (by simp)
  have h := P.hasDerivAt_g_comp hy hk hk u
  have hzero : (fun s : ℝ => M.g (P.φ (y + s • u)) (P.k (y + s • u)) (P.k (y + s • u)))
      =ᶠ[𝓝 0] fun _ => 0 := (P.eventually_line hy u).mono fun s hs => P.null _ hs
  have h0 := (h.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hs := M.symm (P.mem_U y hy)
  simp only [weingarten, map_add]
  rw [hs (P.k y) (M.Γ _ _ _), hs (P.k y) (fderiv ℝ P.k y u)] at *
  linarith

/-- **Weingarten equation** `g(∇_u k, Dφ v) = −II_k(u,v)`. -/
theorem weingarten_secondFF (hy : y ∈ P.V) (u v : F₂) :
    M.g (P.φ y) (P.weingarten y u) (fderiv ℝ P.φ y v) = -P.secondFF y u v := by
  have hk : DifferentiableAt ℝ P.k y := (P.contDiffAt_k hy).differentiableAt (by simp)
  have hφ2 : ContDiffAt ℝ 2 P.φ y := (P.contDiffAt_φ hy).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ' : DifferentiableAt ℝ (fun z => fderiv ℝ P.φ z v) y :=
    ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  have h := P.hasDerivAt_g_comp hy hk hφ' u
  have hzero : (fun s : ℝ => M.g (P.φ (y + s • u)) (P.k (y + s • u))
      (fderiv ℝ P.φ (y + s • u) v)) =ᶠ[𝓝 0] fun _ => 0 :=
    (P.eventually_line hy u).mono fun s hs => P.normal _ hs v
  have h0 := (h.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hD2 : fderiv ℝ (fun z => fderiv ℝ P.φ z v) y u = fderiv ℝ (fderiv ℝ P.φ) y u v := by
    have hd := (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
    simp
  rw [hD2] at h0
  simp only [weingarten, secondFF, map_add, _root_.add_apply]
  linarith

theorem weingarten_symm (hy : y ∈ P.V) (u v : F₂) :
    M.g (P.φ y) (P.weingarten y u) (fderiv ℝ P.φ y v) =
      M.g (P.φ y) (P.weingarten y v) (fderiv ℝ P.φ y u) := by
  rw [weingarten_secondFF P hy, weingarten_secondFF P hy, secondFF_symm P hy]

/-- The covariant acceleration of the surface curve `s ↦ φ(y + s w)` at `s = 0`. -/
noncomputable def accel (y w : F₂) : E :=
  fderiv ℝ (fderiv ℝ P.φ) y w w + M.Γ (P.φ y) (fderiv ℝ P.φ y w) (fderiv ℝ P.φ y w)

/-- Its `k`-component is the second fundamental form: `g(k, D_s∂_sφ) = II_k(w,w)`. -/
theorem accel_secondFF (y w : F₂) : M.g (P.φ y) (P.k y) (P.accel y w) = P.secondFF y w w := rfl

/-- **Rescaling the null normal**: for `k' = f • k`, the Weingarten map changes by a multiple of
`k` plus the factor `f(y)`, so the screen pairings scale by `f(y)`. -/
theorem weingarten_rescale {f : F₂ → ℝ} (hy : y ∈ P.V) (hf : DifferentiableAt ℝ f y) (u : F₂) :
    fderiv ℝ (fun z => f z • P.k z) y u + M.Γ (P.φ y) (fderiv ℝ P.φ y u) (f y • P.k y) =
      fderiv ℝ f y u • P.k y + f y • P.weingarten y u := by
  have hk : DifferentiableAt ℝ P.k y := (P.contDiffAt_k hy).differentiableAt (by simp)
  rw [fderiv_fun_smul hf hk]
  simp only [weingarten, _root_.add_apply, _root_.smul_apply, map_smul, smul_add, ContinuousLinearMap.smulRight_apply]
  abel

theorem secondFF_rescale {f : F₂ → ℝ} (u v : F₂) :
    M.g (P.φ y) (f y • P.k y) (fderiv ℝ (fderiv ℝ P.φ) y u v + M.Γ (P.φ y) (fderiv ℝ P.φ y u)
      (fderiv ℝ P.φ y v)) = f y * P.secondFF y u v := by
  simp [secondFF, map_smul]

end NullNormalPatch

end LorentzMetric

end SingularityLab.Geometry
