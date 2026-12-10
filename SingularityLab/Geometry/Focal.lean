import SingularityLab.Geometry.Conjugate

/-!
# SG-02 D3: focal points of a spacelike hypersurface (submanifold initial data)

A `HypersurfacePatch` is a `C²` immersion `φ : V → U` of an open set of a finite-dimensional
parameter space `Fs` with `dim Fs + 1 = dim E` (so `Dφ` is injective with image of codimension
one), together with a `C¹` unit timelike normal field `N` (`g(N, Dφ u) = 0`, `g(N,N) = −1`); hence
`Dφ(Fs) = N⊥` is spacelike.  From the **same** connection:

* Weingarten map `S y u = ∇_{Dφ u} N = DN(u) + Γ(Dφ u, N)` (a map `Fs → E`);
* second fundamental form `II y u v = g(N, D²φ(u,v) + Γ(Dφ u, Dφ v))`;
* `secondFF_symm` (`II` symmetric), `weingarten_perp` (`S u ⊥ N`),
  `weingarten_secondFF` (`g(S u, Dφ v) = −II(u,v)`), hence `weingarten_symm`.

Boundary conditions **from a normal geodesic variation** (`normal_variation_data`): if
`F(s,0) = φ(σ s)` and `∂_t F(s,0) = N(σ s)`, then the variation field satisfies
`J(t₀) = Dφ(σ'(0))`, `D_t J(t₀) = S(σ'(0))`.  (The converse — that every such initial datum is
realised by an explicit normal exponential variation — is not formalised; the focal tensor below is
defined by these boundary data.)

For Jacobi fields with these data (`IsFocalTensor`), the initial Wronskian vanishes
(`wronskian_focal`, from the symmetry of `S`); for an orthonormal choice `Dφ u_j = e_j(t₀)`,
`A(t₀) = I` and `θ(t₀) = −Σ_j II(u_j,u_j)` (`theta_focal`); degeneration of the Jacobi matrix at
`b > t₀` gives a **focal point of the hypersurface** (`focal_of_det_zero`, distinct from point
conjugacy), and the budget theorem yields one in `(t₀, t₁]` (`focal_of_budget`, and
`focal_of_budget_secondFF` with the initial expansion expressed through `II`).
Coordinate-local model (single chart), smooth metric.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Fs : Type*} [NormedAddCommGroup Fs] [NormedSpace ℝ Fs]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A spacelike hypersurface patch with unit timelike normal. -/
structure HypersurfacePatch (Fs : Type*) [NormedAddCommGroup Fs] [NormedSpace ℝ Fs] where
  V : Set Fs
  isOpen_V : IsOpen V
  φ : Fs → E
  N : Fs → E
  smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y
  smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y
  finiteDimensional : FiniteDimensional ℝ Fs
  codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E
  immersion : ∀ y ∈ V, Function.Injective (fderiv ℝ φ y)
  mem_U : ∀ y ∈ V, φ y ∈ M.U
  normal : ∀ y ∈ V, ∀ u, M.g (φ y) (N y) (fderiv ℝ φ y u) = 0
  unit : ∀ y ∈ V, M.g (φ y) (N y) (N y) = -1

variable {M}

namespace HypersurfacePatch

variable (Hs : M.HypersurfacePatch Fs)

/-- Weingarten map `S u = ∇_{Dφ u} N`. -/
noncomputable def weingarten (y : Fs) (u : Fs) : E :=
  fderiv ℝ Hs.N y u + M.Γ (Hs.φ y) (fderiv ℝ Hs.φ y u) (Hs.N y)

/-- Second fundamental form `II(u,v) = g(N, ∇_{Dφ u} Dφ v)`. -/
noncomputable def secondFF (y : Fs) (u v : Fs) : ℝ :=
  M.g (Hs.φ y) (Hs.N y)
    (fderiv ℝ (fderiv ℝ Hs.φ) y u v + M.Γ (Hs.φ y) (fderiv ℝ Hs.φ y u) (fderiv ℝ Hs.φ y v))

variable {Hs} {y : Fs}

theorem secondFF_symm (hy : y ∈ Hs.V) (u v : Fs) : Hs.secondFF y u v = Hs.secondFF y v u := by
  simp only [secondFF]
  rw [(Hs.smooth_φ y hy).isSymmSndFDerivAt (by simp) u v, M.Γ_symm (Hs.mem_U y hy)]

theorem weingarten_add (u v : Fs) :
    Hs.weingarten y (u + v) = Hs.weingarten y u + Hs.weingarten y v := by
  simp only [weingarten, map_add, _root_.add_apply]; abel

theorem weingarten_smul (c : ℝ) (u : Fs) :
    Hs.weingarten y (c • u) = c • Hs.weingarten y u := by
  simp only [weingarten, map_smul, _root_.smul_apply, smul_add]

theorem weingarten_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → Fs) :
    Hs.weingarten y (∑ j ∈ s, c j • u j) = ∑ j ∈ s, c j • Hs.weingarten y (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weingarten]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weingarten_add, weingarten_smul, ih]

/-- Derivative of `y ↦ g(φ y)(X y)(Y y)` in direction `u`. -/
theorem hasFDerivAt_g_comp {X Y : Fs → E} (hy : y ∈ Hs.V) (hX : DifferentiableAt ℝ X y)
    (hY : DifferentiableAt ℝ Y y) (u : Fs) :
    HasDerivAt (fun s : ℝ => M.g (Hs.φ (y + s • u)) (X (y + s • u)) (Y (y + s • u)))
      (M.g (Hs.φ y) (M.Γ (Hs.φ y) (fderiv ℝ Hs.φ y u) (X y)) (Y y) +
        M.g (Hs.φ y) (X y) (M.Γ (Hs.φ y) (fderiv ℝ Hs.φ y u) (Y y)) +
        M.g (Hs.φ y) (fderiv ℝ X y u) (Y y) + M.g (Hs.φ y) (X y) (fderiv ℝ Y y u)) 0 := by
  have hφd : DifferentiableAt ℝ Hs.φ y := (Hs.smooth_φ y hy).differentiableAt (by norm_num)
  have hgφ : DifferentiableAt ℝ (fun z => M.g (Hs.φ z)) y :=
    (M.differentiableAt_g (Hs.mem_U y hy)).comp y hφd
  have dg := hasDerivAt_line hgφ u
  have dX := hasDerivAt_line hX u
  have dY := hasDerivAt_line hY u
  have h := (dg.clm_apply dX).clm_apply dY
  refine h.congr_deriv ?_
  have hc : fderiv ℝ (fun z => M.g (Hs.φ z)) y u = fderiv ℝ M.g (Hs.φ y) (fderiv ℝ Hs.φ y u) := by
    have hcomp : HasFDerivAt (fun z => M.g (Hs.φ z))
        ((fderiv ℝ M.g (Hs.φ y)).comp (fderiv ℝ Hs.φ y)) y :=
      (M.differentiableAt_g (Hs.mem_U y hy)).hasFDerivAt.comp y hφd.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp only [_root_.add_apply, zero_smul, add_zero, hc, M.compat (Hs.mem_U y hy)]

/-- The Weingarten map is tangent: `g(N, S u) = 0`. -/
theorem weingarten_perp (hy : y ∈ Hs.V) (u : Fs) :
    M.g (Hs.φ y) (Hs.N y) (Hs.weingarten y u) = 0 := by
  have hN : DifferentiableAt ℝ Hs.N y := (Hs.smooth_N y hy).differentiableAt (by norm_num)
  have h := Hs.hasFDerivAt_g_comp hy hN hN u
  have hzero : (fun s : ℝ => M.g (Hs.φ (y + s • u)) (Hs.N (y + s • u)) (Hs.N (y + s • u)))
      =ᶠ[𝓝 0] fun _ => -1 := by
    have hc : ContinuousAt (fun s : ℝ => y + s • u) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    filter_upwards [hc.preimage_mem_nhds (by simpa using Hs.isOpen_V.mem_nhds hy)] with s hs
    exact Hs.unit _ hs
  have h0 := (h.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (-1 : ℝ))
  have hs := M.symm (Hs.mem_U y hy)
  simp only [weingarten, map_add]
  rw [hs (Hs.N y) (M.Γ _ _ _), hs (Hs.N y) (fderiv ℝ Hs.N y u)] at *
  linarith

/-- **Weingarten equation** `g(S u, Dφ v) = −II(u,v)`. -/
theorem weingarten_secondFF (hy : y ∈ Hs.V) (u v : Fs) :
    M.g (Hs.φ y) (Hs.weingarten y u) (fderiv ℝ Hs.φ y v) = -Hs.secondFF y u v := by
  have hN : DifferentiableAt ℝ Hs.N y := (Hs.smooth_N y hy).differentiableAt (by norm_num)
  have hφ' : DifferentiableAt ℝ (fun z => fderiv ℝ Hs.φ z v) y :=
    (((Hs.smooth_φ y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  have h := Hs.hasFDerivAt_g_comp hy hN hφ' u
  have hzero : (fun s : ℝ => M.g (Hs.φ (y + s • u)) (Hs.N (y + s • u))
      (fderiv ℝ Hs.φ (y + s • u) v)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : ContinuousAt (fun s : ℝ => y + s • u) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    filter_upwards [hc.preimage_mem_nhds (by simpa using Hs.isOpen_V.mem_nhds hy)] with s hs
    exact Hs.normal _ hs v
  have h0 := (h.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hD2 : fderiv ℝ (fun z => fderiv ℝ Hs.φ z v) y u = fderiv ℝ (fderiv ℝ Hs.φ) y u v := by
    have hd := ((Hs.smooth_φ y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
    simp
  rw [hD2] at h0
  simp only [weingarten, secondFF, map_add, _root_.add_apply]
  linarith

theorem weingarten_symm (hy : y ∈ Hs.V) (u v : Fs) :
    M.g (Hs.φ y) (Hs.weingarten y u) (fderiv ℝ Hs.φ y v) =
      M.g (Hs.φ y) (Hs.weingarten y v) (fderiv ℝ Hs.φ y u) := by
  rw [weingarten_secondFF hy, weingarten_secondFF hy, secondFF_symm hy]

/-- **Boundary data from a normal geodesic variation.**  If `F(s,0) = φ(σ s)` and
`∂_t F(s,0) = N(σ s)` near `s = 0`, the variation field `J(t) = ∂_s F(0,t)` satisfies
`J(0) = Dφ(σ'(0))` and `D_t J(0) = S(σ'(0))`. -/
theorem normal_variation_data {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)}
    (hF : M.IsGeodesicVariation F O) (hO : ((0 : ℝ), (0 : ℝ)) ∈ O) {σ : ℝ → Fs} {u : Fs}
    (hσ : HasDerivAt σ u 0) (hσV : σ 0 ∈ Hs.V)
    (hpos : (fun s => F (s, 0)) =ᶠ[𝓝 (0 : ℝ)] fun s => Hs.φ (σ s))
    (hvel : (fun s => deriv (fun τ => F (s, τ)) 0) =ᶠ[𝓝 (0 : ℝ)] fun s => Hs.N (σ s)) :
    deriv (fun s => F (s, 0)) 0 = fderiv ℝ Hs.φ (σ 0) u ∧
      M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun s => F (s, τ)) 0) 0 =
        Hs.weingarten (σ 0) u := by
  have hφd : DifferentiableAt ℝ Hs.φ (σ 0) :=
    (Hs.smooth_φ _ hσV).differentiableAt (by norm_num)
  have hNd : DifferentiableAt ℝ Hs.N (σ 0) := (Hs.smooth_N _ hσV).differentiableAt (by norm_num)
  have hJ0 : deriv (fun s => F (s, 0)) 0 = fderiv ℝ Hs.φ (σ 0) u := by
    rw [hpos.deriv_eq]
    have hφσ : HasDerivAt (fun s => Hs.φ (σ s)) (fderiv ℝ Hs.φ (σ 0) u) 0 :=
      hφd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hσ
    exact hφσ.deriv
  refine ⟨hJ0, ?_⟩
  rw [hF.covD_variation_symm hO]
  simp only [covD]
  have hNσ : HasDerivAt (fun s => Hs.N (σ s)) (fderiv ℝ Hs.N (σ 0) u) 0 :=
    hNd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hσ
  have hv0 : deriv (fun τ => F (0, τ)) 0 = Hs.N (σ 0) := hvel.self_of_nhds
  have hp0 : F (0, 0) = Hs.φ (σ 0) := hpos.self_of_nhds
  rw [hvel.deriv_eq, hNσ.deriv, hJ0, hv0, hp0, weingarten]

end HypersurfacePatch

variable {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

/-- Parseval in an orthonormal frame of `T⊥`. -/
theorem parseval_timelike {x T : E} {f : Fin d → E} (hx : x ∈ M.U) (hT : M.g x T T = -1)
    (hTf : ∀ i, M.g x T (f i) = 0) (hff : ∀ i j, M.g x (f i) (f j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {X Y : E} (hX : M.g x T X = 0) :
    M.g x X Y = ∑ k, M.g x (f k) X * M.g x (f k) Y := by
  conv_lhs => rw [M.timelike_expand hx hT hTf hff hdim hX]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- Jacobi tensor with hypersurface (focal) initial data at `t₀`. -/
structure IsFocalTensor (Hs : M.HypersurfacePatch Fs) (γ : ℝ → E) (J : Fin d → ℝ → E)
    (t₀ : ℝ) (y₀ : Fs) (u : Fin d → Fs) : Prop where
  mem : y₀ ∈ Hs.V
  pos : γ t₀ = Hs.φ y₀
  vel : deriv γ t₀ = Hs.N y₀
  init : ∀ j, J j t₀ = fderiv ℝ Hs.φ y₀ (u j)
  init' : ∀ j, M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)

/-- **Zero initial Wronskian from the symmetry of the Weingarten map.** -/
theorem wronskian_focal {Hs : M.HypersurfacePatch Fs} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs}
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (ht₀ : t₀ ∈ S)
    (hT : M.IsFocalTensor Hs γ J t₀ y₀ u) :
    wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 := by
  have hx := hF.mem_U t₀ ht₀
  have hpar : ∀ X Y, M.g (γ t₀) (deriv γ t₀) X = 0 →
      M.g (γ t₀) X Y = ∑ k, M.g (γ t₀) (e k t₀) X * M.g (γ t₀) (e k t₀) Y :=
    fun X Y hX => M.parseval_timelike hx (hF.unit t₀ ht₀) (hF.perp t₀ ht₀)
      (hF.orthonormal t₀ ht₀) hdim hX
  have hJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0 := fun j => by
    rw [hT.vel, hT.init, hT.pos]; exact Hs.normal _ hT.mem _
  have hDJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0 := fun j => by
    rw [hT.vel, hT.init', hT.pos]; exact Hs.weingarten_perp hT.mem _
  ext i j
  simp only [wronskian, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, jacobiMat,
    jacobiMat', Matrix.zero_apply]
  rw [← hpar _ _ (hJperp i), ← hpar _ _ (hDJperp i)]
  rw [hT.init', hT.init, hT.init', hT.init, hT.pos, M.symm (Hs.mem_U y₀ hT.mem),
    Hs.weingarten_symm hT.mem, sub_self]

/-- For an orthonormal choice `Dφ u_j = e_j(t₀)`: `A(t₀) = I` and `θ(t₀) = −Σ_j II(u_j,u_j)`
(the trace of the Weingarten map in that basis). -/
theorem theta_focal {Hs : M.HypersurfacePatch Fs} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs}
    (hF : M.IsTimelikeFrame γ e S) (ht₀ : t₀ ∈ S) (hT : M.IsFocalTensor Hs γ J t₀ y₀ u)
    (horth : ∀ j, fderiv ℝ Hs.φ y₀ (u j) = e j t₀) :
    M.jacobiMat γ e J t₀ = 1 ∧
      theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -∑ j, Hs.secondFF y₀ (u j) (u j) := by
  have hA : M.jacobiMat γ e J t₀ = 1 := by
    ext i j
    simp [jacobiMat, hT.init, horth, hF.orthonormal t₀ ht₀, Matrix.one_apply]
  refine ⟨hA, ?_⟩
  rw [theta, expTensor, hA, inv_one, Matrix.mul_one, Matrix.trace]
  simp only [Matrix.diag, jacobiMat', hT.init', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← horth j, hT.pos, M.symm (Hs.mem_U y₀ hT.mem), Hs.weingarten_secondFF hT.mem]

/-- **Focal point of a hypersurface** along the normal geodesic `γ` (which leaves the hypersurface
at `φ y₀` with velocity `N y₀` at time `t₀`): a Jacobi field with hypersurface initial data
(`J(t₀) = Dφ w`, `D_t J(t₀) = S w`, `J(t₀) ≠ 0`) vanishing at a later time `b > t₀`.
This is the standard definition through Jacobi fields with submanifold boundary data
(O'Neill, *Semi-Riemannian Geometry*, 10.29–10.31); `normal_variation_data` shows that variation
fields of normal geodesic variations have exactly these data.  The characterisation of focal points
as critical points of the normal exponential map is **not** formalised. -/
def IsFocal (Hs : M.HypersurfacePatch Fs) (γ : ℝ → E) (S : Set ℝ) (t₀ : ℝ) (y₀ : Fs)
    (b : ℝ) : Prop :=
  M.IsGeodesic γ S ∧ t₀ ∈ S ∧ b ∈ S ∧ t₀ < b ∧ y₀ ∈ Hs.V ∧ γ t₀ = Hs.φ y₀ ∧
    deriv γ t₀ = Hs.N y₀ ∧
    ∃ (Jf : ℝ → E) (w : Fs), M.IsJacobiField γ Jf S ∧ Jf t₀ = fderiv ℝ Hs.φ y₀ w ∧
      M.covD γ Jf t₀ = Hs.weingarten y₀ w ∧ Jf t₀ ≠ 0 ∧ Jf b = 0

/-- **Degenerate focal tensor ⇒ focal point.** -/
theorem focal_of_det_zero {Hs : M.HypersurfacePatch Fs} {t₀ b : ℝ} {y₀ : Fs} {u : Fin d → Fs}
    (hSo : IsOpen S) (hSc : IsPreconnected S) (hF : M.IsTimelikeFrame γ e S)
    (hdim : Module.finrank ℝ E = d + 1) (hJ : ∀ j, M.IsJacobiField γ (J j) S) (ht₀ : t₀ ∈ S)
    (hb : b ∈ S) (htb : t₀ < b) (hT : M.IsFocalTensor Hs γ J t₀ y₀ u)
    (h0 : (M.jacobiMat γ e J t₀).det ≠ 0) (hdet : (M.jacobiMat γ e J b).det = 0) :
    M.IsFocal Hs γ S t₀ y₀ b := by
  have hJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0 := fun j => by
    rw [hT.vel, hT.init, hT.pos]; exact Hs.normal _ hT.mem _
  have hDJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0 := fun j => by
    rw [hT.vel, hT.init', hT.pos]; exact Hs.weingarten_perp hT.mem _
  have hperp : ∀ j, M.g (γ b) (deriv γ b) (J j b) = 0 := fun j =>
    (M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ht₀ (hJperp j)
      (hDJperp j) b hb).1
  obtain ⟨c, hc, hzero, hne⟩ := M.degenerate_timelike hF hdim hb h0 hperp hdet
  refine ⟨hF.isGeodesic M hSo hSc ⟨t₀, ht₀⟩, ht₀, hb, htb, hT.mem, hT.pos, hT.vel,
    fun τ => ∑ j, c j • J j τ, ∑ j, c j • u j, IsJacobiField.sum M hSo _ c fun j _ => hJ j,
    ?_, ?_, hne, hzero⟩
  · simp only [hT.init, map_sum, map_smul]
  · rw [M.covD_sum _ c J fun j _ => (hJ j t₀ ht₀).1, Hs.weingarten_sum]
    simp only [hT.init']

/-- **Budget focusing for a spacelike hypersurface (D3)**: under `Ric(T,T) ≥ −d a`, initial
expansion `θ(t₀) = −dκ` and the budget conditions, the normal geodesic meets a focal point of the
hypersurface in `(t₀, t₁]`. -/
theorem focal_of_budget {Hs : M.HypersurfacePatch Fs} {t₀ t₁ κ : ℝ} {y₀ : Fs} {u : Fin d → Fs}
    {α : ℝ → ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S) (hF : M.IsTimelikeFrame γ e S)
    (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d) (hJ : ∀ j, M.IsJacobiField γ (J j) S)
    (hsub : Icc t₀ t₁ ⊆ S) (hT : M.IsFocalTensor Hs γ J t₀ y₀ u)
    (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hθ0 : theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₀ t₁)) (hα_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t))
    (hbudget : ∫ t in t₀..t₁, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, α t) * (t₁ - t₀)) :
    ∃ b ∈ Ioc t₀ t₁, M.IsFocal Hs γ S t₀ y₀ b := by
  by_cases hTle : t₀ ≤ t₁
  swap
  · exfalso
    push Not at hTle
    have : (κ - ∫ t in t₀..t₁, α t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ S := hsub ⟨le_rfl, hTle⟩
  have hJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0 := fun j => by
    rw [hT.vel, hT.init, hT.pos]; exact Hs.normal _ hT.mem _
  have hDJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0 := fun j => by
    rw [hT.vel, hT.init', hT.pos]; exact Hs.weingarten_perp hT.mem _
  obtain ⟨b, hb, hdet⟩ := M.focusing_timelike hSo hSc hF hdim hd hJ hsub hJperp hDJperp h0
    (M.wronskian_focal hF hdim ht₀ hT) hθ0 hα_cont hα_nonneg hRic hbudget hlen
  exact ⟨b, hb, M.focal_of_det_zero hSo hSc hF hdim hJ ht₀ (hsub (Ioc_subset_Icc_self hb)) hb.1
    hT h0 hdet⟩

/-- **Hypersurface budget focusing with the initial expansion read off the second fundamental
form**: for an orthonormal choice `Dφ u_j = e_j(t₀)`, the hypothesis is
`Σ_j II(u_j,u_j) = d κ` (i.e. `θ(t₀) = −dκ`). -/
theorem focal_of_budget_secondFF {Hs : M.HypersurfacePatch Fs} {t₀ t₁ κ : ℝ} {y₀ : Fs}
    {u : Fin d → Fs} {α : ℝ → ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) (hsub : Icc t₀ t₁ ⊆ S)
    (hT : M.IsFocalTensor Hs γ J t₀ y₀ u) (horth : ∀ j, fderiv ℝ Hs.φ y₀ (u j) = e j t₀)
    (hII : ∑ j, Hs.secondFF y₀ (u j) (u j) = d * κ)
    (hα_cont : ContinuousOn α (Icc t₀ t₁)) (hα_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t))
    (hbudget : ∫ t in t₀..t₁, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, α t) * (t₁ - t₀)) :
    ∃ b ∈ Ioc t₀ t₁, M.IsFocal Hs γ S t₀ y₀ b := by
  by_cases hTle : t₀ ≤ t₁
  swap
  · exfalso
    push Not at hTle
    have : (κ - ∫ t in t₀..t₁, α t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ S := hsub ⟨le_rfl, hTle⟩
  obtain ⟨hA1, hθ⟩ := M.theta_focal hF ht₀ hT horth
  refine M.focal_of_budget hSo hSc hF hdim hd hJ hsub hT (by rw [hA1]; simp) ?_ hα_cont
    hα_nonneg hRic hbudget hlen
  rw [hθ, hII]

end LorentzMetric

end SingularityLab.Geometry
