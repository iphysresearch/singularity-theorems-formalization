import SingularityLab.Geometry.IndexForm
import SingularityLab.Geometry.ConjugateNull

/-!
# SG-02 E: null-screen index form and the hypersurface (focal) index form

**Null geodesics.**  For `X ⊥ k` with `D_t X ⊥ k` (along a curve with `X ⊥ k` throughout,
`D_t X ⊥ k` follows since `k` is parallel):

* `indexIntegrandGeom_quotient`: the integrand is unchanged by `X ↦ X + f k` — the index form lives
  on the screen quotient `k⊥ / span k` (the trivial tangential degeneracy is removed);
* `index_integrand_frame_null`: in a null frame `(k, l, e)` it equals `|V'|² − ⟨K V, V⟩` with the
  screen components `V_i = g(e_i, X)`;
* `conjugate_of_index_neg_null`: a negative index value forces a point conjugate to `a`.

**Hypersurface initial end.**  For the focal tensor of a `HypersurfacePatch` with orthonormal
choice `Dφ u_j = e_j(t₀)`, and a test field with `X(t₀) = Dφ w`, `X(b) = 0`, the hypersurface
index form is `I(X) − II(w,w)` (boundary term from the Weingarten map, sign consistent with
`θ(t₀) = −Σ II(u_j,u_j)` in `theta_focal`):

* `MatrixODE.index_focal_eq` / `index_focal_nonneg`: `I + ⟨B(t₀)V,V⟩ = ∫|V' − BV|² ≥ 0` without
  focal point;
* `focal_of_index_neg`: `I(X) − II(w,w) < 0` forces a focal point of the hypersurface in `(t₀, b]`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {V V' : ℝ → Fin d → ℝ} {S : Set ℝ}
  {a b : ℝ}

/-- **Index form with free initial end** (Picone, regular branch on `[a,b]`, `V(b) = 0`):
`I(V) + ⟨B(a)V(a),V(a)⟩ = ∫|V' − BV|² ≥ 0`. -/
theorem index_focal_nonneg (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hB : ∀ t ∈ Icc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t))
    (hdet : ∀ t ∈ Icc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVb : V b = 0) :
    0 ≤ indexForm K V V' a b + (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by
  rw [index_eq_picone hab hsub hA hP hKc hB hdet hV hV'c, hVb]
  simp only [dotProduct_zero, add_zero, sub_add_cancel]
  exact intervalIntegral.integral_nonneg hab fun t _ => dot_self_nonneg _

end SingularityLab.MatrixODE

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Fs : Type*} [NormedAddCommGroup Fs] [NormedSpace ℝ Fs]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Null

variable {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}

/-- Covariant derivative of `X + f γ'` along a geodesic: `D(X + f γ') = DX + f' γ'`. -/
theorem covD_add_tangent {t : ℝ} {f : ℝ → ℝ}
    (hTd : HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t)
    (hf : DifferentiableAt ℝ f t) (hXd : DifferentiableAt ℝ X t) :
    M.covD γ (fun s => X s + f s • deriv γ s) t = M.covD γ X t + deriv f t • deriv γ t := by
  have hd : HasDerivAt (fun s => X s + f s • deriv γ s)
      (deriv X t + (f t • -M.Γ (γ t) (deriv γ t) (deriv γ t) + deriv f t • deriv γ t)) t :=
    hXd.hasDerivAt.add (hf.hasDerivAt.fun_smul hTd)
  simp only [covD, hd.deriv, map_add, map_smul, smul_neg]
  abel

/-- **The null index integrand lives on the screen quotient**: adding a multiple of the tangent
does not change it. -/
theorem indexIntegrandGeom_quotient (hF : M.IsNullFrame γ l e S) {t : ℝ} (ht : t ∈ S)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t) (hXd : DifferentiableAt ℝ X t)
    (hDX : M.g (γ t) (deriv γ t) (M.covD γ X t) = 0) :
    M.indexIntegrandGeom γ (fun s => X s + f s • deriv γ s) t = M.indexIntegrandGeom γ X t := by
  have hx := hF.mem_U t ht
  have hk := hF.null t ht
  have hcov := M.covD_add_tangent (hF.geodesic t ht) hf hXd
  have hR : M.riem (γ t) (X t + f t • deriv γ t) (deriv γ t) (deriv γ t) =
      M.riem (γ t) (X t) (deriv γ t) (deriv γ t) := by
    have h := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_add (X t) (f t • deriv γ t)
    have h2 := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_smul (f t) (deriv γ t)
    simp only [riemOp_apply] at h h2
    rw [h, h2, M.riem_self, smul_zero, add_zero]
  have hRk : M.g (γ t) (M.riem (γ t) (X t) (deriv γ t) (deriv γ t)) (deriv γ t) = 0 := by
    rw [M.symm hx]; exact M.g_riem_tangent hx _ _
  have hDXk : M.g (γ t) (M.covD γ X t) (deriv γ t) = 0 := by rw [M.symm hx]; exact hDX
  simp only [indexIntegrandGeom]
  rw [hcov, hR]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hk, hDX, hDXk,
    hRk]
  ring

/-- **Quotient invariance of the null index form** on a whole interval. -/
theorem indexGeom_quotient (hF : M.IsNullFrame γ l e S) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) {f : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hXd : ∀ t ∈ Icc a b, DifferentiableAt ℝ X t)
    (hDX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (M.covD γ X t) = 0) :
    M.indexGeom γ (fun s => X s + f s • deriv γ s) a b = M.indexGeom γ X a b := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  exact M.indexIntegrandGeom_quotient hF (hsub ht) (hf t ht) (hXd t ht) (hDX t ht)

/-- Parseval for vectors orthogonal to `k` in a null frame. -/
theorem parseval_null {x k l : E} {f : Fin d → E} (hx : x ∈ M.U) (hk : M.g x k k = 0)
    (hl : M.g x l l = 0) (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (f i) = 0)
    (hle : ∀ i, M.g x l (f i) = 0) (hff : ∀ i j, M.g x (f i) (f j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {Y Z : E} (hY : M.g x k Y = 0) (hZ : M.g x k Z = 0) :
    M.g x Y Z = ∑ i, M.g x (f i) Y * M.g x (f i) Z := by
  conv_lhs => rw [M.null_expand hx hk hl hkl hke hle hff hdim hY]
  simp only [map_add, map_sum, map_smul, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, hZ, mul_zero, zero_add]

/-- **Null index integrand in a null frame** (screen components). -/
theorem index_integrand_frame_null (hF : M.IsNullFrame γ l e S)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ} (ht : t ∈ S)
    (hX : M.g (γ t) (deriv γ t) (X t) = 0) (hDX : M.g (γ t) (deriv γ t) (M.covD γ X t) = 0) :
    M.indexIntegrandGeom γ X t =
      indexIntegrand (M.tidal γ e t) (M.comps γ e X t) (M.comps γ e (M.covD γ X) t) := by
  have hx := hF.mem_U t ht
  have hpar := fun {Y Z : E} (hY : M.g (γ t) (deriv γ t) Y = 0) (hZ : M.g (γ t) (deriv γ t) Z = 0) =>
    M.parseval_null hx (hF.null t ht) (hF.null_l t ht) (hF.cross t ht) (hF.perp_k t ht)
      (hF.perp_l t ht) (hF.orthonormal t ht) hdim hY hZ
  have hRk : M.g (γ t) (deriv γ t) (M.riem (γ t) (X t) (deriv γ t) (deriv γ t)) = 0 :=
    M.g_riem_tangent hx _ _
  have hexp := M.null_expand hx (hF.null t ht) (hF.null_l t ht) (hF.cross t ht) (hF.perp_k t ht)
    (hF.perp_l t ht) (hF.orthonormal t ht) hdim hX
  simp only [indexIntegrandGeom, indexIntegrand]
  rw [hpar hDX hDX, M.symm hx (M.riem _ _ _ _), hpar hX hRk]
  congr 1
  have hRX : M.riem (γ t) (X t) (deriv γ t) (deriv γ t) =
      ∑ j, M.g (γ t) (e j t) (X t) • M.riem (γ t) (e j t) (deriv γ t) (deriv γ t) := by
    conv_lhs => rw [hexp]
    have h := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_add
      (-M.g (γ t) (l t) (X t) • deriv γ t) (∑ i, M.g (γ t) (e i t) (X t) • e i t)
    have h2 := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_smul (-M.g (γ t) (l t) (X t))
      (deriv γ t)
    simp only [riemOp_apply] at h h2
    rw [h, h2, M.riem_self, smul_zero, zero_add]
    exact M.riem_sum _ _ _ _ _
  simp only [dotProduct, comps, Matrix.mulVec, tidal, hRX, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hasVDerivAt_comps_null (hF : M.IsNullFrame γ l e S) {t : ℝ} (ht : t ∈ S)
    (hXd : DifferentiableAt ℝ X t) :
    HasVDerivAt (M.comps γ e X) (M.comps γ e (M.covD γ X) t) t := fun i =>
  M.hasDerivAt_g_parallel (hF.mem_U t ht) (hF.hasDerivAt_γ t ht) (hF.parallel i t ht) hXd

/-- **Null geodesics: a strictly negative (screen) index value forces a conjugate point.** -/
theorem conjugate_of_index_neg_null (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    {J : Fin d → ℝ → E} (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a)
    (hX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (X t) = 0)
    (hDX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (M.covD γ X t) = 0)
    (hXd : ∀ t ∈ Icc a b, DifferentiableAt ℝ X t)
    (hDXc : ∀ t ∈ Icc a b, ContinuousAt (M.covD γ X) t) (hXa : X a = 0) (hXb : X b = 0)
    (hneg : M.indexGeom γ X a b < 0) :
    ∃ t ∈ Ioc a b, M.IsConjugate γ S a t := by
  have ha : a ∈ S := hsub ⟨le_rfl, hab⟩
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 ∧
      M.g (γ t) (deriv γ t) (M.covD γ (J j) t) = 0 := fun j t ht =>
    M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ha
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp_k a ha j) t ht
  obtain ⟨hA, hP, hK⟩ := M.null_matrix_data hSo hSc hF hdim hJ ha
    (fun j => (hperp j a ha).1) (fun j => (hperp j a ha).2)
  have hAa : M.jacobiMat γ e J a = 0 := by ext i j; simp [jacobiMat, hJa]
  have hPa : M.jacobiMat' γ e J a = 1 := by
    ext i j; simp [jacobiMat', hDJa, hF.orthonormal a ha, Matrix.one_apply]
  have hKc : ∀ t ∈ Icc a b, ContinuousAt (M.tidal γ e) t := fun t ht =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      M.continuousAt_tidal (hF.mem_U t (hsub ht)) (hF.hasDerivAt_γ t (hsub ht))
        (hF.geodesic t (hsub ht)).continuousAt
        (fun i => (hF.parallel i t (hsub ht)).continuousAt) i j
  have hV'c : ∀ t ∈ Icc a b, ContinuousAt (M.comps γ e (M.covD γ X)) t := fun t ht =>
    continuousAt_pi.2 fun i => by
      have hg : ContinuousAt (fun s => M.g (γ s)) t :=
        (M.differentiableAt_g (hF.mem_U t (hsub ht))).continuousAt.comp
          (hF.hasDerivAt_γ t (hsub ht)).continuousAt
      exact (hg.clm_apply (hF.parallel i t (hsub ht)).continuousAt).clm_apply (hDXc t ht)
  have heq : M.indexGeom γ X a b =
      indexForm (M.tidal γ e) (M.comps γ e X) (M.comps γ e (M.covD γ X)) a b := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact M.index_integrand_frame_null hF hdim (hsub ht) (hX t ht) (hDX t ht)
  rw [heq] at hneg
  obtain ⟨t, ht, hdet⟩ := det_zero_of_index_neg hSo hSc hab hsub hA hP hK hKc hAa hPa
    (fun t ht => M.hasVDerivAt_comps_null hF (hsub ht) (hXd t ht)) hV'c
    (by funext i; simp [comps, hXa]) (by funext i; simp [comps, hXb]) hneg
  exact ⟨t, ht, M.conjugate_of_det_zero_null hSo hSc hF hdim hJ ha (hsub (Ioc_subset_Icc_self ht))
    ht.1 hJa hDJa hdet⟩

/-- **Screen-quotient test fields**: the endpoint conditions only need to hold modulo `k`
(`X(a), X(b) ∈ span k`).  A negative null index value then forces a conjugate point. -/
theorem conjugate_of_index_neg_null_quot (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    {J : Fin d → ℝ → E} (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S) (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a)
    (hX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (X t) = 0)
    (hDX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (M.covD γ X t) = 0)
    (hXd : ∀ t ∈ S, DifferentiableAt ℝ X t)
    (hDXc : ∀ t ∈ Icc a b, ContinuousAt (M.covD γ X) t) {α β : ℝ}
    (hXa : X a = α • deriv γ a) (hXb : X b = β • deriv γ b)
    (hneg : M.indexGeom γ X a b < 0) :
    ∃ t ∈ Ioc a b, M.IsConjugate γ S a t := by
  rcases eq_or_lt_of_le hab with h | hlt
  · exfalso; subst h; simp [indexGeom] at hneg
  have hba : b - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hlt)
  set f : ℝ → ℝ := fun t => -(α + (β - α) * ((t - a) / (b - a)))
  have hf : ∀ t, HasDerivAt f (-((β - α) / (b - a))) t := fun t => by
    have h := ((((hasDerivAt_id' t).sub_const a).div_const (b - a)).const_mul (β - α)).const_add
      α |>.fun_neg
    exact h.congr_deriv (by ring)
  set X' : ℝ → E := fun s => X s + f s • deriv γ s
  have hcov : ∀ t ∈ S, M.covD γ X' t = M.covD γ X t + deriv f t • deriv γ t := fun t ht =>
    M.covD_add_tangent (hF.geodesic t ht) (hf t).differentiableAt (hXd t ht)
  have hX'd : ∀ t ∈ S, DifferentiableAt ℝ X' t := fun t ht =>
    (hXd t ht).add ((hf t).differentiableAt.smul (hF.geodesic t ht).differentiableAt)
  have heq : M.indexGeom γ X' a b = M.indexGeom γ X a b :=
    M.indexGeom_quotient hF hab hsub (fun t _ => (hf t).differentiableAt)
      (fun t ht => hXd t (hsub ht)) hDX
  refine M.conjugate_of_index_neg_null hSo hSc hF hdim hJ hab hsub hJa hDJa
    (X := X') (fun t ht => ?_) (fun t ht => ?_) (fun t ht => hX'd t (hsub ht)) (fun t ht => ?_)
    ?_ ?_ (by rw [heq]; exact hneg)
  · simp only [X', map_add, map_smul, smul_eq_mul, hX t ht, hF.null t (hsub ht), mul_zero,
      add_zero]
  · rw [hcov t (hsub ht)]
    simp only [map_add, map_smul, smul_eq_mul, hDX t ht, hF.null t (hsub ht), mul_zero, add_zero]
  · have hev : M.covD γ X' =ᶠ[𝓝 t] fun s => M.covD γ X s + deriv f s • deriv γ s :=
      Filter.mem_of_superset (hSo.mem_nhds (hsub ht)) hcov
    refine ContinuousAt.congr ?_ hev.symm
    have hdf : deriv f = fun _ => -((β - α) / (b - a)) := funext fun s => (hf s).deriv
    rw [hdf]
    exact (hDXc t ht).add (continuousAt_const.smul (hF.geodesic t (hsub ht)).continuousAt)
  · simp only [X', hXa, f, sub_self, zero_div, mul_zero, add_zero, neg_smul, add_neg_cancel]
  · simp only [X', hXb, f, div_self hba, mul_one, add_sub_cancel, neg_smul, add_neg_cancel]

end Null

section Focal

variable {γ X : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

/-- **A negative hypersurface index value forces a focal point.**  With the focal tensor of a
hypersurface patch (orthonormal choice `Dφ u_j = e_j(t₀)`) and a test field `X ⊥ γ'`,
`D_t X ⊥ γ'`, `X(t₀) = Dφ w`, `X(b) = 0`: if `I(X) − II(w,w) < 0`, a focal point of the
hypersurface lies in `(t₀, b]`. -/
theorem focal_of_index_neg {Hs : M.HypersurfacePatch Fs} {t₀ b : ℝ} {y₀ : Fs} {u : Fin d → Fs}
    (hSo : IsOpen S) (hSc : IsPreconnected S) (hF : M.IsTimelikeFrame γ e S)
    (hdim : Module.finrank ℝ E = d + 1) (hJ : ∀ j, M.IsJacobiField γ (J j) S)
    (htb : t₀ ≤ b) (hsub : Icc t₀ b ⊆ S) (hT : M.IsFocalTensor Hs γ J t₀ y₀ u)
    (horth : ∀ j, fderiv ℝ Hs.φ y₀ (u j) = e j t₀)
    (hX : ∀ t ∈ Icc t₀ b, M.g (γ t) (deriv γ t) (X t) = 0)
    (hDX : ∀ t ∈ Icc t₀ b, M.g (γ t) (deriv γ t) (M.covD γ X t) = 0)
    (hXd : ∀ t ∈ Icc t₀ b, DifferentiableAt ℝ X t)
    (hDXc : ∀ t ∈ Icc t₀ b, ContinuousAt (M.covD γ X) t) {w : Fs}
    (hXt₀ : X t₀ = fderiv ℝ Hs.φ y₀ w) (hXb : X b = 0)
    (hneg : M.indexGeom γ X t₀ b - Hs.secondFF y₀ w w < 0) :
    ∃ t ∈ Ioc t₀ b, M.IsFocal Hs γ S t₀ y₀ t := by
  by_contra hno
  push Not at hno
  have ht₀ : t₀ ∈ S := hsub ⟨le_rfl, htb⟩
  have hx := hF.mem_U t₀ ht₀
  obtain ⟨hA1, -⟩ := M.theta_focal hF ht₀ hT horth
  have h0 : (M.jacobiMat γ e J t₀).det ≠ 0 := by rw [hA1]; simp
  have hdet : ∀ t ∈ Icc t₀ b, (M.jacobiMat γ e J t).det ≠ 0 := by
    intro t ht hzero
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hzero; exact h0 hzero
    · exact hno t ⟨h, ht.2⟩ (M.focal_of_det_zero hSo hSc hF hdim hJ ht₀ (hsub ht) h hT h0 hzero)
  have hJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0 := fun j => by
    rw [hT.vel, hT.init, hT.pos]; exact Hs.normal _ hT.mem _
  have hDJperp : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0 := fun j => by
    rw [hT.vel, hT.init', hT.pos]; exact Hs.weingarten_perp hT.mem _
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ht₀ hJperp hDJperp
  have hW0 := M.wronskian_focal hF hdim ht₀ hT
  have hB : ∀ t ∈ Icc t₀ b, (expTensor (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t))ᵀ =
      expTensor (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) := fun t ht =>
    B_symm (by rw [wronskian_const hSo hSc hA hP hK (hsub ht) ht₀, hW0]) (hdet t ht)
  have hKc : ∀ t ∈ Icc t₀ b, ContinuousAt (M.tidal γ e) t := fun t ht =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      M.continuousAt_tidal (hF.mem_U t (hsub ht)) (hF.hasDerivAt_γ t (hsub ht))
        (hF.geodesic t (hsub ht)).continuousAt
        (fun i => (hF.parallel i t (hsub ht)).continuousAt) i j
  have hV'c : ∀ t ∈ Icc t₀ b, ContinuousAt (M.comps γ e (M.covD γ X)) t := fun t ht =>
    continuousAt_pi.2 fun i => by
      have hg : ContinuousAt (fun s => M.g (γ s)) t :=
        (M.differentiableAt_g (hF.mem_U t (hsub ht))).continuousAt.comp
          (hF.hasDerivAt_γ t (hsub ht)).continuousAt
      exact (hg.clm_apply (hF.parallel i t (hsub ht)).continuousAt).clm_apply (hDXc t ht)
  have hnn := index_focal_nonneg htb hsub hA hP hKc hB hdet
    (fun t ht => M.hasVDerivAt_comps hF (hsub ht) (hXd t ht)) hV'c
    (by funext i; simp [comps, hXb])
  rw [← M.indexGeom_eq_frame hF hdim htb hsub hX hDX] at hnn
  -- the boundary term is `−II(w,w)`
  set V := M.comps γ e X t₀
  have hw : w = ∑ j, V j • u j := by
    apply Hs.immersion y₀ hT.mem
    rw [← hXt₀, map_sum]
    simp only [map_smul, horth]
    have hexp := M.timelike_expand hx (hF.unit t₀ ht₀) (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀) hdim
      (hX t₀ ⟨le_rfl, htb⟩)
    conv_lhs => rw [hexp]
    rfl
  have hbd : (expTensor (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) *ᵥ V) ⬝ᵥ V =
      -Hs.secondFF y₀ w w := by
    rw [expTensor, hA1, inv_one, Matrix.mul_one]
    have hP' : ∀ i j, M.jacobiMat' γ e J t₀ i j = M.g (γ t₀) (e i t₀) (Hs.weingarten y₀ (u j)) :=
      fun i j => by simp [jacobiMat', hT.init']
    have hS : Hs.weingarten y₀ w = ∑ j, V j • Hs.weingarten y₀ (u j) := by
      rw [hw, Hs.weingarten_sum]
    rw [← Hs.weingarten_secondFF hT.mem, ← hXt₀, M.symm (Hs.mem_U y₀ hT.mem), ← hT.pos]
    rw [M.parseval_timelike hx (hF.unit t₀ ht₀) (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀) hdim
      (hX t₀ ⟨le_rfl, htb⟩)]
    simp only [dotProduct, Matrix.mulVec, hP', hS, map_sum, map_smul, smul_eq_mul, V, comps]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hbd] at hnn
  linarith

end Focal

end LorentzMetric

end SingularityLab.Geometry
