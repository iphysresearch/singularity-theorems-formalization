import SingularityLab.Geometry.Focal
import SingularityLab.MatrixODE.IndexForm

/-!
# SG-02 E: the geometric index form

For a vector field `X` along a unit timelike geodesic `γ` (`T = γ'`), with `X ⊥ T`:

  `I(X) = ∫_a^b ( g(D_t X, D_t X) − g(R(X,T)T, X) ) dt`

(built from the same `covD`, `riem`, `g`; it does not refer to any frame).

* `index_integrand_frame`: in a parallel orthonormal frame, the integrand equals
  `|V'|² − ⟨K V, V⟩` with `V_i = g(e_i, X)`, `V'_i = g(e_i, D_t X)`, `K = tidal`; hence
  `indexGeom_eq_frame` — the frame-level index form is frame independent.
* `jacobi_ibp`: for a Jacobi field `J`,
  `∫_a^b (g(DJ, DX) − g(R(J,T)T, X)) = g(DJ,X)(b) − g(DJ,X)(a)`.
* `conjugate_of_index_neg`: if a test field with `X(a) = X(b) = 0` has `I(X) < 0`, then some
  `t ∈ (a, b]` is (point-)conjugate to `a`.  Contrapositive: without conjugate points in `(a,b]`,
  `I ≥ 0` (`MatrixODE.index_nonneg_point_source`).
**Not claimed**: the second-variation formula relating `I` to the second derivative of the
length of a curve variation, hence no geometric non-maximality statement is made here.
Coordinate-local model, smooth metric; null-screen and hypersurface versions are in
`Geometry.IndexFormExtra`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

/-- Geometric index-form integrand along `γ`. -/
noncomputable def indexIntegrandGeom (γ X : ℝ → E) (t : ℝ) : ℝ :=
  M.g (γ t) (M.covD γ X t) (M.covD γ X t) -
    M.g (γ t) (M.riem (γ t) (X t) (deriv γ t) (deriv γ t)) (X t)

/-- Geometric index form on `[a,b]`. -/
noncomputable def indexGeom (γ X : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, M.indexIntegrandGeom γ X t

/-- Frame components of a field along `γ`. -/
noncomputable def comps (γ : ℝ → E) (e : Fin d → ℝ → E) (X : ℝ → E) (t : ℝ) : Fin d → ℝ :=
  fun i => M.g (γ t) (e i t) (X t)

variable {γ X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}

/-- **Index integrand in a parallel orthonormal frame.** -/
theorem index_integrand_frame (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    {t : ℝ} (ht : t ∈ S) (hX : M.g (γ t) (deriv γ t) (X t) = 0)
    (hDX : M.g (γ t) (deriv γ t) (M.covD γ X t) = 0) :
    M.indexIntegrandGeom γ X t =
      indexIntegrand (M.tidal γ e t) (M.comps γ e X t) (M.comps γ e (M.covD γ X) t) := by
  have hx := hF.mem_U t ht
  have hpar : ∀ Y Z, M.g (γ t) (deriv γ t) Y = 0 →
      M.g (γ t) Y Z = ∑ k, M.g (γ t) (e k t) Y * M.g (γ t) (e k t) Z := fun Y Z hY =>
    M.parseval_timelike hx (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht) hdim hY
  have hexp := M.timelike_expand hx (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht) hdim hX
  simp only [indexIntegrandGeom, indexIntegrand]
  rw [hpar _ _ hDX, M.symm hx (M.riem _ _ _ _), hpar _ _ hX]
  congr 1
  have hRX : M.riem (γ t) (X t) (deriv γ t) (deriv γ t) =
      ∑ j, M.g (γ t) (e j t) (X t) • M.riem (γ t) (e j t) (deriv γ t) (deriv γ t) := by
    conv_lhs => rw [hexp]
    exact M.riem_sum _ _ _ _ _
  simp only [dotProduct, comps, Matrix.mulVec, tidal, hRX, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Components of a field have genuine derivatives given by the components of `D_t X`. -/
theorem hasVDerivAt_comps (hF : M.IsTimelikeFrame γ e S) {t : ℝ} (ht : t ∈ S)
    (hXd : DifferentiableAt ℝ X t) :
    HasVDerivAt (M.comps γ e X) (M.comps γ e (M.covD γ X) t) t := fun i =>
  M.hasDerivAt_g_parallel (hF.mem_U t ht) (hF.hasDerivAt_γ t ht) (hF.parallel i t ht) hXd

/-- **The geometric index form equals the frame index form** (so the latter does not depend on
the parallel orthonormal frame). -/
theorem indexGeom_eq_frame (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (X t) = 0)
    (hDX : ∀ t ∈ Icc a b, M.g (γ t) (deriv γ t) (M.covD γ X t) = 0) :
    M.indexGeom γ X a b = indexForm (M.tidal γ e) (M.comps γ e X) (M.comps γ e (M.covD γ X)) a b := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  exact M.index_integrand_frame hF hdim (hsub ht) (hX t ht) (hDX t ht)

/-- **Integration by parts for Jacobi fields.** -/
theorem jacobi_ibp {J : ℝ → E} (hJ : M.IsJacobiField γ J S) (hx : ∀ t ∈ S, γ t ∈ M.U)
    (hγ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) {a b : ℝ} (hsub : uIcc a b ⊆ S)
    (hXd : ∀ t ∈ uIcc a b, DifferentiableAt ℝ X t)
    (hint : IntervalIntegrable (fun t => M.g (γ t) (M.covD γ J t) (M.covD γ X t) -
      M.g (γ t) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t)) (X t)) volume a b) :
    ∫ t in a..b, (M.g (γ t) (M.covD γ J t) (M.covD γ X t) -
      M.g (γ t) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t)) (X t)) =
      M.g (γ b) (M.covD γ J b) (X b) - M.g (γ a) (M.covD γ J a) (X a) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun t => M.g (γ t) (M.covD γ J t) (X t))
    (fun t ht => ?_) hint
  have h := M.hasDerivAt_g_along (hx t (hsub ht)) (hγ t (hsub ht)).differentiableAt
    (hJ t (hsub ht)).2.1 (hXd t ht)
  refine h.congr_deriv ?_
  have hJJ : M.covD γ (M.covD γ J) t = -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) :=
    eq_neg_of_add_eq_zero_left (hJ t (hsub ht)).2.2
  rw [hJJ, map_neg]
  have hn : (-(M.g (γ t)) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t))) (X t) =
      -(M.g (γ t) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t)) (X t)) := rfl
  rw [hn]
  ring

/-- **A strictly negative index value forces a conjugate point.**  Let `J_j` be the point-source
Jacobi fields at `a` (`J_j(a) = 0`, `D_t J_j(a) = e_j(a)`).  If a test field `X ⊥ γ'` with
`D_t X ⊥ γ'`, `X(a) = X(b) = 0` (genuinely differentiable, `D_t X` continuous) has
`I(X) < 0`, then some `t ∈ (a,b]` is conjugate to `a`. -/
theorem conjugate_of_index_neg (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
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
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp a ha j) t ht
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ha
    (fun j => (hperp j a ha).1) (fun j => (hperp j a ha).2)
  obtain ⟨hAa, hPa⟩ := M.point_source_matrices hF ha hJa hDJa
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
  rw [M.indexGeom_eq_frame hF hdim hab hsub hX hDX] at hneg
  obtain ⟨t, ht, hdet⟩ := det_zero_of_index_neg hSo hSc hab hsub hA hP hK hKc hAa hPa
    (fun t ht => M.hasVDerivAt_comps hF (hsub ht) (hXd t ht)) hV'c
    (by funext i; simp [comps, hXa]) (by funext i; simp [comps, hXb]) hneg
  exact ⟨t, ht, M.conjugate_of_det_zero hSo hSc hF hdim hJ ha (hsub (Ioc_subset_Icc_self ht))
    ht.1 hJa hDJa hdet⟩

end LorentzMetric

end SingularityLab.Geometry
