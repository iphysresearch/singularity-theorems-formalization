import SingularityLab.Geometry.Focal

/-!
# SG-02 B: independence of the transverse frame / screen choice

For two parallel frames `e, e'` along the same geodesic (timelike: orthonormal frames of `T⊥`;
null: screens of two null frames `(k,l,e)`, `(k,l',e')` with possibly different auxiliary null
vectors `l, l'`), let `O_{ij} = g(e'_i, e_j)`.  Then

* `O Oᵀ = I`, `A' = O A`, `P' = O P`, `K' = O K Oᵀ` (`frameChange_timelike`, `frameChange_null`);
* `O` is constant along the geodesic (`frameChange_const`);
* consequently the vanishing of `det A` is frame independent (`det_zero_iff_of_frameChange`, no
  non-degeneracy assumption), and on the regular branch `θ`, `‖Σ‖²_F`, `det A(t)/det A(t₀)` (hence
  the amplitude `W`) are the same for both choices (`invariants_of_frameChange`).

In the null case the `k`-components of the screen vectors are discarded: everything is computed
on `k⊥ / span k`, so the auxiliary `l` does not affect any of these conclusions.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

/-- Change-of-frame matrix `O_{ij} = g(e'_i, e_j)`. -/
noncomputable def frameChange (γ : ℝ → E) (e e' : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => M.g (γ t) (e' i t) (e j t)

variable {γ : ℝ → E} {e e' J : Fin d → ℝ → E} {S : Set ℝ}

/-- Abstract core: from `g(e'_i, Y) = Σ_k O_ik g(e_k, Y)` on the relevant vectors and the
curvature relation, derive the matrix relations. -/
theorem frameChange_core {t : ℝ} (hx : γ t ∈ M.U)
    (hpar : ∀ i Y, M.g (γ t) (deriv γ t) Y = 0 →
      M.g (γ t) (e' i t) Y = ∑ k, M.frameChange γ e e' t i k * M.g (γ t) (e k t) Y)
    (hR : ∀ j, M.riem (γ t) (e' j t) (deriv γ t) (deriv γ t) =
      ∑ l, M.frameChange γ e e' t j l • M.riem (γ t) (e l t) (deriv γ t) (deriv γ t))
    (he' : ∀ j, M.g (γ t) (deriv γ t) (e' j t) = 0)
    (hee' : ∀ i j, M.g (γ t) (e' i t) (e' j t) = if i = j then 1 else 0)
    (hJ : ∀ j, M.g (γ t) (deriv γ t) (J j t) = 0)
    (hDJ : ∀ j, M.g (γ t) (deriv γ t) (M.covD γ (J j) t) = 0) :
    M.frameChange γ e e' t * (M.frameChange γ e e' t)ᵀ = 1 ∧
      M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
      M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t)ᵀ := by
  set O := M.frameChange γ e e' t
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hee', hpar i _ (he' j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, O, frameChange]
    rw [M.symm hx (e k t)]
  · ext i j
    rw [Matrix.mul_apply]
    exact hpar i _ (hJ j)
  · ext i j
    rw [Matrix.mul_apply]
    exact hpar i _ (hDJ j)
  · ext i j
    have h1 := hpar i _ (M.g_riem_tangent hx (e' j t) (deriv γ t))
    simp only [tidal]
    rw [h1, hR j]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [tidal]
    ring

/-- **Change of orthonormal frame of `T⊥` (timelike).** -/
theorem frameChange_timelike (hF : M.IsTimelikeFrame γ e S) (hF' : M.IsTimelikeFrame γ e' S)
    (hdim : Module.finrank ℝ E = d + 1) {t : ℝ} (ht : t ∈ S)
    (hJ : ∀ j, M.g (γ t) (deriv γ t) (J j t) = 0)
    (hDJ : ∀ j, M.g (γ t) (deriv γ t) (M.covD γ (J j) t) = 0) :
    M.frameChange γ e e' t * (M.frameChange γ e e' t)ᵀ = 1 ∧
      M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
      M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t)ᵀ := by
  have hx := hF.mem_U t ht
  have hexp : ∀ j, e' j t = ∑ l, M.frameChange γ e e' t j l • e l t := fun j => by
    conv_lhs => rw [M.timelike_expand hx (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht)
      hdim (hF'.perp t ht j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [frameChange]; rw [M.symm hx]
  refine M.frameChange_core hx (fun i Y hY => ?_) (fun j => ?_) (hF'.perp t ht)
    (hF'.orthonormal t ht) hJ hDJ
  · conv_lhs => rw [hexp i]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  · conv_lhs => rw [hexp j]
    exact M.riem_sum _ _ _ _ _

/-- **Change of screen (null), including a change of the auxiliary null vector.** -/
theorem frameChange_null {l l' : ℝ → E} (hF : M.IsNullFrame γ l e S)
    (hF' : M.IsNullFrame γ l' e' S) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ} (ht : t ∈ S)
    (hJ : ∀ j, M.g (γ t) (deriv γ t) (J j t) = 0)
    (hDJ : ∀ j, M.g (γ t) (deriv γ t) (M.covD γ (J j) t) = 0) :
    M.frameChange γ e e' t * (M.frameChange γ e e' t)ᵀ = 1 ∧
      M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
      M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t)ᵀ := by
  have hx := hF.mem_U t ht
  have hexp : ∀ j, e' j t = -M.g (γ t) (l t) (e' j t) • deriv γ t +
      ∑ m, M.frameChange γ e e' t j m • e m t := fun j => by
    conv_lhs => rw [M.null_expand hx (hF.null t ht) (hF.null_l t ht) (hF.cross t ht)
      (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hF'.perp_k t ht j)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [frameChange]; rw [M.symm hx]
  refine M.frameChange_core hx (fun i Y hY => ?_) (fun j => ?_) (hF'.perp_k t ht)
    (hF'.orthonormal t ht) hJ hDJ
  · conv_lhs => rw [hexp i]
    simp only [map_add, map_sum, map_smul, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, hY, mul_zero, zero_add]
  · conv_lhs => rw [hexp j]
    have hadd := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_add
      (-M.g (γ t) (l t) (e' j t) • deriv γ t) (∑ m, M.frameChange γ e e' t j m • e m t)
    simp only [riemOp_apply, map_smul, M.riem_self, smul_zero, zero_add] at hadd
    rw [hadd]
    exact M.riem_sum _ _ _ _ _

/-- The change-of-frame matrix is constant along the geodesic (both frames parallel). -/
theorem frameChange_const (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hx : ∀ t ∈ S, γ t ∈ M.U) (hγ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t)
    (he : ∀ i, ∀ t ∈ S, HasDerivAt (e i) (-M.Γ (γ t) (deriv γ t) (e i t)) t)
    (he' : ∀ i, ∀ t ∈ S, HasDerivAt (e' i) (-M.Γ (γ t) (deriv γ t) (e' i t)) t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    M.frameChange γ e e' s = M.frameChange γ e e' t := by
  ext i j
  exact M.g_const_of_covD_zero hSo hSc hx (fun u hu => (hγ u hu).differentiableAt)
    (fun u hu => (he' i u hu).differentiableAt) (fun u hu => (he j u hu).differentiableAt)
    (fun u hu => M.covD_eq_zero_of_parallel (he' i u hu))
    (fun u hu => M.covD_eq_zero_of_parallel (he j u hu)) hs ht

/-- **Degeneration is frame independent**: if `A' = O A` with `O Oᵀ = I`, then
`det A' = 0 ↔ det A = 0` (no non-degeneracy assumption). -/
theorem det_zero_iff_of_frameChange {O A A' : Matrix (Fin d) (Fin d) ℝ} (hO : O * Oᵀ = 1)
    (hA : A' = O * A) : A'.det = 0 ↔ A.det = 0 := by
  have hdO : O.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hO
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [hA, Matrix.det_mul]
  constructor
  · intro h; rcases mul_eq_zero.1 h with h | h
    · exact absurd h hdO
    · exact h
  · intro h; rw [h, mul_zero]

/-- **Invariance of the scalar conclusions on the regular branch** under a constant orthogonal
change of frame: if `det A(t) ≠ 0` and `det A(t₀) ≠ 0`, then `θ`, `‖Σ‖²_F` and
`det A(t)/det A(t₀)` (hence the amplitude `W`) agree. -/
theorem invariants_of_frameChange {O : Matrix (Fin d) (Fin d) ℝ} (hO : O * Oᵀ = 1)
    {A A' P P' : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}
    (hAt : A' t = O * A t) (hAt₀ : A' t₀ = O * A t₀) (hP : P' t = O * P t)
    (hdet : (A t).det ≠ 0) (hdet₀ : (A t₀).det ≠ 0) :
    theta (A' t) (P' t) = theta (A t) (P t) ∧
      frobSq (shear (A' t) (P' t)) = frobSq (shear (A t) (P t)) ∧
      detRatio A' t₀ t = detRatio A t₀ t := by
  have hO' : Oᵀ * O = 1 := (mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℝ rfl).mp hO
  have hdO : O.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hO
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [hAt, hP]
  refine ⟨theta_frame_change hO' hdet, shear_frame_change hO' hdet, ?_⟩
  simp only [detRatio, hAt, hAt₀, Matrix.det_mul]
  field_simp

end LorentzMetric

end SingularityLab.Geometry
