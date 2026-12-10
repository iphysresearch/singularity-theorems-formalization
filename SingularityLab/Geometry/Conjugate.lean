import SingularityLab.Geometry.Raychaudhuri

/-!
# SG-02 D3: point-conjugate points and their relation to Jacobi-matrix degeneration

* `IsJacobiField.sum`: finite linear combinations of Jacobi fields are Jacobi fields.
* `IsConjugate γ S a b`: `γ` is a geodesic on the open connected parameter interval `S`,
  `a, b ∈ S`, `a < b`, and there is a Jacobi field on `S` with `J(a) = 0`, `D_t J(a) ≠ 0`,
  `J(b) = 0` (point–point conjugacy; nontrivial because its initial data are nonzero).
* `conjugate_of_det_zero`: for the **point-source Jacobi tensor** (`J_j(a) = 0`,
  `D_t J_j(a) = e_j(a)`, i.e. `A(a) = 0`, `A'(a) = I`), `det A(b) = 0` (with `b` in the frame
  domain) gives a conjugate point.  Its initial Wronskian vanishes (`wronskian_point_source`).
* `conjugate_of_budget`: **point source renormalised at a later non-degenerate time `t₁`**:
  the budget theorem is applied on `[t₁, t₂]` (where `A(t₁)` is invertible and `θ(t₁) = −dκ`),
  not at the point source itself, and yields a point conjugate to `a` in `(t₁, t₂]`.
The submanifold (hypersurface) focal version is in `Geometry.Focal`; the two notions are kept
separate.  Coordinate-local model (`LorentzMetric` on a chart domain, smooth metric); the passage
to a space-time is in `Geometry.Spacetime`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

/-- `covD` of a finite linear combination. -/
theorem covD_sum {γ : ℝ → E} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E) {t : ℝ}
    (hJ : ∀ j ∈ s, DifferentiableAt ℝ (J j) t) :
    M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • M.covD γ (J j) t := by
  have h : HasDerivAt (fun τ => ∑ j ∈ s, c j • J j τ) (∑ j ∈ s, c j • deriv (J j) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj).hasDerivAt.const_smul (c j)
  simp only [covD, h.deriv, map_sum, map_smul, smul_add, Finset.sum_add_distrib]

/-- **Linear combinations of Jacobi fields are Jacobi fields** (on an open set). -/
theorem IsJacobiField.sum {γ : ℝ → E} {S : Set ℝ} (hS : IsOpen S) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {J : ι → ℝ → E} (hJ : ∀ j ∈ s, M.IsJacobiField γ (J j) S) :
    M.IsJacobiField γ (fun τ => ∑ j ∈ s, c j • J j τ) S := by
  intro t ht
  have hev : M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) =ᶠ[𝓝 t]
      fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ :=
    Filter.mem_of_superset (hS.mem_nhds ht) fun τ hτ =>
      M.covD_sum s c J fun j hj => (hJ j hj τ hτ).1
  have hd : HasDerivAt (fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ)
      (∑ j ∈ s, c j • deriv (M.covD γ (J j)) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).2.1.hasDerivAt.const_smul (c j)
  refine ⟨(HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).1.hasDerivAt.const_smul (c j)).differentiableAt,
    (hd.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have h1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
      ∑ j ∈ s, c j • M.covD γ (M.covD γ (J j)) t := by
    have e1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
        deriv (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t +
          M.Γ (γ t) (deriv γ t) (M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t) := rfl
    have e2 : ∀ j, M.covD γ (M.covD γ (J j)) t =
        deriv (M.covD γ (J j)) t + M.Γ (γ t) (deriv γ t) (M.covD γ (J j) t) := fun j => rfl
    rw [e1, hev.deriv_eq, hd.deriv, hev.self_of_nhds]
    simp only [e2, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  rw [h1]
  have h2 : M.riem (γ t) (∑ j ∈ s, c j • J j t) (deriv γ t) (deriv γ t) =
      ∑ j ∈ s, c j • M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) := M.riem_sum _ _ s c _
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← smul_add, (hJ j hj t ht).2.2, smul_zero]

/-- **Point-conjugate points**: `b > a` is (future) conjugate to `a` along the geodesic `γ` on `S`. -/
def IsConjugate (γ : ℝ → E) (S : Set ℝ) (a b : ℝ) : Prop :=
  M.IsGeodesic γ S ∧ a ∈ S ∧ b ∈ S ∧ a < b ∧
    ∃ J : ℝ → E, M.IsJacobiField γ J S ∧ J a = 0 ∧ M.covD γ J a ≠ 0 ∧ J b = 0

/-- A frame domain that is an open connected nonempty set carries a geodesic. -/
theorem IsTimelikeFrame.isGeodesic {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsTimelikeFrame γ e S) (hSo : IsOpen S) (hSc : IsPreconnected S) (hne : S.Nonempty) :
    M.IsGeodesic γ S :=
  ⟨hSo, hSc, hne, hF.mem_U, hF.hasDerivAt_γ, hF.geodesic⟩

theorem IsNullFrame.isGeodesic {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsNullFrame γ l e S) (hSo : IsOpen S) (hSc : IsPreconnected S) (hne : S.Nonempty) :
    M.IsGeodesic γ S :=
  ⟨hSo, hSc, hne, hF.mem_U, hF.hasDerivAt_γ, hF.geodesic⟩

variable {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

/-- Point-source initial data: `A(a) = 0`, `A'(a) = I`. -/
theorem point_source_matrices (hF : M.IsTimelikeFrame γ e S) {a : ℝ} (ha : a ∈ S)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a) :
    M.jacobiMat γ e J a = 0 ∧ M.jacobiMat' γ e J a = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; simp [jacobiMat, hJa]
  · ext i j; simp [jacobiMat', hDJa, hF.orthonormal a ha, Matrix.one_apply]

/-- The point-source Jacobi tensor has zero Wronskian. -/
theorem wronskian_point_source (hF : M.IsTimelikeFrame γ e S) {a : ℝ} (ha : a ∈ S)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a) :
    wronskian (M.jacobiMat γ e J a) (M.jacobiMat' γ e J a) = 0 := by
  obtain ⟨h0, h1⟩ := M.point_source_matrices hF ha hJa hDJa
  simp [wronskian, h0, h1]

/-- **Degenerate point-source tensor ⇒ conjugate point.** -/
theorem conjugate_of_det_zero (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a)
    (hdet : (M.jacobiMat γ e J b).det = 0) : M.IsConjugate γ S a b := by
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 := fun j t ht =>
    (M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ha
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp a ha j) t ht).1
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨hF.isGeodesic M hSo hSc ⟨a, ha⟩, ha, hb, hab, fun τ => ∑ j, c j • J j τ,
    IsJacobiField.sum M hSo _ c fun j _ => hJ j, by simp [hJa], ?_, ?_⟩
  · rw [M.covD_sum _ c J fun j _ => (hJ j a ha).1]
    simp only [hDJa]
    intro h0
    apply hc
    ext i
    have := congrArg (M.g (γ a) (e i a)) h0
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hF.orthonormal a ha, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact this
  · have hv : M.g (γ b) (deriv γ b) (∑ j, c j • J j b) = 0 := by
      simp [map_sum, map_smul, hperp _ b hb]
    show ∑ j, c j • J j b = 0
    rw [M.timelike_expand (hF.mem_U b hb) (hF.unit b hb) (hF.perp b hb) (hF.orthonormal b hb)
      hdim hv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply] at h1
    have h2 : M.g (γ b) (e i b) (∑ j, c j • J j b) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2, zero_smul]

/-- **Budget focusing from a point source, renormalised at a later non-degenerate time
`t₁ > a`.**  If the point-source Jacobi tensor is invertible at `t₁` with expansion
`θ(t₁) = −dκ`, and `Ric(T,T) ≥ −d α` on `[t₁,t₂]` with the budget conditions, then some
`b ∈ (t₁, t₂]` is conjugate to `a`. -/
theorem conjugate_of_budget (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ} (ha : a ∈ S)
    (hat₁ : a < t₁) (hsub : Icc t₁ t₂ ⊆ S) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, M.covD γ (J j) a = e j a)
    (h1 : (M.jacobiMat γ e J t₁).det ≠ 0)
    (hθ1 : theta (M.jacobiMat γ e J t₁) (M.jacobiMat' γ e J t₁) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₁ t₂)) (hα_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t))
    (hbudget : ∫ t in t₁..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁)) :
    ∃ b ∈ Ioc t₁ t₂, M.IsConjugate γ S a b := by
  by_cases hT : t₁ ≤ t₂
  swap
  · exfalso
    push Not at hT
    have : (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₁ : t₁ ∈ S := hsub ⟨le_rfl, hT⟩
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 ∧
      M.g (γ t) (deriv γ t) (M.covD γ (J j) t) = 0 := fun j t ht =>
    M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ha
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp a ha j) t ht
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ha
    (fun j => (hperp j a ha).1) (fun j => (hperp j a ha).2)
  have hW1 : wronskian (M.jacobiMat γ e J t₁) (M.jacobiMat' γ e J t₁) = 0 := by
    rw [wronskian_const hSo hSc hA hP hK ht₁ ha, M.wronskian_point_source hF ha hJa hDJa]
  obtain ⟨b, hb, hdet⟩ := M.focusing_timelike hSo hSc hF hdim hd hJ hsub
    (fun j => (hperp j t₁ ht₁).1) (fun j => (hperp j t₁ ht₁).2) h1 hW1 hθ1 hα_cont hα_nonneg
    hRic hbudget hlen
  exact ⟨b, hb, M.conjugate_of_det_zero hSo hSc hF hdim hJ ha (hsub (Ioc_subset_Icc_self hb))
    (hat₁.trans hb.1) hJa hDJa hdet⟩

end LorentzMetric

end SingularityLab.Geometry
