import SingularityLab.Geometry.Conjugate

/-!
# SG-02 D3: point-conjugate points along null geodesics

Along a null geodesic the screen Jacobi matrix only sees `J mod k`.  If the point-source screen
tensor (`J_j(a) = 0`, `D_t J_j(a) = e_j(a)`) degenerates at `b ≠ a`, a combination
`Σ c_j J_j(b) = α k(b)` lies in `span k`; subtracting the **tangential Jacobi field**
`(α/(b−a)) (t − a) k` (`isJacobiField_tangent`) yields a nontrivial Jacobi field vanishing at `a`
and `b` — a genuine point-conjugate point, not a degenerate `J = f k` (whose initial derivative is
tangent; here `D_t J(a)` has nonzero screen components `c ≠ 0`).

`conjugate_of_budget_null`: the budget theorem, renormalised at a non-degenerate time `t₁ > a`,
gives a point conjugate to `a` along the null geodesic.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

/-- `(t − a) γ'(t)` is a Jacobi field along a geodesic. -/
theorem isJacobiField_tangent {γ : ℝ → E} {S : Set ℝ} (hSo : IsOpen S)
    (hgeo : ∀ t ∈ S, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t) (a : ℝ) :
    M.IsJacobiField γ (fun t => (t - a) • deriv γ t) S := by
  have hd : ∀ t ∈ S, HasDerivAt (fun t => (t - a) • deriv γ t)
      (deriv γ t + (t - a) • -M.Γ (γ t) (deriv γ t) (deriv γ t)) t := fun t ht => by
    have h := ((hasDerivAt_id t).sub_const a).fun_smul (hgeo t ht)
    simpa [add_comm] using h
  have hcov : ∀ t ∈ S, M.covD γ (fun t => (t - a) • deriv γ t) t = deriv γ t := fun t ht => by
    simp only [covD, (hd t ht).deriv, map_smul, smul_neg]
    abel
  have hev : ∀ t ∈ S, M.covD γ (fun t => (t - a) • deriv γ t) =ᶠ[𝓝 t] deriv γ := fun t ht =>
    Filter.mem_of_superset (hSo.mem_nhds ht) hcov
  intro t ht
  refine ⟨(hd t ht).differentiableAt, ((hgeo t ht).congr_of_eventuallyEq (hev t ht)).differentiableAt,
    ?_⟩
  have h1 : M.covD γ (M.covD γ fun t => (t - a) • deriv γ t) t = 0 := by
    have e1 : M.covD γ (M.covD γ fun t => (t - a) • deriv γ t) t =
        deriv (M.covD γ fun t => (t - a) • deriv γ t) t +
          M.Γ (γ t) (deriv γ t) (M.covD γ (fun t => (t - a) • deriv γ t) t) := rfl
    rw [e1, (hev t ht).deriv_eq, (hgeo t ht).deriv, hcov t ht, neg_add_cancel]
  rw [h1, zero_add]
  have hs := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_smul (t - a) (deriv γ t)
  simp only [riemOp_apply] at hs
  rw [hs, M.riem_self, smul_zero]

/-- Sum of two Jacobi fields. -/
theorem IsJacobiField.add' {γ J₁ J₂ : ℝ → E} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : M.IsJacobiField γ J₁ S) (h₂ : M.IsJacobiField γ J₂ S) (c₁ c₂ : ℝ) :
    M.IsJacobiField γ (fun t => c₁ • J₁ t + c₂ • J₂ t) S := by
  have h := IsJacobiField.sum M hS (Finset.univ : Finset (Fin 2)) ![c₁, c₂] (J := ![J₁, J₂])
    (fun j _ => by fin_cases j <;> simpa)
  simpa [Fin.sum_univ_two] using h

variable {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

/-- **Degenerate null point-source screen tensor ⇒ conjugate point** (`b ≠ a`). -/
theorem conjugate_of_det_zero_null (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, M.covD γ (J j) a = e j a)
    (hdet : (M.jacobiMat γ e J b).det = 0) : M.IsConjugate γ S a b := by
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 := fun j t ht =>
    (M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ha
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp_k a ha j) t ht).1
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set v := ∑ j, c j • J j b with hvdef
  have hv : M.g (γ b) (deriv γ b) v = 0 := by simp [hvdef, map_sum, map_smul, hperp _ b hb]
  have hcomp : ∀ i, M.g (γ b) (e i b) v = 0 := by
    intro i
    have := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply] at this
    simp only [hvdef, map_sum, map_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨α, hvα⟩ : ∃ α : ℝ, v = α • deriv γ b := by
    have hexp := M.null_expand (hF.mem_U b hb) (hF.null b hb) (hF.null_l b hb) (hF.cross b hb)
      (hF.perp_k b hb) (hF.perp_l b hb) (hF.orthonormal b hb) hdim hv
    refine ⟨-M.g (γ b) (l b) v, ?_⟩
    calc v = -M.g (γ b) (l b) v • deriv γ b + ∑ i, M.g (γ b) (e i b) v • e i b := hexp
      _ = -M.g (γ b) (l b) v • deriv γ b := by simp [hcomp]
  have hba : b - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hab)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = α / (b - a) := ⟨_, rfl⟩
  have hJsum := IsJacobiField.sum M hSo Finset.univ c fun j _ => hJ j
  have htan := M.isJacobiField_tangent hSo hF.geodesic a
  refine ⟨hF.isGeodesic M hSo hSc ⟨a, ha⟩, ha, hb, hab,
    fun t => (1 : ℝ) • (∑ j, c j • J j t) + (-β) • ((t - a) • deriv γ t),
    IsJacobiField.add' M hSo hJsum htan 1 (-β), by simp [hJa], ?_, ?_⟩
  · -- the initial covariant derivative has screen components `c ≠ 0`
    have hJd : ∀ j, DifferentiableAt ℝ (J j) a := fun j => (hJ j a ha).1
    have hcovsum := M.covD_sum (γ := γ) Finset.univ c J fun j _ => hJd j
    have hcovtan : M.covD γ (fun t => (t - a) • deriv γ t) a = deriv γ a := by
      have h : HasDerivAt (fun t => (t - a) • deriv γ t)
          (deriv γ a + (a - a) • -M.Γ (γ a) (deriv γ a) (deriv γ a)) a := by
        have h0 := ((hasDerivAt_id a).sub_const a).fun_smul (hF.geodesic a ha)
        simpa [add_comm] using h0
      simp only [covD]
      rw [h.deriv]
      simp
    have hcovJ : M.covD γ (fun t => (1 : ℝ) • (∑ j, c j • J j t) + (-β) • ((t - a) • deriv γ t)) a
        = (∑ j, c j • e j a) + (-β) • deriv γ a := by
      have hd1 : DifferentiableAt ℝ (fun t => ∑ j, c j • J j t) a :=
        (HasDerivAt.fun_sum fun j _ => (hJd j).hasDerivAt.const_smul (c j)).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun t => (t - a) • deriv γ t) a :=
        (((hasDerivAt_id a).sub_const a).fun_smul (hF.geodesic a ha)).differentiableAt
      have hlin := M.covD_sum (γ := γ) (Finset.univ : Finset (Fin 2)) ![1, -β]
        ![fun t => ∑ j, c j • J j t, fun t => (t - a) • deriv γ t]
        (fun j _ => by fin_cases j <;> simpa)
      simp only [Fin.sum_univ_two] at hlin
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
      rw [hlin, hcovsum, hcovtan]
      simp [hDJa]
    rw [hcovJ]
    intro h0
    apply hc
    ext i
    have := congrArg (M.g (γ a) (e i a)) h0
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, hF.orthonormal a ha, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [M.symm (hF.mem_U a ha) (e i a), hF.perp_k a ha i, mul_zero, add_zero] at this
    exact this
  · show (1 : ℝ) • v + (-β) • ((b - a) • deriv γ b) = 0
    rw [hvα, one_smul, smul_smul]
    have : -β * (b - a) = -α := by rw [hβ]; field_simp
    rw [this, neg_smul, add_neg_cancel]

/-- **Budget focusing along a null geodesic from a point source**, renormalised at `t₁`. -/
theorem conjugate_of_budget_null (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ} (ha : a ∈ S)
    (hat₁ : a < t₁) (hsub : Icc t₁ t₂ ⊆ S) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, M.covD γ (J j) a = e j a) (h1 : (M.jacobiMat γ e J t₁).det ≠ 0)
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
      (by simp [hJa]) (by rw [hDJa]; exact hF.perp_k a ha j) t ht
  obtain ⟨hA, hP, hK⟩ := M.null_matrix_data hSo hSc hF hdim hJ ha
    (fun j => (hperp j a ha).1) (fun j => (hperp j a ha).2)
  have hWa : wronskian (M.jacobiMat γ e J a) (M.jacobiMat' γ e J a) = 0 := by
    have h0 : M.jacobiMat γ e J a = 0 := by ext i j; simp [jacobiMat, hJa]
    simp [wronskian, h0]
  have hW1 : wronskian (M.jacobiMat γ e J t₁) (M.jacobiMat' γ e J t₁) = 0 := by
    rw [wronskian_const hSo hSc hA hP hK ht₁ ha, hWa]
  obtain ⟨b, hb, hdet⟩ := M.focusing_null hSo hSc hF hdim hd hJ hsub
    (fun j => (hperp j t₁ ht₁).1) (fun j => (hperp j t₁ ht₁).2) h1 hW1 hθ1 hα_cont hα_nonneg
    hRic hbudget hlen
  exact ⟨b, hb, M.conjugate_of_det_zero_null hSo hSc hF hdim hJ ha
    (hsub (Ioc_subset_Icc_self hb)) (hat₁.trans hb.1) hJa hDJa hdet⟩

end LorentzMetric

end SingularityLab.Geometry
