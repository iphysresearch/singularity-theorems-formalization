import SingularityLab.Geometry.SG31Conj
import SingularityLab.Geometry.SG31Generic
import SingularityLab.Geometry.C2AlongMain
import SingularityLab.MatrixODE.Amplitude

/-!
# SG-31 §4: initial-contraction (budget) focusing and focal points of surface data

Point-source Jacobi data `A(a) = 0`, `A'(a) = 1` and hypersurface/surface data `A(t₀) = 1`,
`P(t₀) = B₀` (symmetric, `tr B₀ = −dκ`, the trace convention of trapped-surface expansion) along a
complete actual geodesic.  The frozen matrix-ODE theorem `MatrixODE.matrix_budget_focusing`
(non-degenerate at `t₁` with `θ(t₁) = −dκ` and `tr K ≥ −dα` on `[t₁,t₂]`) is fed with the actual
`A' = P`, `P' = −KA` equations of `C2AlongMain`, `tr K = ricA` (`tidalA_trace_*`), and the zero
Wronskian of point-source data (`wronskian_zero`) and of `A(t₀) = 1`, `B₀ᵀ = B₀`
(`wronskian_zero_surface`).  Closes `BudgetFocusingTimelike`, `BudgetFocusingNull`,
`SurfaceDataFocalNull`, `SurfaceDataFocalTimelike`.  The embedded surface and the identification of
`B₀` with a second fundamental form are not constructed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- The tidal trace is continuous on a closed segment inside the parameter set. -/
theorem continuousOn_tidalA_diag {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hsub : Icc a b ⊆ I) : ContinuousOn (fun t => (S.tidalA γ e t).trace) (Icc a b) := by
  have he' : ∀ i, ∀ t ∈ I, AlongDiffAt γ (e i) t := fun i t ht => (he i t ht).1
  have htr : (fun t => (S.tidalA γ e t).trace) = fun t => ∑ i, S.tidalA γ e t i i := by
    funext t
    simp only [Matrix.trace, Matrix.diag]
  rw [htr]
  exact continuousOn_finsetSum _ fun i _ => (S.continuousOn_tidalA hγ he' i i).mono hsub

/-- The orthogonality data of the point-source Jacobi columns (initial values at `a`). -/
theorem pointSource_perp {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ} {a : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (ha : a ∈ I)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hperp : ∀ i, S.gA γ (vel γ) (e i) a = 0) :
    ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0 := by
  intro j t ht
  refine IsJacobiAlong.perp S hγ (hJ j) ha (by simp [gA, hJa]) ?_ ht
  rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
  exact hperp j

/-- Point-source matrices at `a`: `A(a) = 0`, `A'(a) = 1`. -/
theorem pointSource_mats {γ : ℝ → X} {e J : Fin d → ℝ → E} {a : ℝ}
    (hOrth : ∀ i j, S.gA γ (e i) (e j) a = if i = j then 1 else 0)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a) :
    S.jacobiMatA γ e J a = 0 ∧ S.jacobiMatA' γ e J a = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [jacobiMatA, gA, hJa, map_zero, Matrix.zero_apply]
  · ext i j
    simp only [jacobiMatA', gA, hDJa j]
    exact hOrth i j

/-- **Budget focusing, timelike branch.** -/
theorem budgetFocusingTimelike_of_along {γ : ℝ → X} {I : Set ℝ} {e J : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ} (ha : a ∈ I) (hat₁ : a < t₁)
    (hsub : Icc t₁ t₂ ⊆ I) (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hθ₁ : theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₁ t₂)) (hα_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t)
    (hbudget : ∫ t in t₁..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁)) :
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b := by
  have hγ := hF.geod
  have hp := pointSource_perp S hγ hJ ha hJa hDJa (hF.perp a ha)
  have ht₂le : t₁ ≤ t₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < κ - ∫ t in t₁..t₂, α t := by linarith
    nlinarith
  have ht₁I : t₁ ∈ I := hsub ⟨le_rfl, ht₂le⟩
  have hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
    fun t ht => S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t :=
    fun t ht => S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ (fun j t ht => (hp j t ht).1) ht
  obtain ⟨hA0, hP0⟩ := pointSource_mats S (hF.orthonormal a ha) hJa hDJa
  have hW0 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 :=
    S.wronskian_zero hγ ha hA hP hA0 hP0 ht₁I
  obtain ⟨b, hb, hdet⟩ := matrix_budget_focusing (S := I) (t₀ := t₁) (t₁ := t₂)
    hγ.1 hγ.2.1 hd hsub hA hP (fun t _ => S.tidalA_symm γ e t)
    (S.continuousOn_tidalA_diag hγ hF.parallel hsub) h1 hW0 hθ₁ hα_cont hα_nonneg
    (fun t ht => by rw [S.tidalA_trace_timelike hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen
  exact ⟨b, hb, S.conjugate_of_det_zero_along hF hdim hJ ha (hsub ⟨hb.1.le, hb.2⟩)
    (lt_of_lt_of_le hat₁ hb.1.le) hJa hDJa hdet⟩

/-- **Budget focusing, null branch** (with a screen-nontrivial conjugate field). -/
theorem budgetFocusingNull_of_along {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e J : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ} (ha : a ∈ I) (hat₁ : a < t₁)
    (hsub : Icc t₁ t₂ ⊆ I) (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hθ₁ : theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₁ t₂)) (hα_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t)
    (hbudget : ∫ t in t₁..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁)) :
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b ∧
      ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧
        ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a := by
  have hγ := hF.geod
  have hp := pointSource_perp S hγ hJ ha hJa hDJa (hF.perp_k a ha)
  have ht₂le : t₁ ≤ t₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < κ - ∫ t in t₁..t₂, α t := by linarith
    nlinarith
  have ht₁I : t₁ ∈ I := hsub ⟨le_rfl, ht₂le⟩
  have hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
    fun t ht => S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t :=
    fun t ht => S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht
  obtain ⟨hA0, hP0⟩ := pointSource_mats S (hF.orthonormal a ha) hJa hDJa
  have hW0 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 :=
    S.wronskian_zero hγ ha hA hP hA0 hP0 ht₁I
  obtain ⟨b, hb, hdet⟩ := matrix_budget_focusing (S := I) (t₀ := t₁) (t₁ := t₂)
    hγ.1 hγ.2.1 hd hsub hA hP (fun t _ => S.tidalA_symm γ e t)
    (S.continuousOn_tidalA_diag hγ hF.parallel hsub) h1 hW0 hθ₁ hα_cont hα_nonneg
    (fun t ht => by rw [S.tidalA_trace_null hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen
  obtain ⟨J', hJ', hJ'a, hJ'b, -, -, htan⟩ := S.conjugate_of_det_zero_null_along hF hdim hJ ha
    (hsub ⟨hb.1.le, hb.2⟩) (lt_of_lt_of_le hat₁ hb.1.le) hJa hDJa hdet
  exact ⟨b, hb, ⟨hγ, ha, hsub ⟨hb.1.le, hb.2⟩, lt_of_lt_of_le hat₁ hb.1.le, J', hJ', hJ'a,
    fun h0 => htan 0 (by rw [h0, zero_smul]), hJ'b⟩, J', hJ', hJ'a, hJ'b, htan⟩

/-- `BudgetFocusingTimelike`. -/
theorem budgetFocusingTimelike : BudgetFocusingTimelike S := by
  intro d hdim hd γ I e J a t₁ t₂ κ α hF hJ ha hat₁ hsub hJa hDJa h1 hθ₁ hα_cont hα_nn hRic hb hl
  exact S.budgetFocusingTimelike_of_along hF hdim hd hJ ha hat₁ hsub hJa hDJa h1 hθ₁ hα_cont hα_nn
    hRic hb hl

/-- `BudgetFocusingNull`. -/
theorem budgetFocusingNull : BudgetFocusingNull S := by
  intro d hdim hd γ I l e J a t₁ t₂ κ α hF hJ ha hat₁ hsub hJa hDJa h1 hθ₁ hα_cont hα_nn hRic hb hl
  exact S.budgetFocusingNull_of_along hF hdim hd hJ ha hat₁ hsub hJa hDJa h1 hθ₁ hα_cont hα_nn
    hRic hb hl

/-! ### Focal points of surface data `A(t₀) = 1`, `P(t₀) = B₀` -/

/-- The screen components of a kernel combination of Jacobi columns with `A(t) · c = 0` vanish. -/
theorem screen_components_zero {γ : ℝ → X} {e J : Fin d → ℝ → E} {c : Fin d → ℝ} {t : ℝ}
    (hAc : ∀ i, ∑ j, c j * S.jacobiMatA γ e J t i j = 0) (i : Fin d) :
    S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t = 0 := by
  simpa only [jacobiMatA, gA, map_sum, map_smul, smul_eq_mul] using hAc i

/-- `A(t₀) = 1`, `P(t₀) = B₀` with `B₀ᵀ = B₀` has zero Wronskian at every parameter. -/
theorem wronskian_zero_surface {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ} {t₀ : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀ : t₀ ∈ I)
    (hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t)
    (hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)
    (hA0 : S.jacobiMatA γ e J t₀ = 1) {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀ᵀ = B₀)
    (hP0 : S.jacobiMatA' γ e J t₀ = B₀) {t : ℝ} (ht : t ∈ I) :
    wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
  rw [wronskian_const hγ.1 hγ.2.1 hA hP (fun s _ => S.tidalA_symm γ e s) ht ht₀, hA0, hP0,
    wronskian, Matrix.transpose_one, Matrix.one_mul, hB₀, Matrix.mul_one, sub_self]

/-- **Surface-type null focal point** from the budget. -/
theorem surfaceDataFocalNull_of_along {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀ᵀ = B₀) {t₀ t₂ κ : ℝ} {α : ℝ → ℝ}
    (ht₀ : t₀ ∈ I) (hsub : Icc t₀ t₂ ⊆ I) (hθ₀ : B₀.trace = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₀ t₂)) (hα_nonneg : ∀ t ∈ Icc t₀ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t)
    (hbudget : ∫ t in t₀..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀)) :
    ∃ t₁ ∈ Ioc t₀ t₂, IsNullFocalForData S γ I e B₀ t₀ t₁ := by
  have hγ := hF.geod
  obtain ⟨J, hJ, hp, hJ0, hP0v, hA0, hP0'⟩ :=
    S.matrixInit hγ ht₀ (hF.perp_k t₀ ht₀) (hF.orthonormal t₀ ht₀) 1 B₀
  have hJ0' : ∀ j, J j t₀ = e j t₀ := fun j => by
    rw [hJ0]
    simp [Matrix.one_apply]
  have hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht
  have hdet : (S.jacobiMatA γ e J t₀).det ≠ 0 := by rw [hA0, Matrix.det_one]; exact one_ne_zero
  have ht₂le : t₀ ≤ t₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < κ - ∫ t in t₀..t₂, α t := by linarith
    nlinarith
  have hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 :=
    wronskian_zero_surface S hγ ht₀ hA hP hA0 hB₀ hP0' ht₀
  have hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(d * κ) := by
    have hinv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
    rw [hA0, hP0']
    simp only [theta, expTensor, hinv, Matrix.mul_one]
    exact hθ₀
  obtain ⟨t₁, ht₁, hz⟩ := matrix_budget_focusing (S := I) (t₀ := t₀) (t₁ := t₂)
    hγ.1 hγ.2.1 hd hsub hA hP (fun t _ => S.tidalA_symm γ e t)
    (S.continuousOn_tidalA_diag hγ hF.parallel hsub) hdet hW hθ hα_cont hα_nonneg
    (fun t ht => by rw [S.tidalA_trace_null hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  have hJt₀ : (∑ j, c j • J j t₀) = ∑ j, c j • e j t₀ := by simp only [hJ0']
  have hcov : S.covDA γ (fun τ => ∑ j, c j • J j τ) t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ := by
    rw [hDs t₀ ht₀]
    simp only [hP0v, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
    exact congrArg (· • e i t₀) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h1 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0 := fun j => (hp j t₀ ht₀).1
  have h2 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0 := fun j => (hp j t₀ ht₀).2
  have hp0 : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) t₀ = 0 := by
    simp only [gA] at h1 ⊢
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h1 j, smul_zero]
  have hp1 : S.gA γ (vel γ) (S.covDA γ (fun τ => ∑ j, c j • J j τ)) t₀ = 0 := by
    simp only [gA] at h2 ⊢
    rw [hDs t₀ ht₀, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h2 j, smul_zero]
  have ht₁I : t₁ ∈ I := hsub ⟨ht₁.1.le, ht₁.2⟩
  have hperp := (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht₁I).1
  have hscr : ∀ i, S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t₁ = 0 := fun i =>
    screen_components_zero S (fun i => by
      have := congrFun hAc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _) i
  have hon := hF.orthonormal t₁ ht₁I
  have hnull := hF.null t₁ ht₁I
  have hll := hF.null_l t₁ ht₁I
  have hkl := hF.cross t₁ ht₁I
  have hke := hF.perp_k t₁ ht₁I
  have hle := hF.perp_l t₁ ht₁I
  simp only [gA] at hperp hon hnull hll hkl hke hle hscr
  refine ⟨t₁, ht₁, ht₀, ht₁I, ht₁.1, c, fun τ => ∑ j, c j • J j τ, hc, hJs, hJt₀, hcov, ?_,
    -(((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (l t₁) (∑ j, c j • J j t₁)), ?_⟩
  · intro t ht
    exact (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht).1
  · have hsum0 : ∀ i, ((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (e i t₁)
        (∑ j, c j • J j t₁) = 0 := fun i => by simpa [gA] using hscr i
    set β := -(((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (l t₁) (∑ j, c j • J j t₁)) with hβ
    change (∑ j, c j • J j t₁) = β • vel γ t₁
    rw [FormAlg.null_expand (v := ∑ j, c j • J j t₁)
      ((S.met (γ t₁)).isSymmForm_g (S.met_mem_U (γ t₁))) hnull hll hkl
      hke hle hon hdim (by simpa using hperp)]
    simp only [hsum0, zero_smul, Finset.sum_const_zero, add_zero, hβ]

/-- **Surface-type timelike focal point** from the budget. -/
theorem surfaceDataFocalTimelike_of_along {γ : ℝ → X} {I : Set ℝ} {e : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀ᵀ = B₀) {t₀ t₂ κ : ℝ} {α : ℝ → ℝ}
    (ht₀ : t₀ ∈ I) (hsub : Icc t₀ t₂ ⊆ I) (hθ₀ : B₀.trace = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₀ t₂)) (hα_nonneg : ∀ t ∈ Icc t₀ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t)
    (hbudget : ∫ t in t₀..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀)) :
    ∃ t₁ ∈ Ioc t₀ t₂, IsTLFocalForData S γ I e B₀ t₀ t₁ := by
  have hγ := hF.geod
  obtain ⟨J, hJ, hp, hJ0, hP0v, hA0, hP0'⟩ :=
    S.matrixInit hγ ht₀ (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀) 1 B₀
  have hJ0' : ∀ j, J j t₀ = e j t₀ := fun j => by
    rw [hJ0]
    simp [Matrix.one_apply]
  have hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ (fun j t ht => (hp j t ht).1) ht
  have hdet : (S.jacobiMatA γ e J t₀).det ≠ 0 := by rw [hA0, Matrix.det_one]; exact one_ne_zero
  have ht₂le : t₀ ≤ t₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < κ - ∫ t in t₀..t₂, α t := by linarith
    nlinarith
  have hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 :=
    wronskian_zero_surface S hγ ht₀ hA hP hA0 hB₀ hP0' ht₀
  have hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(d * κ) := by
    have hinv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
    rw [hA0, hP0']
    simp only [theta, expTensor, hinv, Matrix.mul_one]
    exact hθ₀
  obtain ⟨t₁, ht₁, hz⟩ := matrix_budget_focusing (S := I) (t₀ := t₀) (t₁ := t₂)
    hγ.1 hγ.2.1 hd hsub hA hP (fun t _ => S.tidalA_symm γ e t)
    (S.continuousOn_tidalA_diag hγ hF.parallel hsub) hdet hW hθ hα_cont hα_nonneg
    (fun t ht => by rw [S.tidalA_trace_timelike hF hdim (hsub ht)]; exact hRic t ht) hbudget
    hlen
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  have hJt₀ : (∑ j, c j • J j t₀) = ∑ j, c j • e j t₀ := by simp only [hJ0']
  have hcov : S.covDA γ (fun τ => ∑ j, c j • J j τ) t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ := by
    rw [hDs t₀ ht₀]
    simp only [hP0v, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
    exact congrArg (· • e i t₀) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h1 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0 := fun j => (hp j t₀ ht₀).1
  have h2 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0 := fun j => (hp j t₀ ht₀).2
  have hp0 : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) t₀ = 0 := by
    simp only [gA] at h1 ⊢
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h1 j, smul_zero]
  have hp1 : S.gA γ (vel γ) (S.covDA γ (fun τ => ∑ j, c j • J j τ)) t₀ = 0 := by
    simp only [gA] at h2 ⊢
    rw [hDs t₀ ht₀, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h2 j, smul_zero]
  have ht₁I : t₁ ∈ I := hsub ⟨ht₁.1.le, ht₁.2⟩
  have hperp := (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht₁I).1
  have hscr : ∀ i, S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t₁ = 0 := fun i =>
    screen_components_zero S (fun i => by
      have := congrFun hAc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _) i
  have hsum0 : ∀ i, ((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (e i t₁)
      (∑ j, c j • J j t₁) = 0 := fun i => by simpa [gA] using hscr i
  have hz' : (∑ j, c j • J j t₁) = 0 := by
    rw [FormAlg.timelike_expand (v := ∑ j, c j • J j t₁)
      ((S.met (γ t₁)).isSymmForm_g (S.met_mem_U (γ t₁)))
      (hF.unit t₁ ht₁I) (hF.perp t₁ ht₁I) (hF.orthonormal t₁ ht₁I) hdim
      (by simpa [gA] using hperp)]
    simp only [hsum0, zero_smul, Finset.sum_const_zero]
  refine ⟨t₁, ht₁, ht₀, ht₁I, ht₁.1, c, fun τ => ∑ j, c j • J j τ, hc, hJs, hJt₀, hcov, ?_,
    hz'⟩
  · intro t ht
    exact (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht).1

/-- `SurfaceDataFocalNull`. -/
theorem surfaceDataFocalNull : SurfaceDataFocalNull S := by
  intro d hdim hd γ I l e B₀ t₀ t₂ κ α hF ht₀ hsub hB₀ hθ₀ hα_cont hα_nn hRic hbudget hlen
  exact S.surfaceDataFocalNull_of_along hF hdim hd hB₀ ht₀ hsub hθ₀ hα_cont hα_nn hRic hbudget
    hlen

/-- `SurfaceDataFocalTimelike`. -/
theorem surfaceDataFocalTimelike : SurfaceDataFocalTimelike S := by
  intro d hdim hd γ I e B₀ t₀ t₂ κ α hF ht₀ hsub hB₀ hθ₀ hα_cont hα_nn hRic hbudget hlen
  exact S.surfaceDataFocalTimelike_of_along hF hdim hd hB₀ ht₀ hsub hθ₀ hα_cont hα_nn hRic
    hbudget hlen

end LorentzSpacetimeC2

end SingularityLab.Geometry
