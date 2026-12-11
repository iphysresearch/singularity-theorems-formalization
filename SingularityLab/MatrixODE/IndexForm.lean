import SingularityLab.MatrixODE.Amplitude

/-!
# SG-02 E (matrix layer): index form, Picone identity, non-negativity

In a parallel orthonormal frame a test field is a vector function `V : ℝ → ℝ^d` (with genuine
entrywise derivative `V'`), and the index form is

  `I(V) = ∫_a^b (|V'|² − ⟨K V, V⟩) dt`.

* `picone`: on the branch `det A ≠ 0` with symmetric `B = P A⁻¹` (zero Wronskian),
  `d/dt ⟨B V, V⟩ = |V'|² − ⟨K V,V⟩ − |V' − B V|²`.
* `index_eq_picone`: `I(V) = ∫|V' − BV|² + ⟨BV,V⟩(b) − ⟨BV,V⟩(a)` if `det A ≠ 0` on `[a,b]`;
  hence `index_nonneg_regular` (endpoint values zero) — the boundary term `−⟨B(a)V(a),V(a)⟩` is the
  shape-operator term for submanifold initial data (`B(a) = S`).
* `index_nonneg_point_source`: for the point-source tensor (`A(a) = 0`, `A'(a) = I`) with
  `det A ≠ 0` on `(a,b]` (no conjugate point), `I(V) ≥ 0` for `V(a) = V(b) = 0`; the singular
  endpoint is handled by a limit (`⟨BV,V⟩(t) → 0` as `t → a⁺`).
* `det_zero_of_index_neg`: a test field with `I(V) < 0` forces `det A(t) = 0` for some
  `t ∈ (a,b]`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-- Entrywise derivative of a vector-valued function. -/
def HasVDerivAt (V : ℝ → Fin d → ℝ) (V' : Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => V s i) (V' i) t

variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}

theorem HasVDerivAt.dotProduct (hV : HasVDerivAt V V' t) (hW : HasVDerivAt W W' t) :
    HasDerivAt (fun s => V s ⬝ᵥ W s) (V' ⬝ᵥ W t + V t ⬝ᵥ W') t := by
  show HasDerivAt (fun s => ∑ i, V s i * W s i) (∑ i, V' i * W t i + ∑ i, V t i * W' i) t
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => by
    convert (hV i).fun_mul (hW i) using 1

theorem HasMDerivAt.mulVec {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {A' : Matrix (Fin d) (Fin d) ℝ}
    (hA : HasMDerivAt A A' t) (hV : HasVDerivAt V V' t) :
    HasVDerivAt (fun s => A s *ᵥ V s) (A' *ᵥ V t + A t *ᵥ V') t := fun i => by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => by
    convert (hA i j).fun_mul (hV j) using 1

theorem HasVDerivAt.sub (hV : HasVDerivAt V V' t) (hW : HasVDerivAt W W' t) :
    HasVDerivAt (fun s => V s - W s) (V' - W') t := fun i => by
  simpa using (hV i).fun_sub (hW i)

/-- Index-form integrand `|V'|² − ⟨K V, V⟩`. -/
def indexIntegrand (K : Matrix (Fin d) (Fin d) ℝ) (V V' : Fin d → ℝ) : ℝ :=
  V' ⬝ᵥ V' - (K *ᵥ V) ⬝ᵥ V

/-- Index form on `[a,b]`. -/
noncomputable def indexForm (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (V V' : ℝ → Fin d → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, indexIntegrand (K t) (V t) (V' t)

theorem symm_dot {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = B) (x y : Fin d → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (B *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, dotProduct_comm]

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

/-- **Picone identity.** -/
theorem picone {V' : ℝ → Fin d → ℝ} (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) (hV : HasVDerivAt V (V' t) t) :
    HasDerivAt (fun s => (expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ V s)
      (indexIntegrand (K t) (V t) (V' t) -
        (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)) t := by
  have h := ((riccati hA hP hdet).mulVec hV).dotProduct hV
  refine h.congr_deriv ?_
  set B := expTensor (A t) (P t)
  set x := V t
  set y := V' t
  have s1 : (B *ᵥ y) ⬝ᵥ x = (B *ᵥ x) ⬝ᵥ y := by rw [symm_dot hB, dotProduct_comm]
  have s2 : ((B * B) *ᵥ x) ⬝ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, symm_dot hB]
  have s3 : y ⬝ᵥ (B *ᵥ x) = (B *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
  simp only [indexIntegrand, Matrix.sub_mulVec, Matrix.neg_mulVec, add_dotProduct,
    sub_dotProduct, neg_dotProduct, dotProduct_sub]
  linear_combination s1 - s2 - s3

theorem HasVDerivAt.continuousAt (hV : HasVDerivAt V V' t) : ContinuousAt V t :=
  continuousAt_pi.2 fun i => (hV i).continuousAt

theorem HasMDerivAt.continuousAt' {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} (hA : HasMDerivAt A A' t) : ContinuousAt A t :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hA i j).continuousAt

theorem continuousAt_mulVec {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ContinuousAt M t)
    (hv : ContinuousAt V t) : ContinuousAt (fun s => M s *ᵥ V s) t :=
  ((continuous_fst.matrix_mulVec continuous_snd).continuousAt).comp
    (f := fun s => (M s, V s)) (hM.prodMk hv)

theorem continuousAt_dot (hv : ContinuousAt V t) (hw : ContinuousAt W t) :
    ContinuousAt (fun s => V s ⬝ᵥ W s) t :=
  ((continuous_fst.dotProduct continuous_snd).continuousAt).comp
    (f := fun s => (V s, W s)) (hv.prodMk hw)

theorem dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

/-- **Index form = Picone square + boundary terms** on `[a,b]` with `det A ≠ 0` throughout. -/
theorem index_eq_picone (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hB : ∀ t ∈ Icc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t))
    (hdet : ∀ t ∈ Icc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t) :
    indexForm K V V' a b =
      (∫ t in a..b, (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ
        (V' t - expTensor (A t) (P t) *ᵥ V t)) +
      (expTensor (A b) (P b) *ᵥ V b) ⬝ᵥ V b - (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by
  set f := fun t => indexIntegrand (K t) (V t) (V' t)
  set g := fun t => (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)
  have hBc : ∀ t ∈ Icc a b, ContinuousAt (fun s => expTensor (A s) (P s)) t := fun t ht =>
    (riccati (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht)).continuousAt'
  have hfc : ContinuousOn f (Icc a b) := fun t ht => by
    have h1 := continuousAt_dot (hV'c t ht) (hV'c t ht)
    have h2 := continuousAt_dot (continuousAt_mulVec (hKc t ht) (hV t ht).continuousAt)
      (hV t ht).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => by
    have h1 : ContinuousAt (fun s => V' s - expTensor (A s) (P s) *ᵥ V s) t :=
      (hV'c t ht).sub (continuousAt_mulVec (hBc t ht) (hV t ht).continuousAt)
    exact (continuousAt_dot h1 h1).continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hftc : ∫ t in a..b, (f t - g t) =
      (expTensor (A b) (P b) *ᵥ V b) ⬝ᵥ V b - (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t => (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t)
      (fun t ht => ?_) (hfi.sub hgi)
    rw [uIcc_of_le hab] at ht
    exact picone (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht) (hB t ht) (hV t ht)
  rw [integral_sub hfi hgi] at hftc
  simp only [indexForm]
  change ∫ t in a..b, f t = _
  linarith

/-- **Non-negativity of the index form** when an invertible Lagrangian Jacobi tensor exists on the
whole closed interval (no focal point of the initial data in `[a,b]`). -/
theorem index_nonneg_regular (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hB : ∀ t ∈ Icc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t))
    (hdet : ∀ t ∈ Icc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVa : V a = 0) (hVb : V b = 0) : 0 ≤ indexForm K V V' a b := by
  rw [index_eq_picone hab hsub hA hP hKc hB hdet hV hV'c, hVa, hVb]
  simp only [dotProduct_zero, sub_zero, add_zero]
  exact intervalIntegral.integral_nonneg hab fun t _ => dot_self_nonneg _

end Regular

/-- Continuity of the matrix inverse at an invertible matrix. -/
theorem continuousAt_matrix_inv {M₀ : Matrix (Fin d) (Fin d) ℝ} (h : M₀.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) M₀ := by
  have e : (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ h).smul
    continuous_id.matrix_adjugate.continuousAt

section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

/-- `⟨B V, V⟩ → 0` at a point source (`A(a) = 0`, `A'(a) = I`) for a test field with `V(a) = 0`. -/
theorem tendsto_q_point_source (hab : a < b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hVa : V a = 0) :
    Tendsto (fun t => (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t) (𝓝[>] a) (𝓝 0) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  -- the rescaled tensor `(t-a)⁻¹ A(t) → I` and `(t-a)⁻¹ V(t) → V'(a)`
  have hM : Tendsto (fun t => (t - a)⁻¹ • A t) (𝓝[>] a) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := (hasDerivAt_iff_tendsto_slope.1 (hA a (hsub ha) i j)).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    rw [hPa] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, hAa, div_eq_inv_mul]
  have hu : Tendsto (fun t => (t - a)⁻¹ • V t) (𝓝[>] a) (𝓝 (V' a)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := (hasDerivAt_iff_tendsto_slope.1 (hV a ha i)).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, hVa, div_eq_inv_mul]
  have hMinv : Tendsto (fun t => ((t - a)⁻¹ • A t)⁻¹) (𝓝[>] a) (𝓝 1) := by
    have := (continuousAt_matrix_inv (M₀ := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)).tendsto.comp hM
    rw [inv_one] at this
    exact this
  have hPc : Tendsto P (𝓝[>] a) (𝓝 (P a)) :=
    ((hP a (hsub ha)).continuousAt').tendsto.mono_left nhdsWithin_le_nhds
  have hVc : Tendsto V (𝓝[>] a) (𝓝 0) := by
    rw [← hVa]; exact (hV a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun t => ((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t)) (𝓝[>] a)
      (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hMinv.prodMk_nhds hu)
  have hBV : Tendsto (fun t => P t *ᵥ (((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t))) (𝓝[>] a)
      (𝓝 (P a *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a))) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hPc.prodMk_nhds hw)
  have hq : Tendsto (fun t => (P t *ᵥ (((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t))) ⬝ᵥ V t)
      (𝓝[>] a) (𝓝 ((P a *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a)) ⬝ᵥ 0)) :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hBV.prodMk_nhds hVc)
  rw [dotProduct_zero] at hq
  refine hq.congr' ?_
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
  filter_upwards [hev] with t ht
  have hta : t - a ≠ 0 := sub_ne_zero.2 (ne_of_gt ht.1)
  have hdt : (A t).det ≠ 0 := hdet t ⟨ht.1, ht.2.le⟩
  let _ : Invertible (t - a)⁻¹ := invertibleOfNonzero (inv_ne_zero hta)
  have hvec : ((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t) = (A t)⁻¹ *ᵥ V t := by
    rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.2 hdt), invOf_eq_inv, inv_inv, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hta, one_smul]
  rw [hvec, expTensor, ← Matrix.mulVec_mulVec]

/-- **Non-negativity of the index form without conjugate points** (point source at `a`):
if the point-source Jacobi tensor (`A(a) = 0`, `A'(a) = I`, zero Wronskian) is invertible on
`(a,b]`, then `I(V) ≥ 0` for every test field with `V(a) = V(b) = 0`. -/
theorem index_nonneg_point_source (hSo : IsOpen S) (hSc : IsPreconnected S) (hab : a ≤ b)
    (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVa : V a = 0) (hVb : V b = 0) : 0 ≤ indexForm K V V' a b := by
  rcases eq_or_lt_of_le hab with h | hlt
  · simp [indexForm, h]
  have ha : a ∈ S := hsub ⟨le_rfl, hab⟩
  have hWa : wronskian (A a) (P a) = 0 := by simp [wronskian, hAa]
  have hB : ∀ t ∈ Ioc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) := fun t ht =>
    B_symm (by rw [wronskian_const hSo hSc hA hP hK (hsub (Ioc_subset_Icc_self ht)) ha, hWa])
      (hdet t ht)
  set f := fun t => indexIntegrand (K t) (V t) (V' t)
  have hfc : ContinuousOn f (Icc a b) := fun t ht => by
    have h1 := continuousAt_dot (hV'c t ht) (hV'c t ht)
    have h2 := continuousAt_dot (continuousAt_mulVec (hKc t ht) (hV t ht).continuousAt)
      (hV t ht).continuousAt
    exact (h1.sub h2).continuousWithinAt
  -- lower bound by `φ(t) = ∫_a^t f − ⟨BV,V⟩(t)` for `t ∈ (a,b]`
  have hbound : ∀ t ∈ Ioc a b, (∫ s in a..t, f s) -
      (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t ≤ indexForm K V V' a b := by
    intro t ht
    have hsub' : Icc t b ⊆ S := (Icc_subset_Icc ht.1.le le_rfl).trans hsub
    have hsubI : Icc t b ⊆ Ioc a b := fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
    have hpic := index_eq_picone ht.2 hsub' hA hP
      (fun s hs => hKc s ⟨ht.1.le.trans hs.1, hs.2⟩) (fun s hs => hB s (hsubI hs))
      (fun s hs => hdet s (hsubI hs)) (fun s hs => hV s ⟨ht.1.le.trans hs.1, hs.2⟩)
      (fun s hs => hV'c s ⟨ht.1.le.trans hs.1, hs.2⟩)
    rw [hVb, dotProduct_zero] at hpic
    have hsplit : indexForm K V V' a b = (∫ s in a..t, f s) + indexForm K V V' t b :=
      (integral_add_adjacent_intervals
        ((hfc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1.le)
        ((hfc.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2)).symm
    have hpos : 0 ≤ ∫ s in t..b, (V' s - expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ
        (V' s - expTensor (A s) (P s) *ᵥ V s) :=
      intervalIntegral.integral_nonneg ht.2 fun s _ => dot_self_nonneg _
    linarith
  -- `φ(t) → 0` as `t → a⁺`
  have hF : Tendsto (fun t => ∫ s in a..t, f s) (𝓝[>] a) (𝓝 0) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := f) (by rw [uIcc_of_le hab]; exact hfc.integrableOn_Icc)
    rw [uIcc_of_le hab] at hcont
    have h := (hcont a ⟨le_rfl, hab⟩).tendsto
    rw [intervalIntegral.integral_same] at h
    refine h.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hlt]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hq := tendsto_q_point_source hlt hsub hA hP hAa hPa hdet hV hVa
  have hφ := hF.sub hq
  rw [sub_zero] at hφ
  refine le_of_tendsto hφ ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
  exact hbound t ⟨ht.1, ht.2.le⟩

/-- **Strictly negative index ⇒ degeneration**: if some test field with `V(a) = V(b) = 0` has
`I(V) < 0`, the point-source Jacobi tensor degenerates at some `t ∈ (a,b]`. -/
theorem det_zero_of_index_neg (hSo : IsOpen S) (hSc : IsPreconnected S) (hab : a ≤ b)
    (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hAa : A a = 0) (hPa : P a = 1)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t)
    (hVa : V a = 0) (hVb : V b = 0) (hneg : indexForm K V V' a b < 0) :
    ∃ t ∈ Ioc a b, (A t).det = 0 := by
  by_contra h
  push Not at h
  exact absurd (index_nonneg_point_source hSo hSc hab hsub hA hP hK hKc hAa hPa h hV hV'c hVa hVb)
    (not_le.2 hneg)

end PointSource

end SingularityLab.MatrixODE
