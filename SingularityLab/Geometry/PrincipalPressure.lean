import SingularityLab.Geometry.EnergyConditions

/-!
# SG-15 C: type-I metric trace, frame readings and the pointwise principal-pressure criteria

**Algebra on an arbitrary finite-dimensional `E`** (`TypeI` namespace).  For a type-I frame
`IsFrame G B b ρ p` of a symmetric `B` against a symmetric invertible `G`:
* `IsFrame.formTrace_eq`: the actual metric trace `tr (G⁻¹ ∘ B)` (`LinearMap.trace`, computed in
  the basis `b`: `G⁻¹(B bₐ) = cₐ bₐ` with `c = (−ρ, p₁, p₂, p₃)`) equals `−ρ + Σ pᵢ`.  This is not
  the Euclidean diagonal sum `ρ + Σ pᵢ`.
* `decomp`: every vector is `frameVec b α β = α b₀ + Σ βᵢ bᵢ` (`α, β` its `b`-coordinates).
* `IsFrame.metric_quad`, `stress_quad`, `sec_quad`, `ricci_quad`: `G(v,v) = −α² + Σβᵢ²`,
  `B(v,v) = ρα² + Σ pᵢβᵢ²`, `B(v,v) − (tr B/2) G(v,v) = (ρ+Σp)/2·(α²−Σβ²) + Σ(ρ+pᵢ)βᵢ²`, and for
  any `Q` given by the trace-reversed Einstein form
  `Q(v) = κ (B(v,v) − (tr B/2) G(v,v)) + Λ G(v,v)`:
  `Q(v) = D (α² − Σβᵢ²) + Σ κ(ρ+pᵢ) βᵢ²`, `D = κ/2 (ρ+Σp) − Λ`.
* Witnesses (actual vectors, `G` Lorentzian, `τ` timelike with `G(τ,b₀) < 0`): `null_witness`
  (`b₀ + bᵢ` is non-zero, null and in the cone of `τ`, by `cone_same`), `boost_witness`
  (`l b₀ + bᵢ`, `l > 1`, is timelike, `G = 1 − l²`, in the cone of `τ`).
* **Pointwise necessary and sufficient criteria**, every causal direction (not only `b₀`):
  `nullPos_stress_iff` (matter NEC ↔ `∀ i, ρ + pᵢ ≥ 0`), `timelikePos_sec_iff` (matter SEC ↔
  `ρ + Σp ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`; the sign of `ρ + pᵢ` is obtained from **timelike** vectors only,
  by a real boost `l b₀ + bᵢ` with `l² − 1` small), `causalPos_ricci_iff` (`κ > 0`: causal
  `Q ≥ 0` ↔ `D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`), `nullPos_ricci_iff` (`κ > 0`, any `Λ`: null `Q ≥ 0` ↔
  `∀ i, ρ + pᵢ ≥ 0`).

**On an arbitrary space-time** (`LorentzSpacetime` namespace): the same at an arbitrary chart point
for a `TypeIFrame` of the independent `T` (`TypeIFrame.traceT_eq`: the actual `traceT`;
`metric_quad`, `stress_quad`; `ricci_quad` from the full Einstein equation at that chart point by
the old trace reversal `ricci_eq_traceReversed`), and at a point `x` (preferred chart):
`matterNECAt_iff_typeI`, `matterSECAt_iff_typeI`, `ricciConvergenceAt_iff_typeI`,
`nullRicciConvergenceAt_iff_typeI`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap

namespace TypeI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ}

/-! ### Frame vectors -/

/-- **Every vector is a frame vector** with its `b`-coordinates. -/
theorem decomp (b : Module.Basis (Fin 4) ℝ E) (v : E) :
    v = frameVec b (b.repr v 0) (fun i => b.repr v i.succ) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [Fin.sum_univ_succ]
  rfl

theorem frameVec_zero (α : ℝ) : frameVec b α 0 = α • b 0 := by simp [frameVec]

theorem frameVec_single (l : ℝ) (i : Fin 3) :
    frameVec b l (Pi.single i (1 : ℝ)) = l • b 0 + b i.succ := by
  simp [frameVec, Pi.single_apply, ite_smul]

theorem sum_single_sq (i : Fin 3) : ∑ j, ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three]

theorem sum_mul_single_sq (c : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, c j * ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 = c i := by
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Bilinear expansion on frame vectors. -/
theorem form_frameVec (F : E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) (β : Fin 3 → ℝ) :
    F (frameVec b α β) (frameVec b α β) =
      α * (α * F (b 0) (b 0) + ∑ j, β j * F (b j.succ) (b 0)) +
        ∑ i, β i * (α * F (b 0) (b i.succ) + ∑ j, β j * F (b j.succ) (b i.succ)) := by
  simp [frameVec, map_add, map_smul, map_sum, add_apply, smul_apply, smul_eq_mul]

/-! ### Readings -/

theorem IsFrame.metric_quad (h : IsFrame G B b ρ p) (hGs : IsSymmForm G) (α : ℝ) (β : Fin 3 → ℝ) :
    G (frameVec b α β) (frameVec b α β) = -α ^ 2 + ∑ i, β i ^ 2 := by
  have h0i' : ∀ i : Fin 3, G (b i.succ) (b 0) = 0 := fun i => (hGs _ _).trans (h.g0i i)
  rw [form_frameVec]
  simp only [h.g00, h.g0i, h0i', h.gij]
  simp only [Fin.sum_univ_three]
  simp
  ring

theorem IsFrame.stress_quad (h : IsFrame G B b ρ p) (hBs : IsSymmForm B) (α : ℝ) (β : Fin 3 → ℝ) :
    B (frameVec b α β) (frameVec b α β) = ρ * α ^ 2 + ∑ i, p i * β i ^ 2 := by
  have h0i' : ∀ i : Fin 3, B (b i.succ) (b 0) = 0 := fun i => (hBs _ _).trans (h.T0i i)
  rw [form_frameVec]
  simp only [h.T00, h.T0i, h0i', h.Tij]
  simp only [Fin.sum_univ_three]
  simp
  ring

/-- **The actual metric trace of a type-I form**: `tr (G⁻¹ ∘ B) = −ρ + Σ pᵢ`. -/
theorem IsFrame.formTrace_eq [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p)
    (hGs : IsSymmForm G) (hBs : IsSymmForm B) (hG : G.IsInvertible) :
    LorentzMetric.formTrace G B = -ρ + ∑ i, p i := by
  set c : Fin 4 → ℝ := Fin.cons (-ρ) p with hc
  have h0i' : ∀ i : Fin 3, G (b i.succ) (b 0) = 0 := fun i => (hGs _ _).trans (h.g0i i)
  have hB0i' : ∀ i : Fin 3, B (b i.succ) (b 0) = 0 := fun i => (hBs _ _).trans (h.T0i i)
  have key : ∀ a : Fin 4, G.inverse (B (b a)) = c a • b a := by
    intro a
    rw [hG.inverse_apply_eq]
    apply ContinuousLinearMap.coe_injective
    refine b.ext fun d => ?_
    simp only [ContinuousLinearMap.coe_coe, map_smul, smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) d
    · simp [hc, h.T00, h.g00]
    · simp [hc, h.T0i, h.g0i]
    · simp [hc, hB0i', h0i']
    · simp only [hc, Fin.cons_succ, h.Tij, h.gij]
      split_ifs <;> simp
  rw [LorentzMetric.formTrace, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, key, map_smul, b.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_succ]
  simp [hc]

theorem IsFrame.sec_quad [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p) (hGs : IsSymmForm G)
    (hBs : IsSymmForm B) (hG : G.IsInvertible) (α : ℝ) (β : Fin 3 → ℝ) :
    B (frameVec b α β) (frameVec b α β) -
        LorentzMetric.formTrace G B / 2 * G (frameVec b α β) (frameVec b α β) =
      (ρ + ∑ i, p i) / 2 * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, (ρ + p i) * β i ^ 2 := by
  rw [h.stress_quad hBs, h.metric_quad hGs, h.formTrace_eq hGs hBs hG]
  simp only [Fin.sum_univ_three]
  ring

/-- **Ricci form in a type-I frame** (any `Q` given by the trace-reversed Einstein form):
`Q(v) = D (α² − Σβᵢ²) + Σ κ(ρ+pᵢ) βᵢ²`. -/
theorem IsFrame.ricci_quad [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p) (hGs : IsSymmForm G)
    (hBs : IsSymmForm B) (hG : G.IsInvertible) {κ Λ : ℝ} {Q : E → ℝ}
    (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v)
    (α : ℝ) (β : Fin 3 → ℝ) :
    Q (frameVec b α β) =
      dCoef κ Λ ρ p * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, κ * (ρ + p i) * β i ^ 2 := by
  rw [hQ, h.sec_quad hGs hBs hG, h.metric_quad hGs]
  simp only [dCoef, Fin.sum_univ_three]
  ring

/-! ### Actual null and timelike witnesses -/

/-- `b₀ + bᵢ` is a non-zero null vector in the time cone of `τ`. -/
theorem IsFrame.null_witness (h : IsFrame G B b ρ p) (hGl : IsLorentzian G) {τ : E}
    (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) (i : Fin 3) :
    b 0 + b i.succ ≠ 0 ∧ G (b 0 + b i.succ) (b 0 + b i.succ) = 0 ∧ G τ (b 0 + b i.succ) < 0 := by
  have e3 : G (b i.succ) (b 0) = 0 := (hGl.symm _ _).trans (h.g0i i)
  have e4 : G (b i.succ) (b i.succ) = 1 := by rw [h.gij]; simp
  have h1 : G (b 0) (b 0 + b i.succ) = -1 := by rw [map_add, h.g00, h.g0i]; ring
  have hne : b 0 + b i.succ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; norm_num at h1
  have hnull : G (b 0 + b i.succ) (b 0 + b i.succ) = 0 := by
    simp only [map_add, add_apply, h.g00, h.g0i, e3, e4]; norm_num
  refine ⟨hne, hnull, ?_⟩
  exact cone_same hGl (by rw [h.g00]; norm_num) hτ (by rw [hGl.symm]; exact hτ0) hnull.le hne
    (by rw [h1]; norm_num)

/-- **Boost witness**: for `l > 1`, `l b₀ + bᵢ` is timelike (`G = 1 − l²`) in the cone of `τ`. -/
theorem IsFrame.boost_witness (h : IsFrame G B b ρ p) (hGl : IsLorentzian G) {τ : E}
    (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) (i : Fin 3) {l : ℝ} (hl : 1 < l) :
    G (l • b 0 + b i.succ) (l • b 0 + b i.succ) = 1 - l ^ 2 ∧ G τ (l • b 0 + b i.succ) < 0 := by
  have e3 : G (b i.succ) (b 0) = 0 := (hGl.symm _ _).trans (h.g0i i)
  have e4 : G (b i.succ) (b i.succ) = 1 := by rw [h.gij]; simp
  have h1 : G (b 0) (l • b 0 + b i.succ) = -l := by
    simp only [map_add, map_smul, smul_eq_mul, h.g00, h.g0i]; ring
  have hq : G (l • b 0 + b i.succ) (l • b 0 + b i.succ) = 1 - l ^ 2 := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.g00, h.g0i, e3, e4]; ring
  have hne : l • b 0 + b i.succ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; linarith
  refine ⟨hq, ?_⟩
  exact cone_same hGl (by rw [h.g00]; norm_num) hτ (by rw [hGl.symm]; exact hτ0)
    (by rw [hq]; nlinarith) hne (by rw [h1]; linarith)

theorem IsFrame.b0_ne_zero (h : IsFrame G B b ρ p) : b 0 ≠ 0 := by
  intro h0; have := h.g00; rw [h0] at this; simp at this

/-! ### Pointwise necessary and sufficient criteria -/

/-- **Matter NEC in a type-I frame** ↔ `∀ i, ρ + pᵢ ≥ 0`. -/
theorem IsFrame.nullPos_stress_iff (h : IsFrame G B b ρ p) (hGl : IsLorentzian G)
    (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) :
    NullPos G τ (fun k => B k k) ↔ NullCriterion ρ p := by
  constructor
  · intro hN i
    obtain ⟨hne, hnull, hfut⟩ := h.null_witness hGl hτ hτ0 i
    have h1 := hN _ hne hnull hfut
    have hv : b 0 + b i.succ = frameVec b 1 (Pi.single i 1) := by rw [frameVec_single, one_smul]
    simp only at h1
    rw [hv, h.stress_quad hBs, sum_mul_single_sq] at h1
    simpa using h1
  · intro hC k hk0 hkk _
    obtain ⟨α, β, rfl⟩ : ∃ α β, k = frameVec b α β := ⟨_, _, decomp b k⟩
    rw [h.metric_quad hGl.1] at hkk
    show 0 ≤ B (frameVec b α β) (frameVec b α β)
    rw [h.stress_quad hBs]
    have hα : α ^ 2 = ∑ i, β i ^ 2 := by linarith
    have e : ρ * α ^ 2 + ∑ i, p i * β i ^ 2 = ∑ i, (ρ + p i) * β i ^ 2 := by
      rw [hα]; simp only [Fin.sum_univ_three]; ring
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (sq_nonneg _)

/-- **Matter SEC in a type-I frame** ↔ `ρ + Σp ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`.  The pressure signs are
obtained from future **timelike** vectors only (real boosts `l b₀ + bᵢ`). -/
theorem IsFrame.timelikePos_sec_iff [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p)
    (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) :
    TimelikePos G τ (fun v => B v v - LorentzMetric.formTrace G B / 2 * G v v) ↔
      SECCriterion ρ p := by
  have hGi : G.IsInvertible := hGl.isInvertible
  constructor
  · intro hT
    have hb0 := hT (b 0) (by rw [h.g00]; norm_num) hτ0
    have e0 : b 0 = frameVec b 1 0 := by rw [frameVec_zero, one_smul]
    simp only at hb0
    rw [e0, h.sec_quad hGl.1 hBs hGi] at hb0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, add_zero, sub_zero, one_pow, mul_one] at hb0
    have hA : 0 ≤ ρ + ∑ i, p i := by linarith
    refine ⟨hA, fun i => ?_⟩
    by_contra hneg
    push Not at hneg
    set c := ρ + p i with hcdef
    set A := (ρ + ∑ i, p i) / 2 with hAdef
    have hA0 : 0 ≤ A := by rw [hAdef]; linarith
    set ε := -c / (2 * (A + 1)) with hεdef
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    set l := Real.sqrt (1 + ε) with hldef
    have hl2 : l ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
    have hl : 1 < l := by
      rw [hldef, Real.lt_sqrt zero_le_one]; linarith
    obtain ⟨hq, hfut⟩ := h.boost_witness hGl hτ hτ0 i hl
    have h1 := hT _ (by rw [hq]; nlinarith) hfut
    simp only at h1
    rw [← frameVec_single, h.sec_quad hGl.1 hBs hGi, sum_single_sq, sum_mul_single_sq] at h1
    have key : (A * ε + c) * (2 * (A + 1)) = c * (A + 2) := by
      rw [hεdef]; field_simp; ring
    have hneg' : A * ε + c < 0 := by
      by_contra hh
      push Not at hh
      have := mul_nonneg hh (by linarith : (0 : ℝ) ≤ 2 * (A + 1))
      rw [key] at this
      nlinarith
    have : (ρ + ∑ i, p i) / 2 * (l ^ 2 - 1) + (ρ + p i) = A * ε + c := by
      rw [hl2, hAdef, hcdef]; ring
    linarith
  · rintro ⟨hA, hC⟩ v hvv _
    obtain ⟨α, β, rfl⟩ : ∃ α β, v = frameVec b α β := ⟨_, _, decomp b v⟩
    rw [h.metric_quad hGl.1] at hvv
    show 0 ≤ B (frameVec b α β) (frameVec b α β) -
      LorentzMetric.formTrace G B / 2 * G (frameVec b α β) (frameVec b α β)
    rw [h.sec_quad hGl.1 hBs hGi]
    have h1 : 0 ≤ (ρ + ∑ i, p i) / 2 * (α ^ 2 - ∑ i, β i ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ ∑ i, (ρ + p i) * β i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (sq_nonneg _)
    linarith

/-- **Causal Ricci convergence in a type-I frame** (`κ > 0`) ↔ `D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`. -/
theorem IsFrame.causalPos_ricci_iff [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p)
    (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0)
    {κ Λ : ℝ} (hκ : 0 < κ) {Q : E → ℝ}
    (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v) :
    CausalPos G τ Q ↔ PressureCriterion κ Λ ρ p := by
  have hGi : G.IsInvertible := hGl.isInvertible
  constructor
  · intro hC
    have hb0 := hC (b 0) h.b0_ne_zero (by rw [h.g00]; norm_num) hτ0
    have e0 : b 0 = frameVec b 1 0 := by rw [frameVec_zero, one_smul]
    rw [e0, h.ricci_quad hGl.1 hBs hGi hQ] at hb0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, sub_zero, one_pow, mul_one, add_zero] at hb0
    refine ⟨hb0, fun i => ?_⟩
    obtain ⟨hne, hnull, hfut⟩ := h.null_witness hGl hτ hτ0 i
    have h1 := hC _ hne hnull.le hfut
    have hv : b 0 + b i.succ = frameVec b 1 (Pi.single i 1) := by rw [frameVec_single, one_smul]
    rw [hv, h.ricci_quad hGl.1 hBs hGi hQ, sum_single_sq] at h1
    have e : ∑ j, κ * (ρ + p j) * ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 = κ * (ρ + p i) :=
      sum_mul_single_sq (fun j => κ * (ρ + p j)) i
    rw [e] at h1
    have : 0 ≤ κ * (ρ + p i) := by simpa using h1
    exact (mul_nonneg_iff_of_pos_left hκ).1 this
  · rintro ⟨hD, hP⟩ v _ hvv _
    obtain ⟨α, β, rfl⟩ : ∃ α β, v = frameVec b α β := ⟨_, _, decomp b v⟩
    rw [h.metric_quad hGl.1] at hvv
    rw [h.ricci_quad hGl.1 hBs hGi hQ]
    have h1 : 0 ≤ dCoef κ Λ ρ p * (α ^ 2 - ∑ i, β i ^ 2) := mul_nonneg hD (by linarith)
    have h2 : 0 ≤ ∑ i, κ * (ρ + p i) * β i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hκ.le (hP i)) (sq_nonneg _)
    linarith

/-- **Null Ricci convergence in a type-I frame** (`κ > 0`, any `Λ`) ↔ `∀ i, ρ + pᵢ ≥ 0`. -/
theorem IsFrame.nullPos_ricci_iff [FiniteDimensional ℝ E] (h : IsFrame G B b ρ p)
    (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0)
    {κ Λ : ℝ} (hκ : 0 < κ) {Q : E → ℝ}
    (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v) :
    NullPos G τ Q ↔ NullCriterion ρ p := by
  have hGi : G.IsInvertible := hGl.isInvertible
  constructor
  · intro hN i
    obtain ⟨hne, hnull, hfut⟩ := h.null_witness hGl hτ hτ0 i
    have h1 := hN _ hne hnull hfut
    have hv : b 0 + b i.succ = frameVec b 1 (Pi.single i 1) := by rw [frameVec_single, one_smul]
    rw [hv, h.ricci_quad hGl.1 hBs hGi hQ, sum_single_sq] at h1
    have e : ∑ j, κ * (ρ + p j) * ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 = κ * (ρ + p i) :=
      sum_mul_single_sq (fun j => κ * (ρ + p j)) i
    rw [e] at h1
    have : 0 ≤ κ * (ρ + p i) := by simpa using h1
    exact (mul_nonneg_iff_of_pos_left hκ).1 this
  · intro hC k _ hkk _
    obtain ⟨α, β, rfl⟩ : ∃ α β, k = frameVec b α β := ⟨_, _, decomp b k⟩
    rw [h.metric_quad hGl.1] at hkk
    rw [h.ricci_quad hGl.1 hBs hGi hQ]
    have hα : α ^ 2 - ∑ i, β i ^ 2 = 0 := by linarith
    rw [hα, mul_zero, zero_add]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hκ.le (hC i)) (sq_nonneg _)

end TypeI

/-! ### Chart point and point level on an arbitrary space-time -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}

/-- **The actual matter trace in a type-I frame** at a chart point: `tr_g T = −ρ + Σ pᵢ`. -/
theorem TypeIFrame.traceT_eq (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U) :
    S.traceT T e he y = -F.ρ + ∑ i, F.p i :=
  F.frame.formTrace_eq ((S.metric e he).lorentz y hy).1 (T.symm e he y)
    ((S.metric e he).isInvertible hy)

theorem TypeIFrame.metric_quad (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U)
    (α : ℝ) (β : Fin 3 → ℝ) :
    (S.metric e he).g y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) =
      -α ^ 2 + ∑ i, β i ^ 2 :=
  F.frame.metric_quad ((S.metric e he).lorentz y hy).1 α β

theorem TypeIFrame.stress_quad (F : S.TypeIFrame T e he y) (α : ℝ) (β : Fin 3 → ℝ) :
    T.T e he y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) =
      F.ρ * α ^ 2 + ∑ i, F.p i * β i ^ 2 :=
  F.frame.stress_quad (T.symm e he y) α β

/-- **The actual Ricci form in a type-I frame** from the full Einstein equation at the chart point
(old trace reversal). -/
theorem TypeIFrame.ricci_quad (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U)
    {κ Λ : ℝ} (hefe : S.EinsteinEquationAt T κ Λ e he y) (α : ℝ) (β : Fin 3 → ℝ) :
    (S.metric e he).ricci y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) =
      TypeI.dCoef κ Λ F.ρ F.p * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, κ * (F.ρ + F.p i) * β i ^ 2 :=
  F.frame.ricci_quad ((S.metric e he).lorentz y hy).1 (T.symm e he y)
    ((S.metric e he).isInvertible hy) (Q := fun v => (S.metric e he).ricci y v v)
    (fun v => S.ricci_eq_traceReversed T Fact.out hy hefe v v) α β

/-! ### Point level (preferred chart) -/

theorem timeAt_timelike (x : X) :
    (S.met x).g (chartAt E x x) (S.timeAt x) (S.timeAt x) < 0 :=
  (tCone_timeAt (S := S) x).1

theorem met_lorentz (x : X) : IsLorentzian ((S.met x).g (chartAt E x x)) :=
  (S.met x).lorentz _ (S.met_mem_U x)

/-- **Matter NEC at a point** ↔ `∀ i, ρ + pᵢ ≥ 0` (any type-I frame at that point). -/
theorem matterNECAt_iff_typeI {x : X} (F : S.TypeIFrameAt T x) :
    S.MatterNECAt T x ↔ TypeI.NullCriterion F.ρ F.p := by
  rw [← F.frame.nullPos_stress_iff (met_lorentz x) (T.symm _ _ _) (timeAt_timelike x) F.future]
  constructor
  · intro h k hk0 hkk hτk; exact h k ⟨hk0, hkk.le, hτk⟩ hkk
  · intro h k hk hkk; exact h k hk.1 hkk hk.2.2

/-- **Matter SEC at a point** ↔ `ρ + Σp ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`. -/
theorem matterSECAt_iff_typeI {x : X} (F : S.TypeIFrameAt T x) :
    S.MatterSECAt T x ↔ TypeI.SECCriterion F.ρ F.p := by
  rw [← F.frame.timelikePos_sec_iff (met_lorentz x) (T.symm _ _ _) (timeAt_timelike x) F.future]
  constructor
  · intro h v hvv hτv; exact h v ⟨hvv, hτv⟩
  · intro h v hv; exact h v hv.1 hv.2

/-- **Ricci convergence at a point** (`κ > 0`, full EFE) ↔ `D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`. -/
theorem ricciConvergenceAt_iff_typeI {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    {x : X} (F : S.TypeIFrameAt T x) :
    S.RicciConvergenceAt x ↔ TypeI.PressureCriterion κ Λ F.ρ F.p := by
  have hy := S.met_mem_U x
  rw [← F.frame.causalPos_ricci_iff (met_lorentz x) (T.symm _ _ _) (timeAt_timelike x) F.future hκ
    (Q := fun v => (S.met x).ricci (chartAt E x x) v v)
    (fun v => S.ricci_eq_traceReversed T Fact.out hy (hefe _ _ _ hy) v v)]
  constructor
  · intro h v hv0 hvv hτv; exact h v ⟨hv0, hvv, hτv⟩
  · intro h v hv; exact h v hv.1 hv.2.1 hv.2.2

/-- **Null Ricci convergence at a point** (`κ > 0`, full EFE, any `Λ`) ↔ `∀ i, ρ + pᵢ ≥ 0`. -/
theorem nullRicciConvergenceAt_iff_typeI {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    {x : X} (F : S.TypeIFrameAt T x) :
    S.NullRicciConvergenceAt x ↔ TypeI.NullCriterion F.ρ F.p := by
  have hy := S.met_mem_U x
  rw [← F.frame.nullPos_ricci_iff (met_lorentz x) (T.symm _ _ _) (timeAt_timelike x) F.future hκ
    (Q := fun v => (S.met x).ricci (chartAt E x x) v v)
    (fun v => S.ricci_eq_traceReversed T Fact.out hy (hefe _ _ _ hy) v v)]
  constructor
  · intro h k hk0 hkk hτk; exact h k ⟨hk0, hkk.le, hτk⟩ hkk
  · intro h k hk hkk; exact h k hk.1 hkk hk.2.2

end LorentzSpacetime

end SingularityLab.Geometry
