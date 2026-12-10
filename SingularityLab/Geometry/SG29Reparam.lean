import SingularityLab.Geometry.SG29Spec
import SingularityLab.Geometry.C2ExpRadial

/-!
# SG-29 §4/§6 toolkit: positive affine reparametrisation at the actual `C²` level

The §4 surgery glues a shortened radial back onto the original prefix/suffix through the positive
affine map `t ↦ (t − a′)/(b′ − a′)`, and §6 compares lengths across `φ(s) = m + (s − m)/k`.  Both
need, at the actual `C²` level (not the frozen smooth `ptInt`), that

* the metric pairing `gA` picks up the square of the slope (`gA_comp_affine`);
* the actual proper time `properTimeC2` is invariant under a positive affine reparametrisation
  (`properTimeC2_comp_affine`);
* the actual pieces `CCPiece`/`TLPiece` are stable under positive affine reparametrisation
  (`CCPiece.comp_affine`, `TLPiece.comp_affine`).

Only the actual definitions `vel`, `gA`, `properTimeC2` and the frozen C¹ cone data are used; no
smoothness hypothesis beyond the pieces themselves is introduced.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzMetricC2

/-- §6 **affine reparametrisation of a `C²` chart geodesic** (translation composed with scaling;
the frozen `C²` files carry only the pure scaling `comp_mul`). -/
theorem IsGeodesic.comp_affine' {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) {l : ℝ} (hl : l ≠ 0) (m : ℝ) :
    M.IsGeodesic (fun s => c (l * s + m)) ((fun s => l * s + m) ⁻¹' K) := by
  have hcont : Continuous fun s : ℝ => l * s + m := by fun_prop
  have hopen : IsOpen ((fun s => l * s + m) ⁻¹' K) := h.isOpen.preimage hcont
  have himg : (fun s => l * s + m) ⁻¹' K = (fun r => (r - m) / l) '' K := by
    ext s
    simp only [mem_preimage, mem_image]
    constructor
    · intro hs
      exact ⟨l * s + m, hs, by field_simp; ring⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : l * ((r - m) / l) + m = r := by field_simp; ring
      rw [h1]
      exact hr
  have hd : ∀ s ∈ (fun s => l * s + m) ⁻¹' K,
      HasDerivAt (fun s => c (l * s + m)) (l • deriv c (l * s + m)) s := fun s hs => by
    have := (h.hasDerivAt _ hs).scomp s (((hasDerivAt_id s).const_mul l).add_const m)
    simpa [Function.comp_def] using this
  refine ⟨hopen, ?_, ?_, fun s hs => h.mem_U _ hs, fun s hs => (hd s hs).deriv ▸ hd s hs, ?_⟩
  · rw [himg]
    exact h.isPreconnected.image _ (by fun_prop)
  · obtain ⟨t, ht⟩ := h.nonempty
    refine ⟨(t - m) / l, ?_⟩
    have h1 : l * ((t - m) / l) + m = t := by field_simp; ring
    show l * ((t - m) / l) + m ∈ K
    rw [h1]
    exact ht
  · intro s hs
    have hev : deriv (fun s => c (l * s + m)) =ᶠ[𝓝 s] fun s => l • deriv c (l * s + m) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun r hr => (hd r hr).deriv
    have h2 := (h.hasDerivAt_deriv _ hs).scomp s (((hasDerivAt_id s).const_mul l).add_const m)
    refine (h2.const_smul l).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [(hd s hs).deriv]
    simp [smul_smul]

end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- §4/§6 chain rule for the actual preferred-chart velocity under `s ↦ l s + m` (both sides are
`deriv`s, so no differentiability hypothesis is needed). -/
theorem vel_comp_affine_local (σ : ℝ → X) (l m t : ℝ) :
    vel (E := E) (fun s => σ (l * s + m)) t = l • vel (E := E) σ (l * t + m) := by
  simp only [vel]
  calc deriv (fun s => chartAt E (σ (l * t + m)) (σ (l * s + m))) t
      = l • deriv (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) (l * t) :=
        deriv_comp_mul_left l (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) t
    _ = _ := by
        rw [deriv_comp_add_const (f := fun s => chartAt E (σ (l * t + m)) (σ s)) (a := m)]

/-- §6 **affine reparametrisation of an actual space-time geodesic** at the `C²` level. -/
theorem IsSpacetimeGeodesic.comp_affine' {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {l : ℝ} (hl : l ≠ 0) (c : ℝ) :
    S.IsSpacetimeGeodesic (fun s => γ (l * s + c)) ((fun s => l * s + c) ⁻¹' I) := by
  have hcont : Continuous fun s : ℝ => l * s + c := by fun_prop
  have himg : (fun s => l * s + c) ⁻¹' I = (fun r => (r - c) / l) '' I := by
    ext s
    simp only [mem_preimage, mem_image]
    constructor
    · intro hs; exact ⟨l * s + c, hs, by field_simp; ring⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : l * ((r - c) / l) + c = r := by field_simp; ring
      rw [h1]; exact hr
  refine ⟨h.1.preimage hcont, ?_, ?_, fun t ht => ?_⟩
  · rw [himg]
    exact h.2.1.image _ (by fun_prop)
  · obtain ⟨t, ht⟩ := h.2.2.1
    refine ⟨(t - c) / l, ?_⟩
    have h1 : l * ((t - c) / l) + c = t := by field_simp; ring
    show l * ((t - c) / l) + c ∈ I
    rw [h1]; exact ht
  · obtain ⟨e, he, K, htK, hKI, hKe, hg⟩ := h.2.2.2 (l * t + c) ht
    refine ⟨e, he, (fun s => l * s + c) ⁻¹' K, htK, preimage_mono hKI,
      fun s hs => hKe _ hs, (LorentzMetricC2.IsGeodesic.comp_affine' hg hl c)⟩

/-- §4/§6 **the actual metric pairing scales by the square of a positive affine slope**. -/
theorem gA_comp_affine (σ : ℝ → X) (l m t : ℝ) :
    S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
        (vel (fun s => σ (l * s + m))) t
      = l ^ 2 * S.gA σ (vel σ) (vel σ) (l * t + m) := by
  simp only [gA, vel_comp_affine_local, map_smul, smul_apply, smul_eq_mul]
  ring

/-- §4/§6 **actual proper time is invariant under a positive affine reparametrisation**. -/
theorem properTimeC2_comp_affine (σ : ℝ → X) {l : ℝ} (hl : 0 < l) (m a b : ℝ) :
    S.properTimeC2 (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l)
      = S.properTimeC2 σ a b := by
  unfold properTimeC2
  have hint : ∀ t : ℝ,
      Real.sqrt (-(S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
        (vel (fun s => σ (l * s + m))) t))
        = l * Real.sqrt (-(S.gA σ (vel σ) (vel σ) (l * t + m))) := by
    intro t
    rw [S.gA_comp_affine σ l m t]
    rw [show -(l ^ 2 * S.gA σ (vel σ) (vel σ) (l * t + m))
        = l ^ 2 * -(S.gA σ (vel σ) (vel σ) (l * t + m)) by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
  simp only [hint]
  have e1 : l * ((a - m) / l) + m = a := by field_simp; ring
  have e2 : l * ((b - m) / l) + m = b := by field_simp; ring
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ => Real.sqrt (-(S.gA σ (vel σ) (vel σ) u))) hl.ne']
  rw [e1, e2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

/-- §4/§6 **actual `C¹` future causal pieces are stable under positive affine reparametrisation**. -/
theorem CCPiece.comp_affine {σ : ℝ → X} {a b l m : ℝ} (h : S.CCPiece σ a b) (hl : 0 < l) :
    S.CCPiece (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l) := by
  have hab : (a - m) / l < (b - m) / l := by
    rw [div_lt_div_iff_of_pos_right hl]; linarith [h.1]
  refine ⟨hab, fun t ht => ?_⟩
  have ht' : l * t + m ∈ Icc a b := by
    constructor
    · have := (div_le_iff₀ hl).1 ht.1; linarith
    · have := (le_div_iff₀ hl).1 ht.2; linarith
  obtain ⟨hcont, hcd, hne, hgA, hfut⟩ := h.2 (l * t + m) ht'
  have htmm : l * t + m = l * t + m := rfl
  have hcont' : ContinuousAt (fun s => σ (l * s + m)) t :=
    ContinuousAt.comp (g := σ) (f := fun s : ℝ => l * s + m) hcont (by fun_prop)
  have hcd' : ContDiffAt ℝ 1 (fun s => chartAt E (σ (l * t + m)) (σ (l * s + m))) t := by
    have hin : ContDiffAt ℝ 1 (fun u : ℝ => l * u + m) t := by fun_prop
    simpa [Function.comp_def] using hcd.comp t hin
  have hvel : vel (E := E) (fun s => σ (l * s + m)) t = l • vel (E := E) σ (l * t + m) :=
    vel_comp_affine_local σ l m t
  have hne' : vel (E := E) (fun s => σ (l * s + m)) t ≠ 0 := by
    rw [hvel]
    exact fun h0 => hne ((smul_eq_zero.1 h0).resolve_left hl.ne')
  have hgA' : S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
      (vel (fun s => σ (l * s + m))) t ≤ 0 := by
    rw [S.gA_comp_affine σ l m t]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hgA
  have hfut' : S.IsFutureVecC2 (σ (l * t + m)) (vel (fun s => σ (l * s + m)) t) := by
    rw [hvel]
    show (S.met (σ (l * t + m))).g (chartAt E (σ (l * t + m)) (σ (l * t + m)))
      (S.timeVecC2 (σ (l * t + m))) (l • vel σ (l * t + m)) < 0
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hl hfut
  exact ⟨hcont', hcd', hne', hgA', hfut'⟩

/-- §4/§6 **actual future timelike pieces are stable under positive affine reparametrisation**. -/
theorem TLPiece.comp_affine {σ : ℝ → X} {a b l m : ℝ} (h : S.TLPiece σ a b) (hl : 0 < l) :
    S.TLPiece (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l) := by
  have hab : (a - m) / l < (b - m) / l := by
    rw [div_lt_div_iff_of_pos_right hl]; linarith [h.1]
  refine ⟨hab, fun t ht => ?_⟩
  have ht' : l * t + m ∈ Icc a b := by
    constructor
    · have := (div_le_iff₀ hl).1 ht.1; linarith
    · have := (le_div_iff₀ hl).1 ht.2; linarith
  obtain ⟨hcont, hcd, hgA, hfut⟩ := h.2 (l * t + m) ht'
  have hcont' : ContinuousAt (fun s => σ (l * s + m)) t :=
    ContinuousAt.comp (g := σ) (f := fun s : ℝ => l * s + m) hcont (by fun_prop)
  have hcd' : ContDiffAt ℝ 1 (fun s => chartAt E (σ (l * t + m)) (σ (l * s + m))) t := by
    have hin : ContDiffAt ℝ 1 (fun u : ℝ => l * u + m) t := by fun_prop
    simpa [Function.comp_def] using hcd.comp t hin
  have hvel : vel (E := E) (fun s => σ (l * s + m)) t = l • vel (E := E) σ (l * t + m) :=
    vel_comp_affine_local σ l m t
  have hgA' : S.gA (fun s => σ (l * s + m)) (vel (fun s => σ (l * s + m)))
      (vel (fun s => σ (l * s + m))) t < 0 := by
    rw [S.gA_comp_affine σ l m t]
    exact mul_neg_of_pos_of_neg (by positivity) hgA
  have hfut' : S.IsFutureVecC2 (σ (l * t + m)) (vel (fun s => σ (l * s + m)) t) := by
    rw [hvel]
    show (S.met (σ (l * t + m))).g (chartAt E (σ (l * t + m)) (σ (l * t + m)))
      (S.timeVecC2 (σ (l * t + m))) (l • vel σ (l * t + m)) < 0
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hl hfut
  exact ⟨hcont', hcd', hgA', hfut'⟩

/-- §4 **positive affine reparametrisation with an explicit interval**: the piece is stable when
the radial on `[0,1]` is spread over the actual interval `[u,v]`. -/
theorem TLPiece.comp_div {σ : ℝ → X} {u v : ℝ} (h : S.TLPiece σ 0 1) (huv : u < v) :
    S.TLPiece (fun t => σ ((t - u) / (v - u))) u v := by
  have hv : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hl : 0 < (v - u)⁻¹ := inv_pos.mpr (sub_pos.mpr huv)
  have hfun : (fun t => σ ((t - u) / (v - u)))
      = fun s => σ ((v - u)⁻¹ * s + -(u * (v - u)⁻¹)) := by
    funext t
    congr 1
    field_simp
    ring
  have h0 : ((0 : ℝ) - -(u * (v - u)⁻¹)) / (v - u)⁻¹ = u := by
    rw [div_eq_iff (inv_ne_zero hv)]
    ring
  have h1 : ((1 : ℝ) - -(u * (v - u)⁻¹)) / (v - u)⁻¹ = v := by
    rw [div_eq_iff (inv_ne_zero hv)]
    field_simp
    ring
  have hmain := h.comp_affine (l := (v - u)⁻¹) (m := -(u * (v - u)⁻¹)) hl
  rw [h0, h1] at hmain
  rw [hfun]
  exact hmain

/-- §4 the same for the actual proper time. -/
theorem properTimeC2_comp_div (σ : ℝ → X) {u v : ℝ} (huv : u < v) :
    S.properTimeC2 (fun t => σ ((t - u) / (v - u))) u v = S.properTimeC2 σ 0 1 := by
  have hv : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hl : 0 < (v - u)⁻¹ := inv_pos.mpr (sub_pos.mpr huv)
  have hfun : (fun t => σ ((t - u) / (v - u)))
      = fun s => σ ((v - u)⁻¹ * s + -(u * (v - u)⁻¹)) := by
    funext t
    congr 1
    field_simp
    ring
  have h0 : ((0 : ℝ) - -(u * (v - u)⁻¹)) / (v - u)⁻¹ = u := by
    rw [div_eq_iff (inv_ne_zero hv)]
    ring
  have h1 : ((1 : ℝ) - -(u * (v - u)⁻¹)) / (v - u)⁻¹ = v := by
    rw [div_eq_iff (inv_ne_zero hv)]
    field_simp
    ring
  have hmain := S.properTimeC2_comp_affine σ hl (-(u * (v - u)⁻¹)) 0 1
  rw [h0, h1] at hmain
  rw [hfun]
  exact hmain

end LorentzSpacetimeC2

end SingularityLab.Geometry
