import SingularityLab.Geometry.ConjugateNonMax

/-!
# SG-02 closeout 5d: null non-maximality (longitudinal correction)

For a future-directed null space-time geodesic, an integrally negative screen index form does not
make the curve pointwise timelike by itself.  We use the standard longitudinal correction: with a
parallel transverse null field `L` (`g(γ',L) = −1`) and `h` solving `h' = c₀ − q(V)` piecewise
(`c₀ = I/(b−a) < 0`, `h = 0` at the ends), the exponential variation with acceleration
`Z = −h L` has, by the **pointwise second variation of energy**,

`E(0,t) = 0`, `∂_sE(0,t) = 0`, `∂_s²E(0,t) = 2(q(V) + g(D_tZ,γ')) = 2c₀ < 0`

on every piece, hence `E(s,t) < 0` for small `s ≠ 0` uniformly in `t` (`energy_neg_null`).
The resulting piecewise smooth curve is future-directed timelike with the same end points
(`exists_timelike_pw_null`).  Combined with an interior conjugate pair, this gives
`timelike_of_conjugate_null`: the end points of a null geodesic segment with an interior conjugate
pair are joined by a future-directed timelike curve.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

theorem contDiffAt_deriv_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ 3 f t) : ContDiffAt ℝ 2 (deriv f) t := by
  have : deriv f = fun s => fderiv ℝ f s 1 := funext fun s => (fderiv_apply_one_eq_deriv).symm
  rw [this]
  exact (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

/-- **The index integrand of a smooth field is `C²` along the geodesic.** -/
theorem contDiffAt_indexIntegrandA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : SmoothAlong γ V I) {t : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ 2 (S.indexIntegrandA γ V) t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hg := hL.geodesic S hγ hc
  have hev : S.indexIntegrandA γ V =ᶠ[𝓝 t] (S.metric _ hc).indexIntegrandGeom
      (fun r => chartAt E (γ t) (γ r)) (rep (chartAt E (γ t)) γ V) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs =>
      S.indexIntegrandA_chart hc hγ hL hs ((hV s (hL.sub hs)).differentiableAt (by norm_num))
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  set M := S.metric _ hc
  set γe : ℝ → E := fun r => chartAt E (γ t) (γ r)
  set Ve := rep (chartAt E (γ t)) γ V
  have hγe : ContDiffAt ℝ 2 γe t :=
    (hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htL)).of_le (WithTop.coe_le_coe.2 le_top)
  have hT : ContDiffAt ℝ 2 (deriv γe) t :=
    ((hg.contDiffOn.deriv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds htL)).of_le (WithTop.coe_le_coe.2 le_top)
  have hVe : ContDiffAt ℝ 3 Ve t := S.smoothAlong_chart hγ hV ht hc (mem_chart_source E (γ t))
  have hU := hg.mem_U t htL
  have hgm : ContDiffAt ℝ 2 (fun r => M.g (γe r)) t :=
    ((M.contDiffAt_g hU).of_le (WithTop.coe_le_coe.2 le_top)).comp t hγe
  have hΓ : ContDiffAt ℝ 2 (fun r => M.Γ (γe r)) t :=
    ((M.contDiffAt_Γ hU).of_le (WithTop.coe_le_coe.2 le_top)).comp t hγe
  have hDΓ : ContDiffAt ℝ 2 (fun r => fderiv ℝ M.Γ (γe r)) t :=
    ((M.contDiffAt_Γ hU).fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).comp t hγe
  have hV2 : ContDiffAt ℝ 2 Ve t := hVe.of_le (by norm_num)
  have hcov : ContDiffAt ℝ 2 (M.covD γe Ve) t :=
    (contDiffAt_deriv_of_contDiffAt hVe).add ((hΓ.clm_apply hT).clm_apply hV2)
  have hR : ContDiffAt ℝ 2 (fun r => M.riem (γe r) (Ve r) (deriv γe r) (deriv γe r)) t := by
    simp only [LorentzMetric.riem]
    exact ((((hDΓ.clm_apply hV2).clm_apply hT).clm_apply hT).sub
      (((hDΓ.clm_apply hT).clm_apply hV2).clm_apply hT)).add
      ((hΓ.clm_apply hV2).clm_apply ((hΓ.clm_apply hT).clm_apply hT)) |>.sub
      ((hΓ.clm_apply hT).clm_apply ((hΓ.clm_apply hV2).clm_apply hT))
  unfold LorentzMetric.indexIntegrandGeom
  exact ((hgm.clm_apply hcov).clm_apply hcov).sub ((hgm.clm_apply hR).clm_apply hV2)

/-- **Pointwise negativity of the energy for a corrected null variation.** -/
theorem energy_neg_null {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {α β : ℝ}
    (hsub : Icc α β ⊆ I) (hnull : ∀ t ∈ Icc α β, S.gA γ (vel γ) (vel γ) t = 0) {V Z : ℝ → E}
    (hV : SmoothAlong γ V I) (hZ : SmoothAlong γ Z I)
    (hperp : ∀ t ∈ Icc α β, S.gA γ (S.covDA γ V) (vel γ) t = 0) {c₀ : ℝ} (hc₀ : c₀ < 0)
    (hq : ∀ t ∈ Icc α β, S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t = c₀) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc α β,
      (s ≠ 0 → S.energyV (S.expVar γ V Z) (s, t) < 0) ∧
      CurveDiffAt (E := E) (fun t => S.expVar γ V Z (s, t)) t := by
  classical
  set c := S.expVar γ V Z
  have hloc := fun t₁ (ht₁ : t₁ ∈ Icc α β) =>
    S.energyV_derivs hγ (hsub ht₁) (hV t₁ (hsub ht₁)) (hZ t₁ (hsub ht₁))
  choose O hOo hOmem hOI hOC hOcurve hOder using hloc
  set N : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc α β), O t₁ h
  have hNo : IsOpen N := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hOo t₁ h
  have hNC : ∀ q ∈ N, ContDiffAt ℝ 2 (S.energyV c) q ∧
      CurveDiffAt (E := E) (fun t => c (q.1, t)) q.2 := by
    intro q hq
    simp only [N, mem_iUnion] at hq
    obtain ⟨t₁, h, hq⟩ := hq
    exact ⟨hOC t₁ h q hq, hOcurve t₁ h q hq⟩
  set E₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ (S.energyV c) q (1, 0)
  set E₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ E₁ q (1, 0)
  have hE₁C : ∀ q ∈ N, ContDiffAt ℝ 1 E₁ q := fun q hq =>
    ((hNC q hq).1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hE₂c : ∀ q ∈ N, ContinuousAt E₂ q := fun q hq =>
    ((hE₁C q hq).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  -- values on the base slice
  have h0N : ∀ t ∈ Icc α β, ((0 : ℝ), t) ∈ N := fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hOmem t ht⟩⟩
  have hslice1 : ∀ q ∈ N, HasDerivAt (fun s => S.energyV c (s, q.2)) (E₁ (q.1, q.2)) q.1 :=
    fun q hq => hasDerivAt_slice_fst ((hNC q hq).1.differentiableAt (by norm_num))
  have hslice2 : ∀ q ∈ N, HasDerivAt (fun s => E₁ (s, q.2)) (E₂ (q.1, q.2)) q.1 :=
    fun q hq => hasDerivAt_slice_fst ((hE₁C q hq).differentiableAt (by norm_num))
  have hE₂0 : ∀ t ∈ Icc α β, E₂ (0, t) = 2 * c₀ := by
    intro t ht
    obtain ⟨-, hD2⟩ := hOder t ht t (hOmem t ht)
    have hev : (fun s => deriv (fun s' => S.energyV c (s', t)) s) =ᶠ[𝓝 0] fun s => E₁ (s, t) := by
      have hsl : Tendsto (fun s : ℝ => (s, t)) (𝓝 0) (𝓝 ((0 : ℝ), t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hsl.eventually (hNo.mem_nhds (h0N t ht))] with s hs
      exact (hslice1 (s, t) hs).deriv
    have := (hD2.congr_of_eventuallyEq hev.symm).unique (hslice2 (0, t) (h0N t ht))
    rw [← this, hq t ht]
  have hE₁0 : ∀ t ∈ Icc α β, E₁ (0, t) = 0 := by
    intro t ht
    obtain ⟨hD1, -⟩ := hOder t ht t (hOmem t ht)
    rw [(hslice1 (0, t) (h0N t ht)).unique hD1, hperp t ht, mul_zero]
  have hE0 : ∀ t ∈ Icc α β, S.energyV c (0, t) = 0 := fun t ht => by
    simp only [energyV, c, S.expVar_slice_zero]; exact hnull t ht
  -- uniform negativity of `∂_s²E`
  set N' : Set (ℝ × ℝ) := N ∩ E₂ ⁻¹' Iio c₀
  have hN'o : IsOpen N' := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hE₂c q hq).continuousWithinAt) hNo isOpen_Iio
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    ⟨h0N t ht, by show E₂ (0, t) < c₀; rw [hE₂0 t ht]; linarith⟩
  refine ⟨δ, hδ, fun s hs t ht => ⟨fun hs0 => ?_, (hNC _ (hδN s hs t ht).1).2⟩⟩
  exact neg_of_deriv2_neg (φ := fun s => S.energyV c (s, t)) (φ₁ := fun s => E₁ (s, t))
    (φ₂ := fun s => E₂ (s, t)) hδ (fun s hs => hslice1 (s, t) (hδN s hs t ht).1)
    (fun s hs => hslice2 (s, t) (hδN s hs t ht).1) (hE0 t ht) (hE₁0 t ht)
    (fun s hs => lt_trans (hδN s hs t ht).2 hc₀) s hs hs0

theorem smoothAlong_smul' {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {φ : ℝ → ℝ}
    (hV : SmoothAlong γ V I) (hφ : ∀ t ∈ I, ContDiffAt ℝ 3 φ t) :
    SmoothAlong γ (fun s => φ s • V s) I := fun t ht => by
  have : rep (chartAt E (γ t)) γ (fun s => φ s • V s) =
      fun s => φ s • rep (chartAt E (γ t)) γ V s := funext fun s => by simp [rep]
  rw [this]; exact (hφ t ht).smul (hV t ht)

/-- **Null non-maximality from a negative piecewise screen index form** (longitudinal
correction), with the `C¹` regularity of the pieces (SG-03 strengthening; `exists_timelike_pw_null`
is the corollary without it). -/
theorem exists_timelike_pw_null_c1 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {n : ℕ}
    {τ : ℕ → ℝ} (hτ : ∀ k < n, τ k ≤ τ (k + 1)) (hsub : Icc (τ 0) (τ n) ⊆ I)
    (hnull : ∀ t ∈ Icc (τ 0) (τ n), S.gA γ (vel γ) (vel γ) t = 0)
    (hne : ∀ t ∈ Icc (τ 0) (τ n), vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc (τ 0) (τ n), S.IsFutureVec (γ t) (vel γ t)) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) (hLk : ∀ t ∈ I, S.gA γ (vel γ) L t = -1) {V : ℕ → ℝ → E}
    (hV : ∀ k < n, SmoothAlong γ (V k) I)
    (hperp : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.gA γ (S.covDA γ (V k)) (vel γ) t = 0)
    (hjunc : ∀ k, k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1)))
    (hstart : V 0 (τ 0) = 0) (hend : V (n - 1) (τ n) = 0)
    (hneg : ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0) :
    ∃ (Z : ℕ → ℝ → E) (s : ℝ), s ≠ 0 ∧
      (∀ k < n, S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (Z k) (s, t)) (τ k) (τ (k + 1))) ∧
      (∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        ContinuousAt (fun t => S.expVar γ (V k) (Z k) (s, t)) t ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (S.expVar γ (V k) (Z k) (s, t))
          (S.expVar γ (V k) (Z k) (s, t'))) t) ∧
      S.expVar γ (V 0) (Z 0) (s, τ 0) = γ (τ 0) ∧
      S.expVar γ (V (n - 1)) (Z (n - 1)) (s, τ n) = γ (τ n) ∧
      (∀ k, k + 1 < n → S.expVar γ (V k) (Z k) (s, τ (k + 1)) =
        S.expVar γ (V (k + 1)) (Z (k + 1)) (s, τ (k + 1))) := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hneg
    · exact h
  have hmono : ∀ k ≤ n, τ 0 ≤ τ k ∧ τ k ≤ τ n := by
    have h1 : ∀ k ≤ n, τ 0 ≤ τ k := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hτ k hk)
    have h2 : ∀ j ≤ n, ∀ k ≤ j, τ k ≤ τ j := by
      intro j hj k hkj
      induction j with
      | zero => rw [Nat.le_zero.1 hkj]
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkj) with h | h
        · exact (ih (Nat.le_of_succ_le hj) (Nat.lt_succ_iff.1 h)).trans (hτ j hj)
        · rw [h]
    exact fun k hk => ⟨h1 k hk, h2 n le_rfl k hk⟩
  have hpiece : ∀ k < n, Icc (τ k) (τ (k + 1)) ⊆ Icc (τ 0) (τ n) := fun k hk =>
    Icc_subset_Icc (hmono k hk.le).1 (hmono (k + 1) hk).2
  have hτI : ∀ k ≤ n, τ k ∈ I := fun k hk => hsub ⟨(hmono k hk).1, (hmono k hk).2⟩
  -- the segment is nondegenerate
  have hlen : τ 0 < τ n := by
    by_contra hle
    push Not at hle
    have hall : ∀ k ≤ n, τ k = τ 0 := fun k hk =>
      le_antisymm ((hmono k hk).2.trans hle) (hmono k hk).1
    have : ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk' := Finset.mem_range.1 hk
        simp [indexA, hall k hk'.le, hall (k + 1) hk']
    linarith
  set c₀ : ℝ := (∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1))) / (τ n - τ 0)
  have hc₀ : c₀ < 0 := div_neg_of_neg_of_pos hneg (by linarith)
  set q : ℕ → ℝ → ℝ := fun k => S.indexIntegrandA γ (V k)
  have hqc : ∀ k < n, ∀ t ∈ I, ContinuousAt (q k) t := fun k hk t ht =>
    S.continuousAt_indexIntegrandA hγ (hV k hk) ht
  have hIordc : I.OrdConnected := isPreconnected_iff_ordConnected.1 hγ.2.1
  have hint : ∀ k < n, ∀ x ∈ I, ∀ y ∈ I, IntervalIntegrable (fun r => c₀ - q k r) volume x y :=
    fun k hk x hx y hy => ContinuousOn.intervalIntegrable fun r hr =>
      (continuousAt_const.sub (hqc k hk r (hIordc.uIcc_subset hx hy hr))).continuousWithinAt
  set H : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, ∫ r in τ j..τ (j + 1), (c₀ - q j r)
  set h : ℕ → ℝ → ℝ := fun k t => H k + ∫ r in τ k..t, (c₀ - q k r)
  have hhd : ∀ k < n, ∀ t ∈ I, HasDerivAt (h k) (c₀ - q k t) t := fun k hk t ht => by
    have hc : ContinuousAt (fun r => c₀ - q k r) t := continuousAt_const.sub (hqc k hk t ht)
    have hd := integral_hasDerivAt_right (hint k hk (τ k) (hτI k hk.le) t ht)
      (ContinuousAt.stronglyMeasurableAtFilter (f := fun r => c₀ - q k r) hγ.1 (fun r hr =>
        continuousAt_const.sub (hqc k hk r hr)) t ht) hc
    exact hd.const_add (H k)
  have hhs : ∀ k < n, ∀ t ∈ I, ContDiffAt ℝ 3 (h k) t := fun k hk t ht => by
    have hon : ContDiffOn ℝ 3 (h k) I := by
      rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hγ.1]
      refine ⟨fun r hr => (hhd k hk r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine (ContDiffOn.congr (f := fun r => c₀ - q k r) ?_ fun r hr => (hhd k hk r hr).deriv)
      exact fun r hr => (contDiffAt_const.sub
        (S.contDiffAt_indexIntegrandA hγ (hV k hk) hr)).contDiffWithinAt
    exact hon.contDiffAt (hγ.1.mem_nhds ht)
  set Z : ℕ → ℝ → E := fun k t => (-h k t) • L t
  have hLs := IsParallelAlong.smoothAlong S hγ hL
  have hZs : ∀ k < n, SmoothAlong γ (Z k) I := fun k hk =>
    smoothAlong_smul' hLs fun t ht => (hhs k hk t ht).neg
  have hZq : ∀ k < n, ∀ t ∈ I, q k t + S.gA γ (S.covDA γ (Z k)) (vel γ) t = c₀ := fun k hk t ht => by
    have hcov : S.covDA γ (Z k) t = (-(c₀ - q k t)) • L t := by
      have := S.covDA_smul (φ := fun s => -h k s) (V := L) (hhd k hk t ht).differentiableAt.neg
        ((hLs t ht).differentiableAt (by norm_num))
      rw [show S.covDA γ (Z k) t = S.covDA γ (fun s => -h k s • L s) t from rfl, this, (hL t ht).2,
        smul_zero, add_zero]
      have hd' : HasDerivAt (fun s => -h k s) (-(c₀ - q k t)) t := (hhd k hk t ht).neg
      rw [hd'.deriv]
    have hsym := (S.met (γ t)).symm (S.met_mem_U (γ t))
    have h1 := hLk t ht
    simp only [gA] at h1 ⊢
    rw [hcov, map_smul, smul_apply, hsym, h1]
    simp
  have hH0 : H 0 = 0 := by simp [H]
  have hHn : H n = 0 := by
    simp only [H]
    rw [Finset.sum_congr rfl fun k hk => integral_sub intervalIntegrable_const
      (ContinuousOn.intervalIntegrable fun r hr => (hqc k (Finset.mem_range.1 hk) r
        (hIordc.uIcc_subset (hτI k (Finset.mem_range.1 hk).le) (hτI (k + 1) (Finset.mem_range.1 hk))
          hr)).continuousWithinAt)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun k => τ k)]
    have hne0 : τ n - τ 0 ≠ 0 := sub_ne_zero.2 hlen.ne'
    simp only [q, indexA, c₀]
    field_simp
    ring
  have hhτ : ∀ k, h k (τ k) = H k := fun k => by simp [h]
  have hhτ' : ∀ k, h k (τ (k + 1)) = H (k + 1) := fun k => by
    simp only [h, H, Finset.sum_range_succ]
  -- per-piece negativity and orientation
  have hvar : ∀ k, ∃ δk > 0, k < n → ∀ s ∈ Icc (-δk) δk, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      (s ≠ 0 → S.energyV (S.expVar γ (V k) (Z k)) (s, t) < 0) ∧
      CurveDiffAt (E := E) (fun t => S.expVar γ (V k) (Z k) (s, t)) t ∧
      (S.energyV (S.expVar γ (V k) (Z k)) (s, t) ≤ 0 →
        vel (E := E) (fun t => S.expVar γ (V k) (Z k) (s, t)) t ≠ 0 →
        S.IsFutureVec (S.expVar γ (V k) (Z k) (s, t))
          (vel (fun t => S.expVar γ (V k) (Z k) (s, t)) t)) ∧
      (ContinuousAt (fun t => S.expVar γ (V k) (Z k) (s, t)) t ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (S.expVar γ (V k) (Z k) (s, t))
          (S.expVar γ (V k) (Z k) (s, t'))) t) := by
    intro k
    by_cases hk : k < n
    · have hsubk := (hpiece k hk).trans hsub
      obtain ⟨δ₁, hδ₁, hE⟩ := S.energy_neg_null hγ hsubk (fun t ht => hnull t (hpiece k hk ht))
        (hV k hk) (hZs k hk) (hperp k hk) hc₀ fun t ht => hZq k hk t (hsubk ht)
      obtain ⟨δ₂, hδ₂, hF⟩ := S.expVar_future hγ hsubk (fun t ht => hV k hk t (hsubk ht))
        (fun t ht => hZs k hk t (hsubk ht)) (fun t ht => (hnull t (hpiece k hk ht)).le)
        (fun t ht => hne t (hpiece k hk ht)) (fun t ht => hfut t (hpiece k hk ht))
      obtain ⟨δ₃, hδ₃, hC⟩ := S.expVar_c1 hγ hsubk (fun t ht => hV k hk t (hsubk ht))
        (fun t ht => hZs k hk t (hsubk ht))
      set δm := min δ₁ (min δ₂ δ₃)
      have hm1 : δm ≤ δ₁ := min_le_left _ _
      have hm2 : δm ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : δm ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨δm, lt_min hδ₁ (lt_min hδ₂ hδ₃), fun _ s hs t ht => ?_⟩
      have hs1 : s ∈ Icc (-δ₁) δ₁ := ⟨by linarith [hs.1], hs.2.trans hm1⟩
      have hs2 : s ∈ Icc (-δ₂) δ₂ := ⟨by linarith [hs.1], hs.2.trans hm2⟩
      have hs3 : s ∈ Icc (-δ₃) δ₃ := ⟨by linarith [hs.1], hs.2.trans hm3⟩
      exact ⟨(hE s hs1 t ht).1, (hE s hs1 t ht).2, hF s hs2 t ht, hC s hs3 t ht⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose δ hδ hprop using hvar
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_all (n := n) (f := δ) fun k _ => hδ k
  set s : ℝ := d / 2
  have hs0 : s ≠ 0 := by simp only [s]; positivity
  have hsI : ∀ k < n, s ∈ Icc (-δ k) (δ k) := fun k hk =>
    ⟨by simp only [s]; linarith [hdle k hk], by simp only [s]; linarith [hdle k hk]⟩
  refine ⟨Z, s, hs0, fun k hk t ht => ?_, fun k hk t ht => (hprop k hk s (hsI k hk) t ht).2.2.2,
    ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨hE, hcd, hF, -⟩ := hprop k hk s (hsI k hk) t ht
    have hE' := hE hs0
    have hv : vel (E := E) (fun t => S.expVar γ (V k) (Z k) (s, t)) t ≠ 0 := fun hz => by
      have : S.energyV (S.expVar γ (V k) (Z k)) (s, t) = 0 := by simp [energyV, gA, hz]
      linarith
    exact ⟨hcd, hE', hF hE'.le hv⟩
  · simp only [expVar, Z, hstart, hhτ, hH0, neg_zero, zero_smul, smul_zero, add_zero, S.expS_zero]
  · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have : h (n - 1) (τ n) = 0 := by
      have h1 := hhτ' (n - 1)
      rw [hn1] at h1
      rw [h1, hHn]
    simp only [expVar, Z, hend, this, neg_zero, zero_smul, smul_zero, add_zero, S.expS_zero]
  · simp only [expVar, Z, hjunc k hk, hhτ', hhτ]

/-- **Null non-maximality from a negative piecewise screen index form** (longitudinal
correction): the end points are joined by a piecewise smooth future-directed timelike curve. -/
theorem exists_timelike_pw_null {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {n : ℕ}
    {τ : ℕ → ℝ} (hτ : ∀ k < n, τ k ≤ τ (k + 1)) (hsub : Icc (τ 0) (τ n) ⊆ I)
    (hnull : ∀ t ∈ Icc (τ 0) (τ n), S.gA γ (vel γ) (vel γ) t = 0)
    (hne : ∀ t ∈ Icc (τ 0) (τ n), vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc (τ 0) (τ n), S.IsFutureVec (γ t) (vel γ t)) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) (hLk : ∀ t ∈ I, S.gA γ (vel γ) L t = -1) {V : ℕ → ℝ → E}
    (hV : ∀ k < n, SmoothAlong γ (V k) I)
    (hperp : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.gA γ (S.covDA γ (V k)) (vel γ) t = 0)
    (hjunc : ∀ k, k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1)))
    (hstart : V 0 (τ 0) = 0) (hend : V (n - 1) (τ n) = 0)
    (hneg : ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0) :
    ∃ (Z : ℕ → ℝ → E) (s : ℝ), s ≠ 0 ∧
      (∀ k < n, S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (Z k) (s, t)) (τ k) (τ (k + 1))) ∧
      S.expVar γ (V 0) (Z 0) (s, τ 0) = γ (τ 0) ∧
      S.expVar γ (V (n - 1)) (Z (n - 1)) (s, τ n) = γ (τ n) ∧
      (∀ k, k + 1 < n → S.expVar γ (V k) (Z k) (s, τ (k + 1)) =
        S.expVar γ (V (k + 1)) (Z (k + 1)) (s, τ (k + 1))) := by
  obtain ⟨Z, s, hs, h1, -, h2⟩ := S.exists_timelike_pw_null_c1 hγ hτ hsub hnull hne hfut hL hLk hV
    hperp hjunc hstart hend hneg
  exact ⟨Z, s, hs, h1, h2⟩

/-- **Interior conjugate pair on a null geodesic ⇒ timelike connection.**  Let `γ` be a
future-directed null space-time geodesic, `[a,b] ⊆ I` (any closed segment), and `γ(t₀)`, `γ(t₁)`
conjugate along `γ` with `a ≤ t₀ < t₁ < b`.  Then `γ(a)` and `γ(b)` are joined by a piecewise smooth
future-directed timelike curve (three pieces), i.e. the null segment is not maximal / not
achronal. -/
theorem timelike_of_conjugate_null_c1 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀) (ht₁b : t₁ < b)
    (hconj : S.IsConjugateAlong γ I t₀ t₁) (hnull0 : S.gA γ (vel γ) (vel γ) t₀ = 0)
    (hne0 : vel (E := E) γ t₀ ≠ 0)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ (τ : ℕ → ℝ) (σ : ℕ → ℝ → X), τ 0 = a ∧ τ 3 = b ∧ (∀ k < 3, τ k ≤ τ (k + 1)) ∧
      (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
      (∀ k < 3, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        ContinuousAt (σ k) t ∧ ContDiffAt ℝ 1 (fun t' => chartAt E (σ k t) (σ k t')) t) ∧
      σ 0 (τ 0) = γ a ∧ σ 2 (τ 3) = γ b ∧
      (∀ k, k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) := by
  classical
  obtain ⟨-, ht₀I, ht₁I, ht₀₁, J, hJ, hJ0, hDJ0, hJ1⟩ := hconj
  -- `J ⊥ γ'` and `D_tJ ⊥ γ'` everywhere
  have haff := IsJacobiAlong.affine S hγ hJ ht₀I
  have hC : S.gA γ (vel γ) (S.covDA γ J) t₀ = 0 := by
    have h := (haff t₁ ht₁I).2
    simp only [gA, hJ0, hJ1, map_zero] at h
    have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht₀₁.ne'
    have : S.gA γ (vel γ) (S.covDA γ J) t₀ * (t₁ - t₀) = 0 := by simpa [gA] using h.symm
    exact (mul_eq_zero.1 this).resolve_right hne
  have hperpJ : ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = 0 := fun t ht => (haff t ht).1.trans hC
  -- `D_tJ(t₁) ≠ 0`
  have hDJ1 : S.covDA γ J t₁ ≠ 0 := by
    intro h
    have hz := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJ (IsJacobiAlong.zero S hγ) ht₁I hJ1
      (by rw [h, S.covDA_zero])
    have hev : J =ᶠ[𝓝 t₀] fun _ => (0 : E) := Filter.mem_of_superset (hγ.1.mem_nhds ht₀I) hz
    exact hDJ0 ((S.covDA_congr hev).trans S.covDA_zero)
  -- null facts on the whole interval
  have hnullI : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0 := fun t ht =>
    (hγ.gA_vel_const S ht ht₀I).trans hnull0
  have hneI : ∀ t ∈ I, vel (E := E) γ t ≠ 0 := fun t ht => hγ.vel_ne_zero S ht₀I hne0 ht
  -- `D_tJ(t₁)` is not tangential
  have hnotk : ∀ μ : ℝ, S.covDA γ J t₁ ≠ μ • vel γ t₁ := by
    intro μ hμ
    obtain ⟨hT, hDT⟩ := hγ.jacobi_tangent S t₁
    obtain ⟨hJt, hDt⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, -μ]
      (J := ![J, fun t => (t - t₁) • vel γ t]) (by
        intro j _; fin_cases j
        · exact hJ
        · exact hT)
    have hz := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJt (IsJacobiAlong.zero S hγ) ht₁I
      (by simp [Fin.sum_univ_two, hJ1]) (by
        rw [hDt t₁ ht₁I, S.covDA_zero]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
          hDT t₁ ht₁I, hμ]
        simp)
    have h0 := hz ht₀I
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hJ0,
      zero_add] at h0
    have hμ0 : μ = 0 := by
      have : (-μ * (t₀ - t₁)) • vel (E := E) γ t₀ = 0 := by rw [← smul_smul]; exact h0
      rcases smul_eq_zero.1 this with h | h
      · have ht : t₀ - t₁ ≠ 0 := sub_ne_zero.2 ht₀₁.ne
        rcases mul_eq_zero.1 h with h' | h'
        · linarith
        · exact absurd h' ht
      · exact absurd h (hneI t₀ ht₀I)
    exact hDJ1 (by rw [hμ, hμ0, zero_smul])
  -- `α = g(D_tJ(t₁), D_tJ(t₁)) > 0` (screen positivity)
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁
  have hαpos : 0 < α := by
    have hU := S.met_mem_U (γ t₁)
    have hL := (S.met (γ t₁)).lorentz _ hU
    have hk := hnullI t₁ ht₁I
    have hp := hperpJ t₁ ht₁I
    simp only [gA] at hk hp
    exact hL.pos_of_perp_null_not_mem hk (hneI t₁ ht₁I) hp hnotk
  -- the parallel field `P` with `P(t₁) = −D_tJ(t₁)`
  obtain ⟨P, hP, hP1⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  have hPperp : ∀ t ∈ I, S.gA γ (vel γ) P t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ (hγ.parallel_vel S) hP ht ht₁I]
    have h := hperpJ t₁ ht₁I
    simp only [gA] at h ⊢
    rw [hP1, map_neg, h, neg_zero]
  -- the cut-off `φ` and the corrector `W = φ P`
  set φ : ℝ → ℝ := fun t => (t - t₀) * (b - t) / ((t₁ - t₀) * (b - t₁))
  have hφs : ContDiff ℝ 3 φ := by fun_prop
  have hden : (t₁ - t₀) * (b - t₁) ≠ 0 := mul_ne_zero (sub_ne_zero.2 ht₀₁.ne') (sub_ne_zero.2 ht₁b.ne')
  have hφ0 : φ t₀ = 0 := by simp [φ]
  have hφ1 : φ t₁ = 1 := by simp only [φ]; exact div_self hden
  have hφb : φ b = 0 := by simp [φ]
  set W : ℝ → E := fun s => φ s • P s
  have hJs := IsJacobiAlong.smoothAlong S hγ hJ
  have hPs := IsParallelAlong.smoothAlong S hγ hP
  have hWs : SmoothAlong γ W I := smoothAlong_smul hPs hφs
  have hdiff : ∀ {V : ℝ → E}, SmoothAlong γ V I → ∀ t ∈ I,
      DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t := fun hV t ht =>
    (hV t ht).differentiableAt (by norm_num)
  have hcovW : ∀ t ∈ I, S.covDA γ W t = deriv φ t • P t := fun t ht => by
    rw [S.covDA_smul (hφs.differentiable (by norm_num) t) (hdiff hPs t ht), (hP t ht).2, smul_zero,
      add_zero]
  -- index computations
  have hItg : ∀ {V : ℝ → E}, SmoothAlong γ V I → ∀ {α' β' : ℝ}, Icc α' β' ⊆ I → α' ≤ β' →
      IntervalIntegrable (S.indexIntegrandA γ V) volume α' β' := fun hV α' β' hs hle =>
    ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexIntegrandA hγ hV
      (hs (by rwa [uIcc_of_le hle] at ht))).continuousWithinAt
  have hBtg : ∀ {α' β' : ℝ}, Icc α' β' ⊆ I → α' ≤ β' →
      IntervalIntegrable (S.indexBilinA γ J W) volume α' β' := fun hs hle =>
    ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexBilinA hγ hJs hWs
      (hs (by rwa [uIcc_of_le hle] at ht))).continuousWithinAt
  have hsub01 : Icc t₀ t₁ ⊆ I := (Icc_subset_Icc hat₀ ht₁b.le).trans hsub
  have hsub1b : Icc t₁ b ⊆ I := (Icc_subset_Icc (hat₀.trans ht₀₁.le) le_rfl).trans hsub
  have hIBP : ∀ {V : ℝ → E}, SmoothAlong γ V I →
      ∫ t in t₀..t₁, S.indexBilinA γ J V t =
        S.gA γ (S.covDA γ J) V t₁ - S.gA γ (S.covDA γ J) V t₀ := fun hV => by
    refine integral_eq_sub_of_hasDerivAt (fun t ht => S.hasDerivAt_jacobi_pair hγ hJ
      (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)) (hdiff hV t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht))))
      ?_
    exact ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexBilinA hγ hJs hV
      (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht))).continuousWithinAt
  have hIJ : S.indexA γ J t₀ t₁ = 0 := by
    have := hIBP hJs
    simp only [indexA, show S.indexIntegrandA γ J = S.indexBilinA γ J J from rfl, this, gA, hJ0, hJ1,
      map_zero, sub_zero]
  have hIJW : ∫ t in t₀..t₁, S.indexBilinA γ J W t = -α := by
    rw [hIBP hWs]
    simp only [gA, W, hφ0, hφ1, zero_smul, one_smul, map_zero, sub_zero, hP1, map_neg]
    rfl
  set β := S.indexA γ W t₀ t₁ + S.indexA γ W t₁ b
  set ε : ℝ := α / (|β| + 1)
  have hεpos : 0 < ε := div_pos hαpos (by positivity)
  -- the three pieces
  set τ : ℕ → ℝ := fun k => if k = 0 then a else if k = 1 then t₀ else if k = 2 then t₁ else b
  set V : ℕ → ℝ → E := fun k => if k = 0 then (fun _ => 0) else if k = 1 then
    (fun s => J s + ε • W s) else (fun s => ε • W s)
  have hτ0 : τ 0 = a := rfl
  have hτ1 : τ 1 = t₀ := rfl
  have hτ2 : τ 2 = t₁ := rfl
  have hτ3 : τ 3 = b := rfl
  have hV0 : V 0 = fun _ => 0 := rfl
  have hV1 : V 1 = fun s => J s + ε • W s := rfl
  have hV2 : V 2 = fun s => ε • W s := rfl
  have hVs : ∀ k < 3, SmoothAlong γ (V k) I := by
    intro k hk
    interval_cases k
    · rw [hV0]; exact smoothAlong_zero
    · rw [hV1]; exact smoothAlong_add hJs (smoothAlong_smul hWs contDiff_const)
    · rw [hV2]; exact smoothAlong_smul hWs contDiff_const
  have hpieces : ∀ k < 3, Icc (τ k) (τ (k + 1)) ⊆ Icc a b := by
    intro k hk
    interval_cases k
    · show Icc a t₀ ⊆ Icc a b; exact Icc_subset_Icc le_rfl (ht₀₁.le.trans ht₁b.le)
    · show Icc t₀ t₁ ⊆ Icc a b; exact Icc_subset_Icc hat₀ ht₁b.le
    · show Icc t₁ b ⊆ Icc a b; exact Icc_subset_Icc (hat₀.trans ht₀₁.le) le_rfl
  have hcovV : ∀ k < 3, ∀ t ∈ I, S.gA γ (S.covDA γ (V k)) (vel γ) t = 0 := by
    intro k hk t ht
    have hsym := (S.met (γ t)).symm (S.met_mem_U (γ t))
    have hW1 : S.gA γ (S.covDA γ W) (vel γ) t = 0 := by
      rw [show S.gA γ (S.covDA γ W) (vel γ) t = (S.met (γ t)).g _ (S.covDA γ W t) (vel γ t) from rfl,
        hcovW t ht, map_smul, smul_apply, hsym]
      have := hPperp t ht; simp only [gA] at this; rw [this, smul_zero]
    have hsW : ∀ c : ℝ, S.covDA γ (fun s => c • W s) t = c • S.covDA γ W t := fun c => by
      have := S.covDA_smul (φ := fun _ => c) (differentiableAt_const c) (hdiff hWs t ht)
      simpa using this
    interval_cases k
    · show (S.met (γ t)).g _ (S.covDA γ (V 0) t) (vel γ t) = 0
      rw [hV0, S.covDA_zero]; simp
    · show (S.met (γ t)).g _ (S.covDA γ (V 1) t) (vel γ t) = 0
      rw [hV1, S.covDA_add (hdiff hJs t ht) ?_, hsW, map_add, map_smul, add_apply, smul_apply]
      · simp only [gA] at hW1 ⊢
        rw [hW1, smul_zero, add_zero, hsym]
        have := hperpJ t ht; simp only [gA] at this; exact this
      · have h : rep (chartAt E (γ t)) γ (fun s => ε • W s) = fun s => ε • rep (chartAt E (γ t)) γ W s :=
          funext fun s => by simp [rep]
        rw [h]; exact (hdiff hWs t ht).const_smul ε
    · show (S.met (γ t)).g _ (S.covDA γ (V 2) t) (vel γ t) = 0
      rw [hV2, hsW, map_smul, smul_apply]
      simp only [gA] at hW1 ⊢; rw [hW1, smul_zero]
  -- the index of the broken field
  have hq0 : ∀ t, S.indexIntegrandA γ (fun _ => (0 : E)) t = 0 := fun t => by
    simp only [indexIntegrandA, gA, S.covDA_zero, riemA, map_zero, sub_self]
  have hI0 : S.indexA γ (fun _ => (0 : E)) a t₀ = 0 := by simp [indexA, hq0]
  have hI1 : S.indexA γ (V 1) t₀ t₁ = -(2 * ε * α) + ε ^ 2 * S.indexA γ W t₀ t₁ := by
    rw [hV1]
    simp only [indexA]
    rw [integral_congr (g := fun t => S.indexIntegrandA γ J t + 2 * ε * S.indexBilinA γ J W t +
        ε ^ 2 * S.indexIntegrandA γ W t) fun t ht => S.indexIntegrandA_add_smul ε
        (hdiff hJs t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)))
        (hdiff hWs t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)))]
    rw [integral_add ((hItg hJs hsub01 ht₀₁.le).add ((hBtg hsub01 ht₀₁.le).const_mul _))
      ((hItg hWs hsub01 ht₀₁.le).const_mul _), integral_add (hItg hJs hsub01 ht₀₁.le)
      ((hBtg hsub01 ht₀₁.le).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hIJW]
    have := hIJ; simp only [indexA] at this; rw [this]
    ring
  have hI2 : S.indexA γ (V 2) t₁ b = ε ^ 2 * S.indexA γ W t₁ b := by
    rw [hV2]
    simp only [indexA]
    rw [integral_congr (g := fun t => ε ^ 2 * S.indexIntegrandA γ W t) fun t ht =>
      S.indexIntegrandA_smul ε (hdiff hWs t (hsub1b (by rwa [uIcc_of_le ht₁b.le] at ht)))]
    rw [intervalIntegral.integral_const_mul]
  have hsum : ∑ k ∈ Finset.range 3, S.indexA γ (V k) (τ k) (τ (k + 1)) =
      -(2 * ε * α) + ε ^ 2 * β := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    show S.indexA γ (V 0) a t₀ + S.indexA γ (V 1) t₀ t₁ + S.indexA γ (V 2) t₁ b = _
    rw [hV0, hI0, hI1, hI2]
    simp only [β]; ring
  have hneg : ∑ k ∈ Finset.range 3, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0 := by
    rw [hsum]
    have hβ : ε ^ 2 * β ≤ ε ^ 2 * |β| := mul_le_mul_of_nonneg_left (le_abs_self β) (by positivity)
    have hε2 : ε * |β| < α := by
      simp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg β]
    nlinarith
  -- apply the piecewise second-variation theorem
  have hτmono : ∀ k < 3, τ k ≤ τ (k + 1) := by
    intro k hk
    interval_cases k
    · exact hat₀
    · exact ht₀₁.le
    · exact ht₁b.le
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨Lf, ef, hNF⟩ := S.exists_nullFrameAlong (d := 2) hγ hdim ht₀I hnull0 hne0
  obtain ⟨Z, s, hs0, hfutk, hc1k, hstart, hend, hjunck⟩ := S.exists_timelike_pw_null_c1 hγ (n := 3)
    (τ := τ) hτmono hsub (fun t ht => hnullI t (hsub ht)) (fun t ht => hneI t (hsub ht))
    (fun t ht => hfut t ht) hNF.parallel_l (fun t ht => hNF.cross t ht) (V := V) hVs
    (fun k hk t ht => hcovV k hk t (hsub (hpieces k hk ht)))
    (fun k hk => by
      have hk2 : k < 2 := by omega
      interval_cases k
      · show (0 : E) = J t₀ + ε • (φ t₀ • P t₀); rw [hJ0, hφ0]; simp
      · show J t₁ + ε • (φ t₁ • P t₁) = ε • (φ t₁ • P t₁); rw [hJ1, zero_add])
    rfl (by show ε • (φ b • P b) = 0; rw [hφb]; simp) hneg
  exact ⟨τ, fun k t => S.expVar γ (V k) (Z k) (s, t), hτ0, hτ3, hτmono, hfutk, hc1k, hstart, hend,
    hjunck⟩

/-- **Interior conjugate pair on a null geodesic ⇒ timelike connection.**  Let `γ` be a
future-directed null space-time geodesic, `[a,b] ⊆ I` (any closed segment), and `γ(t₀)`, `γ(t₁)`
conjugate along `γ` with `a ≤ t₀ < t₁ < b`.  Then `γ(a)` and `γ(b)` are joined by a piecewise smooth
future-directed timelike curve (three pieces), i.e. the null segment is not maximal / not
achronal. -/
theorem timelike_of_conjugate_null {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀) (ht₁b : t₁ < b)
    (hconj : S.IsConjugateAlong γ I t₀ t₁) (hnull0 : S.gA γ (vel γ) (vel γ) t₀ = 0)
    (hne0 : vel (E := E) γ t₀ ≠ 0)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ (τ : ℕ → ℝ) (σ : ℕ → ℝ → X), τ 0 = a ∧ τ 3 = b ∧ (∀ k < 3, τ k ≤ τ (k + 1)) ∧
      (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
      σ 0 (τ 0) = γ a ∧ σ 2 (τ 3) = γ b ∧
      (∀ k, k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) := by
  obtain ⟨τ, σ, h0, h3, hm, hf, -, hs, he, hj⟩ :=
    S.timelike_of_conjugate_null_c1 hγ hsub hat₀ ht₁b hconj hnull0 hne0 hfut
  exact ⟨τ, σ, h0, h3, hm, hf, hs, he, hj⟩

end LorentzSpacetime

end SingularityLab.Geometry
