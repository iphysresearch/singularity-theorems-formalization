import SingularityLab.Geometry.ExpMap
import SingularityLab.Analysis.ParamIntegral

/-!
# SG-02 closeout 4d: first and second variation of energy and length on a space-time

For the exponential variation `c = expVar γ V Z` of a space-time geodesic `γ` (no chart condition on
`[a,b]`):

* `energyV_derivs` (pointwise, intrinsic): with `E(s,t) = g(∂_tc, ∂_tc)`,
  `∂_sE(0,t) = 2 g(D_tV, γ')`, `∂_s²E(0,t) = 2( g(D_tV,D_tV) − g(R(V,γ')γ',V) + g(D_tZ, γ') )`;
* `properTime`: the Lorentzian arc length (proper time) `∫ √(−g(σ',σ'))`;
* `length_variation` (**first and second variation of proper time**): for a unit timelike geodesic
  and `V ⊥ γ'`, `L(s) = properTime (c(s,·)) a b` satisfies `L'(0) = 0` and
  `L''(0) = −(I(V,V) + [g(Z,γ')]_a^b)`; with fixed endpoints (`V = Z = 0` at `a`, `b`)
  `L''(0) = −I(V,V)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem LorentzMetric.indexIntegrandGeom_congr {M : LorentzMetric E} {γ₁ γ₂ V₁ V₂ : ℝ → E}
    {t : ℝ} (hγ : γ₁ =ᶠ[𝓝 t] γ₂) (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.indexIntegrandGeom γ₁ V₁ t = M.indexIntegrandGeom γ₂ V₂ t := by
  simp only [LorentzMetric.indexIntegrandGeom, LorentzMetric.covD_congr hγ hV, hγ.self_of_nhds,
    hV.self_of_nhds, hγ.deriv_eq]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

section chartFamily

variable {c : ℝ × ℝ → X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  {O : Set (ℝ × ℝ)} {Fe : ℝ × ℝ → E}
  (hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q) (hvar : (S.metric e he).IsVariation Fe O)
include hmem hvar

/-- The `t`-curves of a family with a chart representative are differentiable curves. -/
theorem curve_of_chart {q : ℝ × ℝ} (hq : q ∈ O) :
    CurveDiffAt (E := E) (fun t => c (q.1, t)) q.2 ∧
      deriv (fun t => e (c (q.1, t))) q.2 = fderiv ℝ Fe q (0, 1) := by
  obtain ⟨s, t⟩ := q
  have hev : (fun τ => e (c (s, τ))) =ᶠ[𝓝 t] fun τ => Fe (s, τ) :=
    (hvar.eventually_mem_snd hq).mono fun τ hτ => (hmem _ hτ).2
  have hd : HasDerivAt (fun τ => Fe (s, τ)) (fderiv ℝ Fe (s, t) (0, 1)) t :=
    hasDerivAt_slice_snd (hvar.differentiableAt hq)
  have hFt : Fe (s, t) ∈ e.target := by
    have := hvar.mem_U _ hq; rwa [S.domain] at this
  have hcont : ContinuousAt (fun τ => c (s, τ)) t := by
    have h1 : ContinuousAt (fun τ => e.symm (Fe (s, τ))) t :=
      ContinuousAt.comp (g := e.symm) (f := fun τ => Fe (s, τ)) (x := t)
        (e.continuousAt_symm hFt) hd.continuousAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hvar.eventually_mem_snd hq] with τ hτ
    rw [← (hmem _ hτ).2, e.left_inv (hmem _ hτ).1]
  refine ⟨curveDiffAt_of_chart hcont he (hmem _ hq).1
    ((hd.congr_of_eventuallyEq hev).differentiableAt), ?_⟩
  rw [hev.deriv_eq, hd.deriv]

/-- **Energy in a chart.** -/
theorem energyV_chart {q : ℝ × ℝ} (hq : q ∈ O) :
    S.energyV c q = (S.metric e he).g (Fe q) (fderiv ℝ Fe q (0, 1)) (fderiv ℝ Fe q (0, 1)) := by
  obtain ⟨hcd, hder⟩ := S.curve_of_chart he hmem hvar hq
  have h1 := S.gA_chart (γ := fun t => c (q.1, t)) (V := vel fun t => c (q.1, t))
    (W := vel fun t => c (q.1, t)) he (hmem q hq).1
  rw [← deriv_chart hcd he (hmem q hq).1, hder, (hmem q hq).2] at h1
  exact h1

theorem contDiffAt_energyV {q : ℝ × ℝ} (hq : q ∈ O) : ContDiffAt ℝ 2 (S.energyV c) q := by
  have hev : S.energyV c =ᶠ[𝓝 q] fun q => (S.metric e he).g (Fe q) (fderiv ℝ Fe q (0, 1))
      (fderiv ℝ Fe q (0, 1)) :=
    Filter.mem_of_superset (hvar.isOpen.mem_nhds hq) fun q hq => S.energyV_chart he hmem hvar hq
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hF := hvar.contDiffAt q hq
  have hU := hvar.mem_U q hq
  have hg : ContDiffAt ℝ 2 (fun q => (S.metric e he).g (Fe q)) q :=
    (((S.metric e he).contDiffAt_g hU).of_le (WithTop.coe_le_coe.2 le_top)).comp q
      (hF.of_le (by norm_num))
  have hD : ContDiffAt ℝ 2 (fun q => fderiv ℝ Fe q (0, 1)) q :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact (hg.clm_apply hD).clm_apply hD

end chartFamily

/-- **First and second variation of energy for the exponential variation (pointwise, intrinsic).**
Near every `(0,t₁)`, `t₁ ∈ I`, the energy of the `t`-curves of `expVar γ V Z` is `C²`, and at
`(0,t)`: `∂_sE = 2 g(D_tV,γ')`, `∂_s²E = 2(q(V) + g(D_tZ,γ'))` with
`q(V) = g(D_tV,D_tV) − g(R(V,γ')γ',V)`. -/
theorem energyV_derivs {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V Z : ℝ → E}
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) (hV : ContDiffAt ℝ 3 (rep (chartAt E (γ t₁)) γ V) t₁)
    (hZ : ContDiffAt ℝ 3 (rep (chartAt E (γ t₁)) γ Z) t₁) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧ (∀ q ∈ O, q.2 ∈ I) ∧
      (∀ q ∈ O, ContDiffAt ℝ 2 (S.energyV (S.expVar γ V Z)) q) ∧
      (∀ q ∈ O, CurveDiffAt (E := E) (fun t => S.expVar γ V Z (q.1, t)) q.2) ∧
      ∀ t, ((0 : ℝ), t) ∈ O →
        HasDerivAt (fun s => S.energyV (S.expVar γ V Z) (s, t))
          (2 * S.gA γ (S.covDA γ V) (vel γ) t) 0 ∧
        HasDerivAt (fun s => deriv (fun s' => S.energyV (S.expVar γ V Z) (s', t)) s)
          (2 * (S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t)) 0 := by
  set e := chartAt E (γ t₁)
  have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
  obtain ⟨O, hOo, hOmem, hOI, hvar, hbase⟩ := S.expVar_local hγ ht₁ hV hZ
  set Fe := (S.metric e he).expVarC (fun t => e (γ t)) (rep e γ V) (rep e γ Z)
  have hmem : ∀ q ∈ O, S.expVar γ V Z q ∈ e.source ∧ e (S.expVar γ V Z q) = Fe q :=
    fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
  refine ⟨O, hOo, hOmem, fun q hq => (hOI q hq).1, fun q hq => S.contDiffAt_energyV he hmem hvar hq,
    fun q hq => (S.curve_of_chart he hmem hvar hq).1, fun t ht => ?_⟩
  obtain ⟨hF0, hFV, hFZ⟩ := hbase t ht
  have htI : t ∈ I := (hOI _ ht).1
  have hte : γ t ∈ e.source := (hOI _ ht).2.1
  have hγd := hγ.curveDiffAt S htI
  -- germs along the base slice
  have hevO := hvar.eventually_mem_snd ht
  have hbase_ev : (fun τ => Fe (0, τ)) =ᶠ[𝓝 t] fun τ => e (γ τ) :=
    hevO.mono fun τ hτ => (hbase τ hτ).1
  have hV_ev : (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) =ᶠ[𝓝 t] rep e γ V :=
    hevO.mono fun τ hτ => (hbase τ hτ).2.1
  have hZ_ev : LorentzMetric.IsVariation.acc Fe (S.metric e he) =ᶠ[𝓝 t] rep e γ Z :=
    hevO.mono fun τ hτ => (hbase τ hτ).2.2
  have hT : fderiv ℝ Fe (0, t) (0, 1) = rep e γ (vel γ) t := by
    rw [← hvar.deriv_snd ht, hbase_ev.deriv_eq, deriv_chart hγd he hte]
  -- the slice `s ↦ E(s,t)` agrees with its chart expression
  have hEev : (fun s => S.energyV (S.expVar γ V Z) (s, t)) =ᶠ[𝓝 0]
      fun s => (S.metric e he).g (Fe (s, t)) (fderiv ℝ Fe (s, t) (0, 1)) (fderiv ℝ Fe (s, t) (0, 1)) :=
    (hvar.eventually_mem_fst ht).mono fun s hs => S.energyV_chart he hmem hvar hs
  -- differentiability of the representatives at `t`
  have hVd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t := by
    have h1 : DifferentiableAt ℝ (rep e γ V) t := by
      have := hvar.differentiableAt_fderiv ht
      have h2 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ Fe r (1, 0)) (s := 0) (t := t)
        (differentiableAt_fderiv_apply this _)
      exact (h2.differentiableAt).congr_of_eventuallyEq hV_ev.symm
    exact differentiableAt_rep hγd he (chart_mem_atlas E (γ t)) hte (mem_chart_source E (γ t)) h1
  have hZd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ Z) t := by
    have h1 : DifferentiableAt ℝ (rep e γ Z) t := by
      have hF3 := hvar.contDiffAt _ ht
      have hd2 := hvar.differentiableAt_fderiv2 ht
      have ha : DifferentiableAt ℝ (LorentzMetric.IsVariation.acc Fe (S.metric e he)) t := by
        unfold LorentzMetric.IsVariation.acc
        have h11 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ (fderiv ℝ Fe) r (1, 0) (1, 0))
          (s := 0) (t := t) (differentiableAt_fderiv_fderiv_apply hd2 _ _)
        have hF0' : DifferentiableAt ℝ (fun τ => Fe (0, τ)) t :=
          (hasDerivAt_slice_snd (hvar.differentiableAt ht)).differentiableAt
        have hΓ : DifferentiableAt ℝ (fun τ => (S.metric e he).Γ (Fe (0, τ))) t :=
          DifferentiableAt.comp (g := (S.metric e he).Γ) (f := fun τ => Fe (0, τ)) t
            ((S.metric e he).differentiableAt_Γ (hvar.mem_U _ ht)) hF0'
        have hV1 := (hasDerivAt_slice_snd (G := fun r => fderiv ℝ Fe r (1, 0)) (s := 0) (t := t)
          (differentiableAt_fderiv_apply (hvar.differentiableAt_fderiv ht) _)).differentiableAt
        exact h11.differentiableAt.add ((hΓ.clm_apply hV1).clm_apply hV1)
      exact ha.congr_of_eventuallyEq hZ_ev.symm
    exact differentiableAt_rep hγd he (chart_mem_atlas E (γ t)) hte (mem_chart_source E (γ t)) h1
  have hcovV : (S.metric e he).covD (fun τ => Fe (0, τ)) (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) t =
      rep e γ (S.covDA γ V) t := by
    rw [LorentzMetric.covD_congr hbase_ev hV_ev, S.rep_covDA hγd hVd he hte]
  have hcovZ : (S.metric e he).covD (fun τ => Fe (0, τ))
      (LorentzMetric.IsVariation.acc Fe (S.metric e he)) t = rep e γ (S.covDA γ Z) t := by
    rw [LorentzMetric.covD_congr hbase_ev hZ_ev, S.rep_covDA hγd hZd he hte]
  have hF0t : Fe (0, t) = e (γ t) := hF0
  constructor
  · -- first variation
    have h1 := (hvar.hasDerivAt_energy ht).congr_of_eventuallyEq hEev
    rw [← hvar.covDs_N ht, hvar.covDs_eq_covDt ht, hcovV, hT, hF0t, ← S.gA_chart he hte] at h1
    exact h1
  · -- second variation
    have hderiv_ev : (fun s => deriv (fun s' => S.energyV (S.expVar γ V Z) (s', t)) s) =ᶠ[𝓝 0]
        fun σ => 2 * (S.metric e he).g (Fe (σ, t)) (fderiv ℝ (fderiv ℝ Fe) (σ, t) (1, 0) (0, 1) +
          (S.metric e he).Γ (Fe (σ, t)) (fderiv ℝ Fe (σ, t) (1, 0)) (fderiv ℝ Fe (σ, t) (0, 1)))
          (fderiv ℝ Fe (σ, t) (0, 1)) := by
      have h2 := hEev.eventuallyEq_nhds
      filter_upwards [h2, hvar.eventually_mem_fst ht] with σ hσ hσO
      rw [hσ.deriv_eq]
      exact (hvar.hasDerivAt_energy hσO).deriv
    have h2 := (hvar.hasDerivAt_energy_deriv ht).congr_of_eventuallyEq hderiv_ev
    have hidx : (S.metric e he).indexIntegrandGeom (fun τ => Fe (0, τ))
        (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) t = S.indexIntegrandA γ V t := by
      obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 htI (hγ.continuousAt S htI) hte
      have hL : ChartPiece γ I e (Ioo (t - ε) (t + ε)) :=
        ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨t, by constructor <;> linarith⟩, hsub, hse⟩
      rw [LorentzMetric.indexIntegrandGeom_congr hbase_ev hV_ev,
        S.indexIntegrandA_chart he hγ hL ⟨by linarith, by linarith⟩ hVd]
    rw [hidx, hcovZ, hT, hF0t, ← S.gA_chart he hte] at h2
    exact h2

/-! ### Proper time and its variations -/

/-- **Lorentzian arc length (proper time)** of a curve on `[a,b]`. -/
noncomputable def properTime (σ : ℝ → X) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))

theorem expS_zero (p : X) : S.expS p 0 = p := by
  have hc := chart_mem_atlas E p
  have hp := mem_chart_source E p
  have hdom := (LorentzMetric.flowDom_one_zero (M := S.metric _ hc) (x := chartAt E p p)
    (by rw [S.domain]; exact (chartAt E p).map_source hp)).1
  have h0 : trD (chartAt E p) (chartAt E p) p (0 : E) = 0 := map_zero _
  rw [← h0] at hdom
  obtain ⟨-, h1, h2⟩ := S.expS_chart hc hp hdom
  rw [h0, LorentzMetric.expC_zero (by rw [S.domain]; exact (chartAt E p).map_source hp)] at h2
  exact (chartAt E p).injOn h1 hp h2

theorem expVar_slice_zero (γ : ℝ → X) (V Z : ℝ → E) :
    (fun t => S.expVar γ V Z (0, t)) = γ := by
  funext t; simp [expVar, S.expS_zero]

/-- A uniform parameter interval from an open set containing `{0} × [a,b]` (tube lemma). -/
theorem exists_delta_of_open {N : Set (ℝ × ℝ)} (hN : IsOpen N) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ N) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, (s, t) ∈ N := by
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    isCompact_Icc hN (by rintro ⟨s, t⟩ ⟨hs, ht⟩; rw [mem_singleton_iff] at hs; subst hs; exact h t ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨δ / 2, by linarith, fun s hs t ht => huv ⟨hball ?_, hv ht⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- Derivatives of `√(−E)` from those of `E` (at a point where `E = −1`, `E' = 0`). -/
theorem sqrt_neg_derivs {E₀ E₀' : ℝ → ℝ} {e2 : ℝ}
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt E₀ (E₀' s) s) (h0 : E₀ 0 = -1) (h1 : E₀' 0 = 0)
    (h2 : HasDerivAt E₀' e2 0) :
    HasDerivAt (fun s => Real.sqrt (-E₀ s)) 0 0 ∧
      HasDerivAt (fun s => deriv (fun s' => Real.sqrt (-E₀ s')) s) (-e2 / 2) 0 := by
  have hneg : ∀ᶠ s in 𝓝 (0 : ℝ), E₀ s < 0 := by
    have hc : ContinuousAt E₀ 0 := hd.self_of_nhds.continuousAt
    exact hc.eventually (gt_mem_nhds (by rw [h0]; norm_num))
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Real.sqrt (-E₀ s))
      (-E₀' s / (2 * Real.sqrt (-E₀ s))) s := by
    filter_upwards [hd, hneg] with s hs hs'
    exact hs.neg.sqrt (by intro h; simp only [Pi.neg_apply] at h; linarith)
  refine ⟨?_, ?_⟩
  · have := hloc.self_of_nhds
    simpa [h1] using this
  · have hev : (fun s => deriv (fun s' => Real.sqrt (-E₀ s')) s) =ᶠ[𝓝 0]
        fun s => -E₀' s / (2 * Real.sqrt (-E₀ s)) := hloc.mono fun s hs => hs.deriv
    have hN : HasDerivAt (fun s => -E₀' s) (-e2) 0 := h2.neg
    have hD : HasDerivAt (fun s => 2 * Real.sqrt (-E₀ s)) (2 * 0) 0 := by
      have := (hloc.self_of_nhds).const_mul 2
      simpa [h1] using this
    have hq := hN.div hD (by rw [h0]; norm_num)
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [h0, h1]
    ring

/-- **First and second variation of proper time** for the exponential variation of a unit timelike
space-time geodesic, on an arbitrary closed segment `[a,b] ⊆ I`. -/
theorem length_variation {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    {V Z : ℝ → E} (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ V) t)
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ Z) t)
    (hperp : ∀ t ∈ Icc a b, S.gA γ (S.covDA γ V) (vel γ) t = 0) :
    ∃ δ > 0, (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
        S.energyV (S.expVar γ V Z) (s, t) < 0 ∧
        CurveDiffAt (E := E) (fun t => S.expVar γ V Z (s, t)) t) ∧
      ∃ L₁ : ℝ → ℝ,
        (∀ s ∈ Ioo (-δ) δ,
          HasDerivAt (fun s => S.properTime (fun t => S.expVar γ V Z (s, t)) a b) (L₁ s) s) ∧
        L₁ 0 = 0 ∧
        HasDerivAt L₁ (-∫ t in a..b, (S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t)) 0 := by
  classical
  set c := S.expVar γ V Z
  -- local data at every `t₁ ∈ [a,b]`
  have hloc := fun t₁ (ht₁ : t₁ ∈ Icc a b) => S.energyV_derivs hγ (hsub ht₁) (hV t₁ ht₁) (hZ t₁ ht₁)
  choose O hOo hOmem hOI hOC hOcurve hOder using hloc
  set N : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), O t₁ h
  have hNo : IsOpen N := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hOo t₁ h
  have hNC : ∀ q ∈ N, ContDiffAt ℝ 2 (S.energyV c) q ∧ CurveDiffAt (E := E) (fun t => c (q.1, t)) q.2 := by
    intro q hq
    simp only [N, mem_iUnion] at hq
    obtain ⟨t₁, h, hq⟩ := hq
    exact ⟨hOC t₁ h q hq, hOcurve t₁ h q hq⟩
  have hE0 : ∀ t ∈ Icc a b, S.energyV c (0, t) = -1 := fun t ht => by
    simp only [energyV, c, S.expVar_slice_zero]; exact hunit t ht
  -- the energy is negative near `{0} × [a,b]`
  set N' : Set (ℝ × ℝ) := N ∩ S.energyV c ⁻¹' Iio 0
  have hN'o : IsOpen N' :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => (hNC q hq).1.continuousAt.continuousWithinAt)
      hNo isOpen_Iio
  have hN'0 : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ N' := fun t ht =>
    ⟨mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hOmem t ht⟩⟩, by
      show S.energyV c (0, t) < 0; rw [hE0 t ht]; norm_num⟩
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o hN'0
  refine ⟨δ, hδ, fun s hs t ht => ⟨(hδN s hs t ht).2, (hNC _ (hδN s hs t ht).1).2⟩, ?_⟩
  -- the integrand and its parameter derivatives
  set f : ℝ × ℝ → ℝ := fun q => Real.sqrt (-S.energyV c q)
  have hf : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 2 f (s, t) := fun s hs t ht => by
    have h := hδN s hs t ht
    exact (hNC _ h.1).1.neg.sqrt (by have := h.2; simp only [mem_preimage, mem_Iio] at this; linarith)
  have hf1 : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (s, t) := fun s hs t ht =>
    (hf s hs t ht).of_le (by norm_num)
  set g : ℝ × ℝ → ℝ := fun q => fderiv ℝ f q (1, 0)
  have hg1 : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g (s, t) := fun s hs t ht =>
    ((hf s hs t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun s => S.properTime (fun t => c (s, t)) a b)
      (∫ t in a..b, g (s, t)) s := fun s hs =>
    hasDerivAt_integral_param hab hf1 hs
  have hL₁ : HasDerivAt (fun s => ∫ t in a..b, g (s, t)) (∫ t in a..b, fderiv ℝ g (0, t) (1, 0)) 0 :=
    hasDerivAt_integral_param hab hg1 ⟨by linarith, by linarith⟩
  -- pointwise values at `s = 0`
  have h0I : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hpt : ∀ t ∈ Icc a b, g (0, t) = 0 ∧
      fderiv ℝ g (0, t) (1, 0) = -(S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t) := by
    intro t ht
    obtain ⟨hD1, hD2⟩ := hOder t ht t (hOmem t ht)
    have h0N : ((0 : ℝ), t) ∈ N := mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hOmem t ht⟩⟩
    have hEd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => S.energyV c (s, t))
        (deriv (fun s' => S.energyV c (s', t)) s) s := by
      have hev := (hNC _ h0N).1.eventually (by simp)
      have hsl : Tendsto (fun s : ℝ => (s, t)) (𝓝 0) (𝓝 ((0 : ℝ), t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hsl.eventually hev] with s hs
      exact (hasDerivAt_slice_fst (hs.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
    have hE1 : deriv (fun s' => S.energyV c (s', t)) 0 = 0 := by
      rw [hD1.deriv, hperp t ht, mul_zero]
    obtain ⟨hs1, hs2⟩ := sqrt_neg_derivs hEd (hE0 t ht) hE1 hD2
    have hgs : ∀ s ∈ Icc (-δ) δ, g (s, t) = deriv (fun s' => f (s', t)) s := fun s hs =>
      (hasDerivAt_slice_fst ((hf1 s hs t ht).differentiableAt one_ne_zero)).deriv.symm
    refine ⟨by rw [hgs 0 h0I]; exact hs1.deriv, ?_⟩
    have h3 : fderiv ℝ g (0, t) (1, 0) = deriv (fun s => g (s, t)) 0 :=
      (hasDerivAt_slice_fst ((hg1 0 h0I t ht).differentiableAt one_ne_zero)).deriv.symm
    have hev : (fun s => g (s, t)) =ᶠ[𝓝 0] fun s => deriv (fun s' => f (s', t)) s :=
      Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) fun s hs => hgs s hs
    rw [h3, hev.deriv_eq, hs2.deriv]
    ring
  refine ⟨fun s => ∫ t in a..b, g (s, t), hL, ?_, ?_⟩
  · simp only
    rw [integral_congr (g := fun _ => (0 : ℝ)) fun t ht => (hpt t (by rwa [uIcc_of_le hab] at ht)).1]
    simp
  · convert hL₁ using 1
    rw [← intervalIntegral.integral_neg]
    exact integral_congr fun t ht => (hpt t (by rwa [uIcc_of_le hab] at ht)).2.symm

/-- **Second variation for `Z = 0`** (the transverse `s`-curves are geodesics) and
`g(D_tV, γ') = 0`: `L'(0) = 0`, `L''(0) = −I(V,V)`.  No endpoint condition is needed for this
formula; the fixed-endpoint comparison (`V = 0` at the ends) is made in `exists_longer_pw`. -/
theorem length_variation_fixed {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) {V : ℝ → E}
    (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ V) t)
    (hperp : ∀ t ∈ Icc a b, S.gA γ (S.covDA γ V) (vel γ) t = 0) :
    ∃ δ > 0, (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
        S.energyV (S.expVar γ V (fun _ => 0)) (s, t) < 0 ∧
        CurveDiffAt (E := E) (fun t => S.expVar γ V (fun _ => 0) (s, t)) t) ∧
      ∃ L₁ : ℝ → ℝ,
        (∀ s ∈ Ioo (-δ) δ, HasDerivAt
          (fun s => S.properTime (fun t => S.expVar γ V (fun _ => 0) (s, t)) a b) (L₁ s) s) ∧
        L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexA γ V a b) 0 := by
  have hr0 : ∀ e : OpenPartialHomeomorph X E, rep e γ (fun _ => (0 : E)) = fun _ => 0 :=
    fun e => funext fun t => by simp [rep]
  have hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ (fun _ => (0 : E))) t :=
    fun t _ => by rw [hr0]; exact contDiffAt_const
  obtain ⟨δ, hδ, h1, L₁, h2, h3, h4⟩ := S.length_variation hγ hab hsub hunit hV hZ hperp
  refine ⟨δ, hδ, h1, L₁, h2, h3, ?_⟩
  have hz : ∀ t, S.gA γ (S.covDA γ fun _ => (0 : E)) (vel γ) t = 0 := fun t => by
    simp only [gA, covDA, hr0, LorentzMetric.covD, deriv_const', map_zero, add_zero, zero_apply]
  simp only [hz, add_zero] at h4
  exact h4

end LorentzSpacetime

end SingularityLab.Geometry
