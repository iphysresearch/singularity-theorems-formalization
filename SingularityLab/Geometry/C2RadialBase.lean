import SingularityLab.Geometry.C2CompactJacobi
import SingularityLab.Geometry.SG23Spec

/-!
# SG-23 radial family: identification, initial phase regularity, uniform width

* `famC_radialZeta`: in any atlas chart `e` with `γ t ∈ e.source`, the SG-22 construction
  `famC e 0 (radialZeta e γ V t)` *is* the radial curve `radialCurve γ V t` (and the domains
  agree): both are the SG-19 maximal geodesic with the same initial data.
* `contDiffAt_radialZeta`: for a `C1Along` field the initial phase in any fixed chart is `C¹`.
* `radial_local`: in every chart, near `s = 0`, the radial family is that chart's actual SG-21
  phase flow composed with the `C¹` initial phase (and SG-22 `LocRep` holds).
* `radial_uniform`: a common width `η` on a closed `[L,R] ⊆ I` with `L < a`, `b < R`, by the
  tube lemma on `{0} × [L,R]` (no pointwise `η(t)` is used as a common width).
* `radialVar_of_zero`: zero initial velocity gives the constant curve for every `s`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A chart geodesic on its open parameter set is `C¹` there. -/
theorem LorentzMetricC2.IsGeodesic.contDiffOn {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) : ContDiffOn ℝ 1 c K := by
  have hd : DifferentiableOn ℝ c K := fun t ht =>
    (h.hasDerivAt t ht).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (deriv c) K := fun t ht =>
    (h.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := c) (n := 0) h.isOpen).2
    ⟨hd, by simp, contDiffOn_zero.2 hc⟩
  simpa using this

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The SG-22 family in chart `e` at the initial phase `radialZeta e γ V t` is the radial curve. -/
theorem famC_radialZeta {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {V : ℝ → E} {t : ℝ} (ht : γ t ∈ e.source) :
    S.famC e 0 (radialZeta e γ V t) = S.radialCurve γ V t ∧
      S.domC e 0 (radialZeta e γ V t) = S.radialDom γ V t := by
  have hx : e.symm (e (γ t)) = γ t := e.left_inv ht
  have hv : trD e (chartAt E (γ t)) (γ t) (rep e γ V t) = V t :=
    trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)
  refine ⟨?_, ?_⟩
  · funext s
    simp only [famC, radialZeta, radialCurve, radialVar]
    rw [hx, hv]
  · simp only [domC, radialZeta, radialDom]
    rw [hx, hv]

/-- The initial phase of a `C1Along` field along a geodesic is `C¹` in any chart. -/
theorem contDiffAt_radialZeta {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : C1Along γ V I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {t : ℝ} (ht : t ∈ I) (hte : γ t ∈ e.source) : ContDiffAt ℝ 1 (radialZeta e γ V) t := by
  set c := chartAt E (γ t) with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  have hγc := hγ.continuousAt S ht
  obtain ⟨ε, hε, hεI, hεe⟩ := exists_Ioo_chart hγ.1 ht hγc hte
  obtain ⟨ε', hε', hε'I, hε'c⟩ := exists_Ioo_chart hγ.1 ht hγc htc
  have hIoo : Ioo (t - ε) (t + ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hIoo' : Ioo (t - ε') (t + ε') ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hge : ContDiffAt ℝ 1 (fun s => e (γ s)) t :=
    ((hγ.chart_Ioo S he hε hεI hεe).contDiffOn).contDiffAt hIoo
  have hgc : ContDiffAt ℝ 1 (fun s => c (γ s)) t :=
    ((hγ.chart_Ioo S hc hε' hε'I hε'c).contDiffOn).contDiffAt hIoo'
  have hsrc : c (γ t) ∈ (transition c e).source := mem_transition_source htc hte
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (transition c e)) (c (γ t)) :=
    (((transition_contDiffOn hc he).1.fderiv_of_isOpen (transition c e).open_source
      (m := 1) (by norm_cast)).contDiffAt ((transition c e).open_source.mem_nhds hsrc))
  have hrep : ContDiffAt ℝ 1 (fun s => fderiv ℝ (transition c e) (c (γ s)) (rep c γ V s)) t :=
    (hD.comp t hgc).clm_apply (hV t ht)
  have hev : (fun s => fderiv ℝ (transition c e) (c (γ s)) (rep c γ V s)) =ᶠ[𝓝 t] rep e γ V := by
    filter_upwards [hIoo, hIoo'] with s hs hs'
    have h1 := rep_eq_trD_rep hc he (V := V) (hε'c s hs') (hεe s hs)
    rw [h1]; rfl
  exact hge.prodMk (hrep.congr_of_eventuallyEq hev.symm)

/-- **Chart-local identification near `s = 0`**: in any atlas chart `e` the radial family is the
chart's actual SG-21 phase flow composed with the initial phase, and SG-22 `LocRep` holds. -/
theorem radial_local {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : C1Along γ V I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t₁ : ℝ}
    (ht₁ : t₁ ∈ I) (hte : γ t₁ ∈ e.source) :
    ∃ (ε ρ : ℝ) (W : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      (S.metric e he).IsC1PhaseFlow 0 ε W Φ ∧ 0 < ρ ∧
      ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), γ t ∈ e.source ∧ radialZeta e γ V t ∈ W ∧
        ∀ s ∈ Ioo (-ε) ε, S.radialVar γ V s t = phaseCurve e Φ (radialZeta e γ V t) s ∧
          S.LocRep e 0 s (radialZeta e γ V t) := by
  obtain ⟨ε, W, Φ, hΦ, hzW, hbase⟩ :=
    S.locRep_base (t₀ := 0) he (z₀ := radialZeta e γ V t₁) (e.map_source hte)
  have hcont : ContinuousAt (radialZeta e γ V) t₁ :=
    (S.contDiffAt_radialZeta hγ hV he ht₁ hte).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₁, γ t ∈ e.source ∧ radialZeta e γ V t ∈ W :=
    (eventually_mem_source (hγ.continuousAt S ht₁) hte).and
      (hcont.preimage_mem_nhds (hΦ.isOpen.mem_nhds hzW))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, ρ, W, Φ, hΦ, hρ, fun t ht => ?_⟩
  have hd : dist t t₁ < ρ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hts, htW⟩ := hball hd
  refine ⟨hts, htW, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hL, hEq⟩ := hbase _ htW s hs'
  refine ⟨?_, hL⟩
  rw [(S.famC_radialZeta he hts).1] at hEq
  exact hEq

/-- **Uniform width** on a closed `[L,R] ⊆ I` around `[a,b]` (tube lemma on `{0} × [L,R]`). -/
theorem radial_uniform {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : C1Along γ V I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Icc L R ⊆ I ∧
      ∀ s ∈ Ioo (-η) η, ∀ t ∈ Icc L R, ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
        γ t ∈ e.source ∧ S.LocRep e 0 s (radialZeta e γ V t) := by
  obtain ⟨εa, hεa, hba⟩ := Metric.isOpen_iff.1 hγ.1 a (habI ⟨le_refl a, hab.le⟩)
  obtain ⟨εb, hεb, hbb⟩ := Metric.isOpen_iff.1 hγ.1 b (habI ⟨hab.le, le_refl b⟩)
  set L := a - εa / 2 with hL_def
  set R := b + εb / 2 with hR_def
  have hLa : L < a := by linarith
  have hbR : b < R := by linarith
  have hLI : L ∈ I := hba (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hRI : R ∈ I := hbb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hLR : Icc L R ⊆ I := hγ.2.1.Icc_subset hLI hRI
  set G : Set (ℝ × ℝ) := {p | ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    γ p.2 ∈ e.source ∧ S.LocRep e 0 p.1 (radialZeta e γ V p.2)} with hG_def
  have hsub : ({0} : Set ℝ) ×ˢ Icc L R ⊆ interior G := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at hs
    subst hs
    obtain ⟨ε, ρ, W, Φ, hΦ, hρ, hloc⟩ :=
      S.radial_local hγ hV (chart_mem_atlas E (γ t)) (hLR ht) (mem_chart_source E (γ t))
    rw [mem_interior_iff_mem_nhds]
    have hbox : Ioo (-ε) ε ×ˢ Ioo (t - ρ) (t + ρ) ∈ 𝓝 ((0 : ℝ), t) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith [hΦ.pos]) hΦ.pos)
        (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hbox] with p hp
    obtain ⟨hts, -, hs⟩ := hloc p.2 hp.2
    exact ⟨_, chart_mem_atlas E (γ t), hts, (hs p.1 hp.1).2⟩
  obtain ⟨u, v, hu, -, h0u, hLRv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsub
  obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 hu 0 (h0u (mem_singleton 0))
  refine ⟨η, L, R, hη, hLa, hbR, hLR, fun s hs t ht => ?_⟩
  have hs0 : s ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hs.1, hs.2⟩
  have hmem : (s, t) ∈ G := interior_subset (huv ⟨hηu hs0, hLRv ht⟩)
  exact hmem


/-- The constant curve is an actual space-time geodesic on `ℝ`. -/
theorem isSpacetimeGeodesic_const (p : X) : S.IsSpacetimeGeodesic (fun _ => p) univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ⟨chartAt E p,
    chart_mem_atlas E p, univ, mem_univ _, subset_univ _, fun _ _ => mem_chart_source E p, ?_⟩⟩
  have hd : deriv (fun _ : ℝ => chartAt E p p) = fun _ => 0 := by
    funext r; exact deriv_const r _
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty,
    fun _ _ => S.metric_mem_U (chart_mem_atlas E p) (mem_chart_source E p), fun r _ => ?_,
    fun r _ => ?_⟩
  · rw [hd]; exact hasDerivAt_const r _
  · rw [hd]
    simp only [map_zero, neg_zero]

    exact hasDerivAt_const r _

/-- **Zero initial velocity**: the radial curve is constant for every `s`. -/
theorem radialVar_of_zero {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (h : V t = 0) (s : ℝ) :
    S.radialVar γ V s t = γ t ∧ s ∈ S.radialDom γ V t := by
  obtain ⟨-, -, -, -, huniq⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hvel : vel (E := E) (fun _ : ℝ => γ t) 0 = V t := by
    rw [h]; simp only [vel]; exact deriv_const _ _
  obtain ⟨hsub, heq⟩ := huniq (fun _ => γ t) univ (S.isSpacetimeGeodesic_const (γ t))
    (mem_univ _) rfl hvel
  exact ⟨(heq (mem_univ s)).symm, hsub (mem_univ s)⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
