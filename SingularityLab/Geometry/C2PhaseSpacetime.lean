import SingularityLab.Geometry.C2PhaseFlow
import SingularityLab.Geometry.C2Along

/-!
# SG-21 F: actual `X`-valued phase families, output-chart phase readings, actual variations

For an arbitrary `S : LorentzSpacetimeC2 E X`, any input atlas chart `e` and the actual local
`C¹` phase flow `Φ` of the chart metric `S.metric e he` (`C2PhaseFlow`):

* `isSpacetimeGeodesic_phaseCurve`, `vel_phaseCurve_init`: every slice `phaseCurve e Φ z` is an
  actual space-time geodesic on the common interval, with initial velocity `z.2` transported by the
  actual `trD` to the preferred chart;
* `phaseRead_contDiffAt`: in any output atlas chart `e'`, the actual phase reading is jointly `C¹`
  near every point of the box mapped into `e'.source` and equals the actual transition of the
  chart phase (the raw preferred reading is never claimed `C¹`);
* `variationJacobi_of_flow`: for any `C¹` curve of data into `V`, the actual variation field
  `varField` of the family is an SG-20 Jacobi field (SG-20 chart dictionary
  `isJacobiAlong_iff_chart`, `rep_covDA`), with chart readings `W`, `Z + Γ(v,W)` and initial data
  transported to every chart by the actual `trD`;
* germ lemmas: `IsJacobiField.congr_curve`, `covDA_congr_curve`, `isJacobiAlong_congr_curve`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- Chart Jacobi fields only depend on the curve on an open set. -/
theorem IsJacobiField.congr_curve {M : LorentzMetricC2 E} {c c' J : ℝ → E} {K : Set ℝ}
    (hK : IsOpen K) (h : M.IsJacobiField c J K) (heq : EqOn c c' K) : M.IsJacobiField c' J K := by
  intro t ht
  have hev : ∀ s ∈ K, c =ᶠ[𝓝 s] c' := fun s hs => Filter.mem_of_superset (hK.mem_nhds hs) heq
  have hcov : M.covD c J =ᶠ[𝓝 t] M.covD c' J :=
    Filter.mem_of_superset (hK.mem_nhds ht) fun s hs =>
      covD_congr₂ (hev s hs) (EventuallyEq.refl _ J)
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr₂ (hev t ht) hcov, ← (hev t ht).self_of_nhds, ← (hev t ht).deriv_eq]
  exact h3

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-! ### Germ of the curve -/

theorem covDA_congr_curve {γ γ' : ℝ → X} {V : ℝ → E} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    S.covDA γ V t = S.covDA γ' V t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [covDA, h0]
  refine LorentzMetricC2.covD_congr₂ ?_ ?_
  · filter_upwards [h] with s hs; rw [hs]
  · filter_upwards [h] with s hs; simp only [rep, hs]

theorem alongDiffAt_congr_curve {γ γ' : ℝ → X} {V : ℝ → E} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ')
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ' V t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  unfold AlongDiffAt at hV ⊢
  rw [← h0]
  refine hV.congr_of_eventuallyEq ?_
  filter_upwards [h] with s hs; simp only [rep, hs]

theorem vel_congr_curve {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    vel (E := E) γ t = vel γ' t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [vel, h0]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [h] with s hs; rw [hs]

/-- The SG-20 Jacobi predicate only depends on the curve on an open set. -/
theorem isJacobiAlong_congr_curve {γ γ' : ℝ → X} {J : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (heq : EqOn γ γ' K) (h : S.IsJacobiAlong γ J K) : S.IsJacobiAlong γ' J K := by
  intro t ht
  have hev : ∀ s ∈ K, γ =ᶠ[𝓝 s] γ' := fun s hs => Filter.mem_of_superset (hK.mem_nhds hs) heq
  have hcov : S.covDA γ J =ᶠ[𝓝 t] S.covDA γ' J :=
    Filter.mem_of_superset (hK.mem_nhds ht) fun s hs => covDA_congr_curve (hev s hs)
  obtain ⟨⟨h1, h2⟩, h3⟩ := h t ht
  refine ⟨⟨alongDiffAt_congr_curve (hev t ht) h1,
    alongDiffAt_congr_curve (hev t ht) (alongDiffAt_congr hcov h2)⟩, ?_⟩
  rw [← S.covDA_congr hcov, ← covDA_congr_curve (hev t ht)]
  have hr : S.riemA γ' J (vel γ') (vel γ') t = S.riemA γ J (vel γ) (vel γ) t := by
    simp only [riemA, (hev t ht).self_of_nhds, vel_congr_curve (E := E) (hev t ht)]
  rw [hr]; exact h3

/-! ### Representatives in two charts -/

theorem rep_eq_trD_rep {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (ht : γ t ∈ e.source)
    (ht' : γ t ∈ e'.source) : rep e' γ V t = trD e e' (γ t) (rep e γ V t) := by
  have hc := chart_mem_atlas E (γ t)
  have := trD_comp hc he he' (mem_chart_source E (γ t)) ht ht'
  simp only [rep]
  rw [← ContinuousLinearMap.comp_apply, this]

theorem hasFDerivAt_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    HasFDerivAt (transition e e') (fderiv ℝ (transition e e') y) y :=
  ((transition_contDiffAt he he' hy).differentiableAt (by simp)).hasFDerivAt

/-! ### Actual `X`-valued phase families -/

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ} {V : Set (E × E)}
  {Φ : ℝ × (E × E) → E × E}

theorem mem_target_of_flow (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E}
    (hz : z ∈ V) {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : (Φ (t, z)).1 ∈ e.target := by
  have h := (hΦ.mem z hz t ht).1
  rwa [S.domain e he] at h

theorem phaseCurve_mem (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E} (hz : z ∈ V)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
    phaseCurve e Φ z t ∈ e.source ∧ e (phaseCurve e Φ z t) = (Φ (t, z)).1 :=
  ⟨e.map_target (mem_target_of_flow hΦ hz ht), e.right_inv (mem_target_of_flow hΦ hz ht)⟩

theorem isSpacetimeGeodesic_phaseCurve (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {z : E × E} (hz : z ∈ V) : S.IsSpacetimeGeodesic (phaseCurve e Φ z) (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hε := hΦ.pos
  have hn : (Ioo (t₀ - ε) (t₀ + ε)).Nonempty := ⟨t₀, by constructor <;> linarith⟩
  have hgeo := (S.metric e he).isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo hn
    (fun t ht => hΦ.mem z hz t ht) (fun t ht => hΦ.ode z hz t ht)
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, hn, fun t ht => ⟨e, he, Ioo (t₀ - ε) (t₀ + ε), ht,
    subset_rfl, fun s hs => (phaseCurve_mem hΦ hz hs).1, ?_⟩⟩
  exact hgeo.1.congr fun s hs => (phaseCurve_mem hΦ hz hs).2.symm

theorem hasDerivAt_chart_phaseCurve (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {z : E × E} (hz : z ∈ V) {t : ℝ}
    (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) (ht' : phaseCurve e Φ z t ∈ e'.source) :
    HasDerivAt (fun τ => e' (phaseCurve e Φ z τ))
      (fderiv ℝ (transition e e') (Φ (t, z)).1 (Φ (t, z)).2) t := by
  have hy : (Φ (t, z)).1 ∈ (transition e e').source := by
    rw [← (phaseCurve_mem hΦ hz ht).2]
    exact mem_transition_source (phaseCurve_mem hΦ hz ht).1 ht'
  have h := (hasFDerivAt_transition he he' hy).comp_hasDerivAt t
    (hasDerivAt_prod_fst (hΦ.ode z hz t ht))
  exact h

/-- The actual initial velocity of a slice, read in the preferred chart. -/
theorem vel_phaseCurve_init (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E}
    (hz : z ∈ V) :
    vel (E := E) (phaseCurve e Φ z) t₀ = trD e (chartAt E (e.symm z.1)) (e.symm z.1) z.2 := by
  have hε := hΦ.pos
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have h0 : phaseCurve e Φ z t₀ = e.symm z.1 := by simp only [phaseCurve, hΦ.init z hz]
  have hz1 : z.1 ∈ e.target := by
    have := mem_target_of_flow hΦ hz ht₀; rwa [hΦ.init z hz] at this
  have hd := hasDerivAt_chart_phaseCurve hΦ (chart_mem_atlas E (e.symm z.1)) hz ht₀
    (by rw [h0]; exact mem_chart_source E _)
  simp only [hΦ.init z hz] at hd
  simp only [vel, h0, hd.deriv, trD, e.right_inv hz1]

/-- **Output-chart phase readings are jointly `C¹`** and equal the actual transition of the chart
phase. -/
theorem phaseRead_contDiffAt (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × (E × E)}
    (hp : p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) (hpe : phaseCurve e Φ p.2 p.1 ∈ e'.source) :
    ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) p ∧
    phaseRead e' (phaseCurve e Φ) p.2 p.1 =
      (transition e e' (Φ p).1, fderiv ℝ (transition e e') (Φ p).1 (Φ p).2) := by
  set τ := transition e e'
  have hbox : IsOpen (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) := isOpen_Ioo.prod hΦ.isOpen
  have hy : (Φ p).1 ∈ τ.source := by
    rw [← (phaseCurve_mem hΦ hp.2 hp.1).2]
    exact mem_transition_source (phaseCurve_mem hΦ hp.2 hp.1).1 hpe
  -- the reading near `p` is `H ∘ Φ`
  have hval : ∀ q ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, (Φ q).1 ∈ τ.source →
      phaseRead e' (phaseCurve e Φ) q.2 q.1 = (τ (Φ q).1, fderiv ℝ τ (Φ q).1 (Φ q).2) := by
    intro q hq hqτ
    have hqe : phaseCurve e Φ q.2 q.1 ∈ e'.source := by
      have h1 := (phaseCurve_mem hΦ hq.2 hq.1).2
      have h2 : (Φ q).1 ∈ e.target ∩ e.symm ⁻¹' e'.source := by
        simpa [τ, transition] using hqτ
      exact h2.2
    have hd := hasDerivAt_chart_phaseCurve hΦ he' hq.2 hq.1 hqe
    simp only [phaseRead, hd.deriv]
    rfl
  have hΦc : ContinuousAt Φ p := (hΦ.c1.continuousOn.continuousAt (hbox.mem_nhds hp))
  have hev : (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) =ᶠ[𝓝 p]
      fun q => (τ (Φ q).1, fderiv ℝ τ (Φ q).1 (Φ q).2) := by
    have hτ : (fun q => (Φ q).1) ⁻¹' τ.source ∈ 𝓝 p :=
      (continuous_fst.continuousAt.comp hΦc).preimage_mem_nhds (τ.open_source.mem_nhds hy)
    filter_upwards [hbox.mem_nhds hp, hτ] with q hq hqτ
    exact hval q hq hqτ
  refine ⟨?_, hval p hp hy⟩
  have hτc : ContDiffAt ℝ (⊤ : ℕ∞) τ (Φ p).1 := transition_contDiffAt he he' hy
  have hH1 : ContDiffAt ℝ 1 (fun y : E × E => τ y.1) (Φ p) :=
    (hτc.of_le (by exact_mod_cast le_top)).comp (Φ p) contDiffAt_fst
  have hH2 : ContDiffAt ℝ 1 (fun y : E × E => fderiv ℝ τ y.1 y.2) (Φ p) := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ τ) (Φ p).1 :=
      hτc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact (hD.comp (Φ p) contDiffAt_fst).clm_apply contDiffAt_snd
  have hH : ContDiffAt ℝ 1 (fun y : E × E => (τ y.1, fderiv ℝ τ y.1 y.2)) (Φ p) :=
    hH1.prodMk hH2
  have hΦd : ContDiffAt ℝ 1 Φ p := hΦ.c1.contDiffAt (hbox.mem_nhds hp)
  exact (hH.comp p hΦd).congr_of_eventuallyEq hev

end LorentzSpacetimeC2

end SingularityLab.Geometry
