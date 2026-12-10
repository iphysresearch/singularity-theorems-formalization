import SingularityLab.Geometry.CausalSets

/-!
# SG-03 B1: causal geodesics as curves; inextendibility

* `IsSpacetimeGeodesic.comp_affine`: affine reparametrisation of space-time geodesics.
* `IsSpacetimeGeodesic.isFutureVec_const`, `tCone_const`, `cCone_const`: causal type and time
  orientation are constant along a geodesic (open–closed argument in charts).
* `IsSpacetimeGeodesic.properTime_eq`: proper time of a geodesic segment is
  `(b - a) √(-g(γ',γ'))`.
* `LCChart.radial_geodesic`: the radial curve of a local causal chart is a space-time geodesic;
  its proper time on `[0,1]` is the radial proper time `radRho`.

Inextendible curves ("no end point") are introduced in `CausalRay` (`NoPastEnd`,
`IsPastInextCausal`); maximal affine extension of geodesics is `IsMaximalSpacetimeGeodesic`
(SG-02).  Neither notion is identified with completeness.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

theorem IsSpacetimeGeodesic.comp_affine {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {l : ℝ} (hl : l ≠ 0) (m : ℝ) :
    S.IsSpacetimeGeodesic (fun s => γ (l * s + m)) ((fun s => l * s + m) ⁻¹' I) := by
  have hcont : Continuous fun s : ℝ => l * s + m := by fun_prop
  have himg : (fun s => l * s + m) ⁻¹' I = (fun s => l⁻¹ * (s - m)) '' I := by
    ext s
    constructor
    · intro h; exact ⟨l * s + m, h, by field_simp; ring⟩
    · rintro ⟨r, hr, rfl⟩; simpa [mul_inv_cancel_left₀ hl] using hr
  refine ⟨hγ.1.preimage hcont, ?_, ?_, fun t ht => ?_⟩
  · rw [himg]; exact hγ.2.1.image _ (by fun_prop)
  · obtain ⟨t, ht⟩ := hγ.2.2.1
    exact ⟨l⁻¹ * (t - m), by simpa [mul_inv_cancel_left₀ hl] using ht⟩
  · obtain ⟨e, he, K, htK, hKI, hKe, hg⟩ := hγ.2.2.2 (l * t + m) ht
    exact ⟨e, he, (fun s => l * s + m) ⁻¹' K, htK, preimage_mono hKI, fun s hs => hKe _ hs,
      (hg.comp_affine hl m).1⟩

/-- **Time orientation is constant along a causal geodesic.** -/
theorem IsSpacetimeGeodesic.isFutureVec_const {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hcaus : S.gA γ (vel γ) (vel γ) t₀ ≤ 0) (hne : vel (E := E) γ t₀ ≠ 0)
    (hf : S.IsFutureVec (γ t₀) (vel γ t₀)) : ∀ t ∈ I, S.IsFutureVec (γ t) (vel γ t) := by
  have hc : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t ≤ 0 := fun t ht => by
    rw [h.gA_vel_const S ht ht₀]; exact hcaus
  have hn : ∀ t ∈ I, vel (E := E) γ t ≠ 0 := fun t ht => h.vel_ne_zero S ht₀ hne ht
  -- local constancy of the sign
  have hloc : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, s ∈ I ∧
      (S.IsFutureVec (γ s) (vel γ s) ↔ S.IsFutureVec (γ t) (vel γ t)) := by
    intro t ht
    set e := chartAt E (γ t)
    have he : e ∈ atlas E X := chart_mem_atlas E (γ t)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart h.1 ht (h.continuousAt S ht)
      (mem_chart_source E (γ t))
    have hg := h.chart_Ioo S he hε hsub hse
    have htK : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    set φ : ℝ → ℝ := fun s => (S.metric e he).g (e (γ s)) (S.timeField e he (e (γ s)))
      (deriv (fun r => e (γ r)) s)
    have hφc : ContinuousAt φ t := by
      have hU := hg.mem_U t htK
      have htg : e (γ t) ∈ e.target := by rwa [S.domain] at hU
      have hcγ : ContinuousAt (fun r => e (γ r)) t := (hg.hasDerivAt t htK).continuousAt
      have h1 : ContinuousAt (fun s => (S.metric e he).g (e (γ s))) t :=
        ContinuousAt.comp (g := (S.metric e he).g) ((S.metric e he).contDiffAt_g hU).continuousAt hcγ
      have h2 : ContinuousAt (fun s => S.timeField e he (e (γ s))) t :=
        ContinuousAt.comp (g := S.timeField e he)
          ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds htg)) hcγ
      have h3 : ContinuousAt (deriv fun r => e (γ r)) t := (hg.hasDerivAt_deriv t htK).continuousAt
      exact (h1.clm_apply h2).clm_apply h3
    have hiff : ∀ s ∈ Ioo (t - ε) (t + ε), S.IsFutureVec (γ s) (vel γ s) ↔ φ s < 0 := by
      intro s hs
      rw [S.isFutureVec_iff_chart (hc s (hsub hs)) (hn s (hsub hs)) he (hse s hs),
        trD_vel (h.curveDiffAt S (hsub hs)) he (hse s hs)]
    have hφne : φ t ≠ 0 := by
      intro h0
      have h1 := hiff t htK
      have hcausal := hc t ht
      have hne' := hn t ht
      -- a causal nonzero vector is not orthogonal to the time field
      have hU := hg.mem_U t htK
      have htg : e (γ t) ∈ e.target := by rwa [S.domain] at hU
      have hb := lorentz_target (S := S) (he := he) htg
      have hcd := h.curveDiffAt S ht
      have hgc : (S.metric e he).g (e (γ t)) (deriv (fun r => e (γ r)) t)
          (deriv (fun r => e (γ r)) t) ≤ 0 := by
        rw [← trD_vel hcd he (mem_chart_source E _), ← S.g_trD (chart_mem_atlas E _) he
          (mem_chart_source E _) (mem_chart_source E _)]
        exact hcausal
      have hd0 : deriv (fun r => e (γ r)) t ≠ 0 := by
        rw [← trD_vel hcd he (mem_chart_source E _)]
        intro hz
        exact hne' (trD_injective (chart_mem_atlas E _) he (mem_chart_source E _)
          (mem_chart_source E _) (hz.trans (map_zero _).symm))
      exact hb.T_ne_of_causal (timeField_neg htg) hgc hd0 h0
    rcases lt_or_gt_of_ne hφne with hlt | hgt
    · filter_upwards [isOpen_Ioo.mem_nhds htK, hφc.eventually (gt_mem_nhds hlt)] with s hs hφs
      exact ⟨hsub hs, by rw [hiff s hs, hiff t htK]; exact ⟨fun _ => hlt, fun _ => hφs⟩⟩
    · filter_upwards [isOpen_Ioo.mem_nhds htK, hφc.eventually (lt_mem_nhds hgt)] with s hs hφs
      exact ⟨hsub hs, by rw [hiff s hs, hiff t htK]; exact ⟨fun h' => absurd h' (not_lt.2 hφs.le),
        fun h' => absurd h' (not_lt.2 hgt.le)⟩⟩
  -- open–closed
  set A := {t | S.IsFutureVec (γ t) (vel γ t)}
  have hAo : ∀ t ∈ I ∩ A, ∀ᶠ s in 𝓝 t, s ∈ A := fun t ht =>
    (hloc t ht.1).mono fun s hs => hs.2.2 ht.2
  have hBo : ∀ t ∈ I \ A, ∀ᶠ s in 𝓝 t, s ∉ A := fun t ht =>
    (hloc t ht.1).mono fun s hs h' => ht.2 (hs.2.1 h')
  intro t ht
  by_contra hnt
  have hcover : I ⊆ interior A ∪ interior Aᶜ := fun s hs => by
    by_cases hsA : s ∈ A
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hAo s ⟨hs, hsA⟩))
    · exact Or.inr (mem_interior_iff_mem_nhds.2 (hBo s ⟨hs, hsA⟩))
  obtain ⟨s, -, hs1, hs2⟩ := h.2.1 _ _ isOpen_interior isOpen_interior hcover
    ⟨t₀, ht₀, mem_interior_iff_mem_nhds.2 (hAo t₀ ⟨ht₀, hf⟩)⟩
    ⟨t, ht, mem_interior_iff_mem_nhds.2 (hBo t ⟨ht, hnt⟩)⟩
  exact (interior_subset hs2) (interior_subset hs1)

theorem IsSpacetimeGeodesic.tCone_const {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hT : S.TCone (γ t₀) (vel γ t₀)) :
    ∀ t ∈ I, S.TCone (γ t) (vel γ t) := fun t ht =>
  ⟨by have := h.gA_vel_const S ht ht₀; simp only [gA] at this; rw [this]; exact hT.1,
    h.isFutureVec_const S ht₀ hT.1.le (hT.ne_zero S) hT.2 t ht⟩

theorem IsSpacetimeGeodesic.cCone_const {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hC : S.CCone (γ t₀) (vel γ t₀)) :
    ∀ t ∈ I, S.CCone (γ t) (vel γ t) := fun t ht =>
  ⟨h.vel_ne_zero S ht₀ hC.1 ht,
    by have := h.gA_vel_const S ht ht₀; simp only [gA] at this; rw [this]; exact hC.2.1,
    h.isFutureVec_const S ht₀ hC.2.1 hC.1 hC.2.2 t ht⟩

/-- Proper time of a geodesic segment. -/
theorem IsSpacetimeGeodesic.properTime_eq {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    S.properTime γ a b = (b - a) * Real.sqrt (-S.gA γ (vel γ) (vel γ) a) := by
  rw [properTime_eq_ptInt, intervalIntegral.integral_congr (g := fun _ =>
    Real.sqrt (-S.gA γ (vel γ) (vel γ) a)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le hab] at ht
    simp only [ptInt]
    rw [show S.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) a from
      h.gA_vel_const S (hsub ht) (hsub ⟨le_rfl, hab⟩)]

namespace LCChart

variable {S} {p : X} (L : S.LCChart p)

/-- The radial curve from `x` to `y` in a local causal chart. -/
noncomputable def radialCurve (x y : X) (s : ℝ) : X :=
  L.e.symm ((S.metric L.e L.he).expC (L.e x) (s • L.D.Φ (L.e x) (L.e y)))

/-- **The radial curve is a space-time geodesic**, defined on the domain of the maximal chart
geodesic, from `x` (at `0`) to `y` (at `1`), with proper time `radRho` on `[0,1]`. -/
theorem radial_geodesic {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) :
    S.IsSpacetimeGeodesic (L.radialCurve x y)
        ((S.metric L.e L.he).maxG (L.e x, L.D.Φ (L.e x) (L.e y))).2 ∧
      Icc (0 : ℝ) 1 ⊆ ((S.metric L.e L.he).maxG (L.e x, L.D.Φ (L.e x) (L.e y))).2 ∧
      L.radialCurve x y 0 = x ∧ L.radialCurve x y 1 = y ∧
      S.properTime (L.radialCurve x y) 0 1 = radRho L.D (L.e x) (L.e y) ∧
      (∀ s ∈ ((S.metric L.e L.he).maxG (L.e x, L.D.Φ (L.e x) (L.e y))).2,
        L.radialCurve x y s ∈ L.e.source ∧
        L.e (L.radialCurve x y s) = (S.metric L.e L.he).expC (L.e x) (s • L.D.Φ (L.e x) (L.e y))) := by
  set M := S.metric L.e L.he
  set w := L.D.Φ (L.e x) (L.e y)
  have hxU : L.e x ∈ M.U := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
  obtain ⟨h0, -, -, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (L.e x, w)) hxU
  set J := (M.maxG (L.e x, w)).2
  have hfl := L.D.flowDom_Φ (L.mem_ball hx) (L.mem_ball hy)
  have hsub : Icc (0 : ℝ) 1 ⊆ J := hσ.isPreconnected.Icc_subset h0 hfl.2
  have hrg := LorentzMetric.radial_isGeodesic (w := w) hxU
  have htgt : ∀ s ∈ J, M.expC (L.e x) (s • w) ∈ L.e.target := fun s hs => by
    have := hrg.mem_U s hs; rwa [S.domain] at this
  have hval : ∀ s ∈ J, L.radialCurve x y s ∈ L.e.source ∧
      L.e (L.radialCurve x y s) = M.expC (L.e x) (s • w) := fun s hs =>
    ⟨L.e.map_target (htgt s hs), L.e.right_inv (htgt s hs)⟩
  have hgeo : S.IsSpacetimeGeodesic (L.radialCurve x y) J :=
    ⟨hσ.isOpen, hσ.isPreconnected, ⟨0, h0⟩, fun t ht => ⟨L.e, L.he, J, ht, subset_rfl,
      fun s hs => (hval s hs).1, hrg.congr fun s hs => (hval s hs).2.symm⟩⟩
  obtain ⟨-, h1, -⟩ := L.radial_curve hx hy
  obtain ⟨h0', -, -⟩ := L.radial_curve hx hy
  refine ⟨hgeo, hsub, h0', h1, ?_, hval⟩
  rw [hgeo.properTime_eq S zero_le_one hsub, sub_zero, one_mul]
  -- the initial velocity in the chart `e` is `w`
  have hcd := hgeo.curveDiffAt S h0
  have hsrc : L.radialCurve x y 0 ∈ L.e.source := (hval 0 h0).1
  rw [S.gA_chart L.he hsrc, ← deriv_chart hcd L.he hsrc]
  have hderiv : deriv (fun s => L.e (L.radialCurve x y s)) 0 = w := by
    have hev : (fun s => L.e (L.radialCurve x y s)) =ᶠ[𝓝 0] fun s => M.expC (L.e x) (s • w) :=
      Filter.mem_of_superset (hσ.isOpen.mem_nhds h0) fun s hs => (hval s hs).2
    have hfl0 : ((1 : ℝ), (L.e x, (0 : ℝ) • w)) ∈ M.flowDom :=
      LorentzMetric.flowDom_smul hfl ⟨le_rfl, zero_le_one⟩
    rw [hev.deriv_eq, (LorentzMetric.hasDerivAt_radial hfl0).deriv, zero_smul,
      LorentzMetric.fderiv_expC_zero hxU]
  have hx0 : L.radialCurve x y 0 = x := h0'
  rw [hderiv, hx0]
  rfl

end LCChart

end LorentzSpacetime

end SingularityLab.Geometry
