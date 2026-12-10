import SingularityLab.Geometry.GeodesicFamily

/-!
# SG-04 B: geodesic families with a multi-dimensional parameter

SG-02's `geodFamily_good` chains the `C^∞` chart flow along a maximal space-time geodesic for
initial data depending smoothly on a **real** parameter.  The compactness arguments of SG-04 (null
directions over a compact surface, over the light cone of a point) need a parameter in a
finite-dimensional space (points of a surface patch together with a null direction).  This module
repeats the open–closed chaining for a parameter `s` in any real normed space `P`
(`geodFamilyP_good`), and extracts the consequence used later:

* `continuousAt_geodFamily`: for chart initial data `z(s)` smooth on an open `U₀ ∋ s₀`, at every
  `t` in the maximal domain of the central geodesic, `(s, τ) ↦ geodAt(p(s), v(s))(τ)` is defined
  near `(s₀, t)` and continuous at `(s₀, t)`.

The initial data are read in a **fixed** atlas chart `e₀` (`dataPP`, `dataVP`, as `dataP`, `dataV` of SG-02); the
preferred-chart velocity `dataV` is only an intermediate in the definition of `geodAt`, whose
values do not depend on that choice (`data_specP`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem hasDerivAt_slice_sndP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × ℝ → F} {s : P} {t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    HasDerivAt (fun τ => G (s, τ)) (fderiv ℝ G (s, t) (0, 1)) t := by
  have hl : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : P), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact hG.hasFDerivAt.comp_hasDerivAt t hl

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- `q` is a **good point** of the family `(s,t) ↦ geodAt (p s) (v s) t` (parameter `s ∈ P`):
near `q` the family is defined and, in some atlas chart, `C^∞`. -/
def GoodPtP (p : P → X) (v : P → E) (q : P × ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X E) (_he : e ∈ atlas E X) (W : Set (P × ℝ)), IsOpen W ∧ q ∈ W ∧
    (∀ q' ∈ W, q'.2 ∈ S.geodDom (p q'.1) (v q'.1) ∧ S.geodAt (p q'.1) (v q'.1) q'.2 ∈ e.source) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => e (S.geodAt (p q'.1) (v q'.1) q'.2)) W

theorem isOpen_goodPtP (p : P → X) (v : P → E) : IsOpen {q | S.GoodPtP p v q} := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨e, he, W, hW, hqW, hmem, hsm⟩
  exact Filter.mem_of_superset (hW.mem_nhds hqW) fun q' hq' => ⟨e, he, W, hW, hq', hmem, hsm⟩

/-- **The chaining step** (parameter in `P`). -/
theorem goodPtP_step {p : P → X} {v : P → E} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {s₀ : P} {t₁ t₂ ε : ℝ} (hε : 0 < ε)
    (hL : Ioo (t₁ - ε) (t₁ + ε) ⊆ S.geodDom (p s₀) (v s₀))
    (hLe : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), S.geodAt (p s₀) (v s₀) t ∈ e.source)
    (ht₂ : t₂ ∈ Ioo (t₁ - ε) (t₁ + ε)) {st : P → E × E} {U₀ : Set P} (hU₀ : IsOpen U₀)
    (h0U : s₀ ∈ U₀) (hst : ContDiffOn ℝ (⊤ : ℕ∞) st U₀)
    (hst_dom : ∀ s ∈ U₀, t₂ ∈ S.geodDom (p s) (v s) ∧ S.geodAt (p s) (v s) t₂ ∈ e.source ∧
      e (S.geodAt (p s) (v s) t₂) = (st s).1 ∧
      deriv (fun τ => e (S.geodAt (p s) (v s) τ)) t₂ = (st s).2) :
    S.GoodPtP p v (s₀, t₁) := by
  set γ := S.geodAt (p s₀) (v s₀)
  have hγ := S.geodAt_isGeodesic (p s₀) (v s₀)
  set M := S.metric e he
  have hg := hγ.chart_Ioo S he hε hL hLe
  have hst0 : st s₀ = (e (γ t₂), deriv (fun τ => e (γ τ)) t₂) := by
    obtain ⟨-, -, h1, h2⟩ := hst_dom s₀ h0U
    exact Prod.ext h1.symm h2.symm
  obtain ⟨hσ₀, hσ₀d⟩ := hg.comp_affine one_ne_zero t₂
  have hm0 : (0 : ℝ) ∈ (fun r => 1 * r + t₂) ⁻¹' Ioo (t₁ - ε) (t₁ + ε) := by simpa using ht₂
  have hm1 : t₁ - t₂ ∈ (fun r => 1 * r + t₂) ⁻¹' Ioo (t₁ - ε) (t₁ + ε) := by
    simp only [mem_preimage, one_mul, sub_add_cancel]; exact ⟨by linarith, by linarith⟩
  have hbase : (t₁ - t₂, st s₀) ∈ M.flowDom := by
    have := (LorentzMetric.flowGeod_eq hσ₀ hm0 hm1).1
    have e1 : e (γ (1 * 0 + t₂)) = e (γ t₂) := by simp
    have e2 : deriv (fun r => e (γ (1 * r + t₂))) 0 = deriv (fun τ => e (γ τ)) t₂ := by
      rw [hσ₀d 0 hm0, one_smul, mul_zero, zero_add]
    rw [e1, e2] at this
    rw [hst0]
    exact this
  set G : P × ℝ → ℝ × (E × E) := fun q => (q.2 - t₂, st q.1)
  have hGc : ContinuousOn G (U₀ ×ˢ univ) :=
    (continuous_snd.sub continuous_const).continuousOn.prodMk (hst.continuousOn.comp
      continuous_fst.continuousOn fun q hq => hq.1)
  set W : Set (P × ℝ) := (U₀ ×ˢ univ) ∩ G ⁻¹' M.flowDom
  have hWo : IsOpen W := hGc.isOpen_inter_preimage (hU₀.prod isOpen_univ)
    LorentzMetric.isOpen_flowDom
  have h0W : (s₀, t₁) ∈ W := ⟨⟨h0U, mem_univ _⟩, hbase⟩
  have hrep : ∀ q ∈ W, q.2 ∈ S.geodDom (p q.1) (v q.1) ∧ S.geodAt (p q.1) (v q.1) q.2 ∈ e.source ∧
      e (S.geodAt (p q.1) (v q.1) q.2) = (M.flowGeod (G q)).1 := by
    rintro ⟨s, t⟩ ⟨⟨hs, -⟩, hq⟩
    obtain ⟨hdom, hsrc, hpos, hvel⟩ := hst_dom s hs
    obtain ⟨hzU, hJ⟩ := hq
    have hJ' : t - t₂ ∈ (M.maxG (st s)).2 := hJ
    obtain ⟨h00, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := st s) hzU
    set σ := (M.maxG (st s)).1
    set Js := (M.maxG (st s)).2
    have htgt : ∀ r ∈ Js, σ r ∈ e.target := fun r hr => by
      have := hσ.mem_U r hr; rwa [S.domain] at this
    set ψ : ℝ → X := fun t => e.symm (σ (t - t₂))
    set Jψ : Set ℝ := (fun t => t - t₂) ⁻¹' Js
    have hJψ : IsOpen Jψ := hσ.isOpen.preimage (continuous_id.sub continuous_const)
    obtain ⟨hσs, hσsd⟩ := hσ.comp_affine one_ne_zero (-t₂)
    have hpre : (fun r => 1 * r + -t₂) ⁻¹' Js = Jψ := by ext r; simp [Jψ, sub_eq_add_neg]
    rw [hpre] at hσs
    have hψs : ∀ t ∈ Jψ, ψ t ∈ e.source := fun t ht => e.map_target (htgt _ ht)
    have hψe : EqOn (fun t => σ (1 * t + -t₂)) (fun t => e (ψ t)) Jψ := fun t ht => by
      simp only [ψ, one_mul, ← sub_eq_add_neg, e.right_inv (htgt _ ht)]
    have hψ : S.IsSpacetimeGeodesic ψ Jψ :=
      ⟨hJψ, hσs.isPreconnected, hσs.nonempty, fun t ht =>
        ⟨e, he, Jψ, ht, subset_rfl, hψs, hσs.congr hψe⟩⟩
    have ht₂ψ : t₂ ∈ Jψ := by simp [Jψ, h00]
    have hψt₂ : ψ t₂ = S.geodAt (p s) (v s) t₂ := by
      simp only [ψ, sub_self, hx0, ← hpos, e.left_inv hsrc]
    have hvelψ : vel (E := E) ψ t₂ = vel (S.geodAt (p s) (v s)) t₂ := by
      have hc₁ := hψ.curveDiffAt S ht₂ψ
      have hc₂ := (S.geodAt_isGeodesic (p s) (v s)).curveDiffAt S hdom
      refine (vel_eq_iff_deriv hc₁ hc₂ hψt₂ he (hψs t₂ ht₂ψ)).1 ?_
      have hev : (fun t => e (ψ t)) =ᶠ[𝓝 t₂] fun t => σ (1 * t + -t₂) :=
        Filter.mem_of_superset (hJψ.mem_nhds ht₂ψ) fun r hr => (hψe hr).symm
      rw [hev.deriv_eq, hσsd t₂ (by rwa [← hpre] at ht₂ψ), hvel]
      simp [hv0]
    obtain ⟨hsub, heq⟩ := S.geodAt_extend hψ ht₂ψ hdom hψt₂ hvelψ
    have htψ : t ∈ Jψ := hJ'
    refine ⟨hsub htψ, ?_, ?_⟩
    · rw [← heq htψ]; exact hψs t htψ
    · rw [← heq htψ]; simp only [ψ, e.right_inv (htgt _ hJ')]; rfl
  refine ⟨e, he, W, hWo, h0W, fun q hq => ⟨(hrep q hq).1, (hrep q hq).2.1⟩, ?_⟩
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (M.flowGeod (G q)).1) W := by
    have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G W :=
      ((contDiffOn_snd.sub contDiffOn_const).prodMk (hst.comp contDiffOn_fst fun q hq => hq.1.1)).mono
        subset_rfl
    exact contDiffOn_fst.comp (LorentzMetric.contDiffOn_flowGeod.comp hGs fun q hq => hq.2)
      (fun _ _ => mem_univ _)
  exact hsmooth.congr fun q hq => (hrep q hq).2.2

/-- Smoothness at a good point transfers to any chart containing the point. -/
theorem goodPtP_chart {p : P → X} {v : P → E} {q : P × ℝ} (hq : S.GoodPtP p v q)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hqe : S.geodAt (p q.1) (v q.1) q.2 ∈ e.source) :
    ∃ W : Set (P × ℝ), IsOpen W ∧ q ∈ W ∧
      (∀ q' ∈ W, q'.2 ∈ S.geodDom (p q'.1) (v q'.1) ∧ S.geodAt (p q'.1) (v q'.1) q'.2 ∈ e.source) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => e (S.geodAt (p q'.1) (v q'.1) q'.2)) W := by
  obtain ⟨e', he', W, hW, hqW, hmem, hsm⟩ := hq
  set c : P × ℝ → X := fun q' => S.geodAt (p q'.1) (v q'.1) q'.2
  have hcc : ContinuousOn c W := fun q' hq' => by
    have h1 : ContinuousAt (fun q'' => e'.symm (e' (c q''))) q' :=
      ContinuousAt.comp (g := e'.symm) (f := fun q'' => e' (c q'')) (x := q')
        (e'.continuousAt_symm (e'.map_source (hmem q' hq').2))
        (hsm.continuousOn.continuousAt (hW.mem_nhds hq'))
    refine (h1.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [hW.mem_nhds hq'] with r hr
    exact (e'.left_inv (hmem r hr).2).symm
  set W₁ := W ∩ c ⁻¹' e.source
  have hW₁ : IsOpen W₁ := hcc.isOpen_inter_preimage hW e.open_source
  refine ⟨W₁, hW₁, ⟨hqW, hqe⟩, fun q' hq' => ⟨(hmem q' hq'.1).1, hq'.2⟩, ?_⟩
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => transition e' e (e' (c q'))) W₁ := fun q' hq' =>
    ((transition_contDiffAt he' he (mem_transition_source (hmem q' hq'.1).2 hq'.2)).comp q'
      (hsm.contDiffAt (hW.mem_nhds hq'.1))).contDiffWithinAt
  exact hτ.congr fun q' hq' => (transition_apply_chart (hmem q' hq'.1).2).symm

/-- Chart initial data at time `0` (parameter in `P`). -/
noncomputable def dataPP (e₀ : OpenPartialHomeomorph X E) (z : P → E × E) (s : P) : X :=
  e₀.symm (z s).1

noncomputable def dataVP (e₀ : OpenPartialHomeomorph X E) (z : P → E × E) (s : P) : E :=
  trD e₀ (chartAt E (dataPP e₀ z s)) (dataPP e₀ z s) (z s).2

/-- The chart data at time `0` are realised by the family. -/
theorem data_specP {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X) {z : P → E × E}
    {s : P} (hzt : (z s).1 ∈ e₀.target) :
    (0 : ℝ) ∈ S.geodDom (dataPP e₀ z s) (dataVP e₀ z s) ∧
      S.geodAt (dataPP e₀ z s) (dataVP e₀ z s) 0 ∈ e₀.source ∧
      e₀ (S.geodAt (dataPP e₀ z s) (dataVP e₀ z s) 0) = (z s).1 ∧
      deriv (fun τ => e₀ (S.geodAt (dataPP e₀ z s) (dataVP e₀ z s) τ)) 0 = (z s).2 := by
  obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec (dataPP e₀ z s) (dataVP e₀ z s)
  have hps : dataPP e₀ z s ∈ e₀.source := e₀.map_target hzt
  refine ⟨h0, by rw [hp]; exact hps, by rw [hp]; exact e₀.right_inv hzt, ?_⟩
  have hcd := (S.geodAt_isGeodesic (dataPP e₀ z s) (dataVP e₀ z s)).curveDiffAt S h0
  rw [deriv_chart hcd he₀ (by rw [hp]; exact hps)]
  simp only [rep]
  rw [hv, hp]
  exact trD_inv he₀ (chart_mem_atlas E _) hps (mem_chart_source E _) _

/-- **Smooth geodesic families across charts, parameter in `P`.** -/
theorem geodFamilyP_good {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X)
    {z : P → E × E} {U₀ : Set P} (hU₀ : IsOpen U₀) {s₀ : P} (h0U : s₀ ∈ U₀)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z U₀) (hzt : ∀ s ∈ U₀, (z s).1 ∈ e₀.target) :
    ∀ t ∈ S.geodDom (dataPP e₀ z s₀) (dataVP e₀ z s₀),
      S.GoodPtP (dataPP e₀ z) (dataVP e₀ z) (s₀, t) := by
  set p := dataPP e₀ z
  set v := dataVP e₀ z
  set γ := S.geodAt (p s₀) (v s₀)
  set I := S.geodDom (p s₀) (v s₀)
  have hγ := S.geodAt_isGeodesic (p s₀) (v s₀)
  have hdata : ∀ s ∈ U₀, (0 : ℝ) ∈ S.geodDom (p s) (v s) ∧ S.geodAt (p s) (v s) 0 ∈ e₀.source ∧
      e₀ (S.geodAt (p s) (v s) 0) = (z s).1 ∧
      deriv (fun τ => e₀ (S.geodAt (p s) (v s) τ)) 0 = (z s).2 := fun s hs =>
    S.data_specP he₀ (hzt s hs)
  have h0I : (0 : ℝ) ∈ I := (S.geodAt_spec (p s₀) (v s₀)).1
  have hgood0 : S.GoodPtP p v (s₀, 0) := by
    have hγ0 : γ 0 ∈ e₀.source := (hdata s₀ h0U).2.1
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 h0I (hγ.continuousAt S h0I) hγ0
    exact S.goodPtP_step he₀ hε hsub hse ⟨by linarith, by linarith⟩ hU₀ h0U hz hdata
  refine subset_of_open_closed (A := {t | S.GoodPtP p v (s₀, t)}) hγ.2.1 ?_ ?_ h0I hgood0
  · intro t _ ht
    have hc : ContinuousAt (fun t' : ℝ => (s₀, t')) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hc.preimage_mem_nhds ((S.isOpen_goodPtP p v).mem_nhds ht)
  · intro t₁ ht₁ hfreq
    set e := chartAt E (γ t₁)
    have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht₁ (hγ.continuousAt S ht₁)
      (mem_chart_source E (γ t₁))
    obtain ⟨t₂, hgood, ht₂⟩ := (hfreq.and_eventually
      (isOpen_Ioo.mem_nhds (show t₁ ∈ Ioo (t₁ - ε) (t₁ + ε) from ⟨by linarith, by linarith⟩))).exists
    obtain ⟨W, hW, hqW, hmem, hsm⟩ := S.goodPtP_chart hgood he (hse t₂ ht₂)
    set F : P × ℝ → E := fun q => e (S.geodAt (p q.1) (v q.1) q.2)
    set U₁ : Set P := {s | (s, t₂) ∈ W}
    have hU₁ : IsOpen U₁ := hW.preimage (continuous_id.prodMk continuous_const)
    have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : P => (s, t₂)) U₁ :=
      (contDiffOn_id.prodMk contDiffOn_const)
    have hDF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) W := hsm.fderiv_of_isOpen hW (by simp)
    have hst : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (F (s, t₂), fderiv ℝ F (s, t₂) (0, 1))) U₁ :=
      (hsm.comp hsl fun s hs => hs).prodMk ((hDF.comp hsl fun s hs => hs).clm_apply contDiffOn_const)
    refine S.goodPtP_step he hε hsub hse ht₂ hU₁ hqW hst fun s hs => ⟨(hmem _ hs).1, (hmem _ hs).2,
      rfl, ?_⟩
    have hd : DifferentiableAt ℝ F (s, t₂) :=
      (hsm.contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp)
    exact (hasDerivAt_slice_sndP hd).deriv

/-- **Continuity of the geodesic family** at every parameter of the central domain. -/
theorem continuousAt_geodFamily {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X)
    {z : P → E × E} {U₀ : Set P} (hU₀ : IsOpen U₀) {s₀ : P} (h0U : s₀ ∈ U₀)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z U₀) (hzt : ∀ s ∈ U₀, (z s).1 ∈ e₀.target) {t : ℝ}
    (ht : t ∈ S.geodDom (dataPP e₀ z s₀) (dataVP e₀ z s₀)) :
    (∀ᶠ q in 𝓝 (s₀, t), q.2 ∈ S.geodDom (dataPP e₀ z q.1) (dataVP e₀ z q.1)) ∧
      ContinuousAt (fun q : P × ℝ => S.geodAt (dataPP e₀ z q.1) (dataVP e₀ z q.1) q.2) (s₀, t) := by
  obtain ⟨e, he, W, hW, hqW, hmem, hsm⟩ := S.geodFamilyP_good he₀ hU₀ h0U hz hzt t ht
  refine ⟨Filter.mem_of_superset (hW.mem_nhds hqW) fun q hq => (hmem q hq).1, ?_⟩
  have h1 : ContinuousAt (fun q => e.symm (e (S.geodAt (dataPP e₀ z q.1) (dataVP e₀ z q.1) q.2)))
      (s₀, t) :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (e.map_source (hmem _ hqW).2))
      (hsm.continuousOn.continuousAt (hW.mem_nhds hqW))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hqW] with r hr
  exact (e.left_inv (hmem r hr).2).symm

end LorentzSpacetime

end SingularityLab.Geometry
