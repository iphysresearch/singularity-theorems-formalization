import SingularityLab.Geometry.NullNonMax

/-!
# SG-02 closeout 6a: smooth families of space-time geodesics; realisation of Jacobi fields

For initial data `z(s) = (x(s), w(s))` depending smoothly on `s` in a chart `e₀` at time `0`, the
maximal space-time geodesics `c(s,·) = geodAt(p(s), v(s))` form a **smooth geodesic family near
`{0} × I`**, where `I` is the whole (maximal) domain of the central geodesic — across charts
(`geodFamily_good`).  The proof chains the `C^∞` chart flow (`GeodesicFlow`) by an open–closed
argument on `I` (`goodPt_step`), using `geodAt_extend` (uniqueness/maximality at any time).

Consequences:

* `geodFamily_jacobi`: the variation field `∂_s c(0,·)` is a Jacobi field along the central
  geodesic on its whole domain, with initial data computed from `z'(0)`;
* `exists_geodesicVariation_of_jacobi` (**realisation**): every Jacobi field along a space-time
  geodesic `γ` (with `0` in its domain) is the variation field of a real geodesic variation, smooth
  in charts on an open set containing `{0} × I`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

theorem geodAt_isGeodesic (p : X) (v : E) :
    S.IsSpacetimeGeodesic (S.geodAt p v) (S.geodDom p v) :=
  (S.geodAt_spec p v).2.2.2.1.1

/-- **Extension at any time**: a space-time geodesic meeting the maximal geodesic with the same
position and velocity at some parameter is a restriction of it. -/
theorem geodAt_extend {p : X} {v : E} {ψ : ℝ → X} {J : Set ℝ} (hψ : S.IsSpacetimeGeodesic ψ J)
    {t₂ : ℝ} (ht₂J : t₂ ∈ J) (ht₂ : t₂ ∈ S.geodDom p v) (hx : ψ t₂ = S.geodAt p v t₂)
    (hvel : vel (E := E) ψ t₂ = vel (S.geodAt p v) t₂) :
    J ⊆ S.geodDom p v ∧ EqOn ψ (S.geodAt p v) J := by
  classical
  obtain ⟨h0, hp, hv, ⟨hmax, -⟩, hall⟩ := S.geodAt_spec p v
  set γ := S.geodAt p v
  set I := S.geodDom p v
  have hagree := (hψ.eqOn S hmax ht₂J ht₂ hx hvel).1
  set ψ' : ℝ → X := fun t => if t ∈ I then γ t else ψ t
  have hψ'I : EqOn ψ' γ I := fun t ht => by simp [ψ', ht]
  have hψ'J : EqOn ψ' ψ J := fun t ht => by
    by_cases h : t ∈ I
    · simp only [ψ', h, if_true]; exact (hagree ⟨ht, h⟩).symm
    · simp [ψ', h]
  have hgeo : S.IsSpacetimeGeodesic ψ' (I ∪ J) := by
    refine ⟨hmax.1.union hψ.1, IsPreconnected.union t₂ ht₂ ht₂J hmax.2.1 hψ.2.1,
      ⟨t₂, Or.inr ht₂J⟩, fun t ht => ?_⟩
    rcases ht with ht | ht
    · obtain ⟨e, he, K, htK, hKI, hKe, hK⟩ :=
        (hmax.congr_mono S hmax.1 hmax.2.1 hmax.2.2.1 subset_rfl fun r hr => (hψ'I hr).symm).2.2.2 t ht
      exact ⟨e, he, K, htK, hKI.trans subset_union_left, hKe, hK⟩
    · obtain ⟨e, he, K, htK, hKJ, hKe, hK⟩ :=
        (hψ.congr_mono S hψ.1 hψ.2.1 hψ.2.2.1 subset_rfl fun r hr => (hψ'J hr).symm).2.2.2 t ht
      exact ⟨e, he, K, htK, hKJ.trans subset_union_right, hKe, hK⟩
  have h0' : ψ' 0 = p := by rw [hψ'I h0]; exact hp
  have hv' : vel (E := E) ψ' 0 = v := by
    have hev : ψ' =ᶠ[𝓝 0] γ := Filter.mem_of_superset (hmax.1.mem_nhds h0) hψ'I
    rw [vel_congr hev]; exact hv
  obtain ⟨hsub, -⟩ := hall ψ' (I ∪ J) hgeo (Or.inl h0) h0' hv'
  refine ⟨subset_union_right.trans hsub, fun t ht => ?_⟩
  have := hagree
  by_cases h : t ∈ I
  · exact (hagree ⟨ht, h⟩)
  · exact absurd (hsub (Or.inr ht)) h

/-- `q` is a **good point** of the family `(s,t) ↦ geodAt (p s) (v s) t`: near `q` the family is
defined and, in some atlas chart, `C^∞`. -/
def GoodPt (p : ℝ → X) (v : ℝ → E) (q : ℝ × ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X E) (_he : e ∈ atlas E X) (W : Set (ℝ × ℝ)), IsOpen W ∧ q ∈ W ∧
    (∀ q' ∈ W, q'.2 ∈ S.geodDom (p q'.1) (v q'.1) ∧ S.geodAt (p q'.1) (v q'.1) q'.2 ∈ e.source) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => e (S.geodAt (p q'.1) (v q'.1) q'.2)) W

theorem isOpen_goodPt (p : ℝ → X) (v : ℝ → E) : IsOpen {q | S.GoodPt p v q} := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨e, he, W, hW, hqW, hmem, hsm⟩
  exact Filter.mem_of_superset (hW.mem_nhds hqW) fun q' hq' => ⟨e, he, W, hW, hq', hmem, hsm⟩

/-- **The chaining step.**  If, in a chart `e` covering the central geodesic near `t₁` and `t₂`,
the state of `c(s,·)` at `t₂` depends smoothly on `s`, then `(0, t₁)` is a good point. -/
theorem goodPt_step {p : ℝ → X} {v : ℝ → E} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {t₁ t₂ ε : ℝ} (hε : 0 < ε)
    (hL : Ioo (t₁ - ε) (t₁ + ε) ⊆ S.geodDom (p 0) (v 0))
    (hLe : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), S.geodAt (p 0) (v 0) t ∈ e.source)
    (ht₂ : t₂ ∈ Ioo (t₁ - ε) (t₁ + ε)) {st : ℝ → E × E} {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    (h0U : (0 : ℝ) ∈ U₀) (hst : ContDiffOn ℝ (⊤ : ℕ∞) st U₀)
    (hst_dom : ∀ s ∈ U₀, t₂ ∈ S.geodDom (p s) (v s) ∧ S.geodAt (p s) (v s) t₂ ∈ e.source ∧
      e (S.geodAt (p s) (v s) t₂) = (st s).1 ∧
      deriv (fun τ => e (S.geodAt (p s) (v s) τ)) t₂ = (st s).2) :
    S.GoodPt p v (0, t₁) := by
  set γ := S.geodAt (p 0) (v 0)
  have hγ := S.geodAt_isGeodesic (p 0) (v 0)
  set M := S.metric e he
  have hg := hγ.chart_Ioo S he hε hL hLe
  -- the base point lies in the flow domain
  have hst0 : st 0 = (e (γ t₂), deriv (fun τ => e (γ τ)) t₂) := by
    obtain ⟨-, -, h1, h2⟩ := hst_dom 0 h0U
    exact Prod.ext h1.symm h2.symm
  obtain ⟨hσ₀, hσ₀d⟩ := hg.comp_affine one_ne_zero t₂
  have hm0 : (0 : ℝ) ∈ (fun r => 1 * r + t₂) ⁻¹' Ioo (t₁ - ε) (t₁ + ε) := by simpa using ht₂
  have hm1 : t₁ - t₂ ∈ (fun r => 1 * r + t₂) ⁻¹' Ioo (t₁ - ε) (t₁ + ε) := by
    simp only [mem_preimage, one_mul, sub_add_cancel]; exact ⟨by linarith, by linarith⟩
  have hbase : (t₁ - t₂, st 0) ∈ M.flowDom := by
    have := (LorentzMetric.flowGeod_eq hσ₀ hm0 hm1).1
    have e1 : e (γ (1 * 0 + t₂)) = e (γ t₂) := by simp
    have e2 : deriv (fun r => e (γ (1 * r + t₂))) 0 = deriv (fun τ => e (γ τ)) t₂ := by
      rw [hσ₀d 0 hm0, one_smul, mul_zero, zero_add]
    rw [e1, e2] at this
    rw [hst0]
    exact this
  -- the open set where the chart flow describes the family
  set G : ℝ × ℝ → ℝ × (E × E) := fun q => (q.2 - t₂, st q.1)
  have hGc : ContinuousOn G (U₀ ×ˢ univ) :=
    (continuous_snd.sub continuous_const).continuousOn.prodMk (hst.continuousOn.comp
      continuous_fst.continuousOn fun q hq => hq.1)
  set W : Set (ℝ × ℝ) := (U₀ ×ˢ univ) ∩ G ⁻¹' M.flowDom
  have hWo : IsOpen W := hGc.isOpen_inter_preimage (hU₀.prod isOpen_univ)
    LorentzMetric.isOpen_flowDom
  have h0W : ((0 : ℝ), t₁) ∈ W := ⟨⟨h0U, mem_univ _⟩, hbase⟩
  -- on `W` the family is the chart flow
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
theorem goodPt_chart {p : ℝ → X} {v : ℝ → E} {q : ℝ × ℝ} (hq : S.GoodPt p v q)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hqe : S.geodAt (p q.1) (v q.1) q.2 ∈ e.source) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ q ∈ W ∧
      (∀ q' ∈ W, q'.2 ∈ S.geodDom (p q'.1) (v q'.1) ∧ S.geodAt (p q'.1) (v q'.1) q'.2 ∈ e.source) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => e (S.geodAt (p q'.1) (v q'.1) q'.2)) W := by
  obtain ⟨e', he', W, hW, hqW, hmem, hsm⟩ := hq
  set c : ℝ × ℝ → X := fun q' => S.geodAt (p q'.1) (v q'.1) q'.2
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

/-- Chart initial data at time `0`. -/
noncomputable def dataP (e₀ : OpenPartialHomeomorph X E) (z : ℝ → E × E) (s : ℝ) : X :=
  e₀.symm (z s).1

noncomputable def dataV (e₀ : OpenPartialHomeomorph X E) (z : ℝ → E × E) (s : ℝ) : E :=
  trD e₀ (chartAt E (dataP e₀ z s)) (dataP e₀ z s) (z s).2

/-- The chart data at time `0` are realised by the family. -/
theorem data_spec {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X) {z : ℝ → E × E}
    {s : ℝ} (hzt : (z s).1 ∈ e₀.target) :
    (0 : ℝ) ∈ S.geodDom (dataP e₀ z s) (dataV e₀ z s) ∧
      S.geodAt (dataP e₀ z s) (dataV e₀ z s) 0 ∈ e₀.source ∧
      e₀ (S.geodAt (dataP e₀ z s) (dataV e₀ z s) 0) = (z s).1 ∧
      deriv (fun τ => e₀ (S.geodAt (dataP e₀ z s) (dataV e₀ z s) τ)) 0 = (z s).2 := by
  obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec (dataP e₀ z s) (dataV e₀ z s)
  have hps : dataP e₀ z s ∈ e₀.source := e₀.map_target hzt
  refine ⟨h0, by rw [hp]; exact hps, by rw [hp]; exact e₀.right_inv hzt, ?_⟩
  have hcd := (S.geodAt_isGeodesic (dataP e₀ z s) (dataV e₀ z s)).curveDiffAt S h0
  rw [deriv_chart hcd he₀ (by rw [hp]; exact hps)]
  simp only [rep]
  rw [hv, hp]
  exact trD_inv he₀ (chart_mem_atlas E _) hps (mem_chart_source E _) _

/-- **Smooth geodesic families across charts.**  For chart initial data `z(s)` smooth in `s`,
every `(0,t)` with `t` in the maximal domain of the central geodesic is a good point. -/
theorem geodFamily_good {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X)
    {z : ℝ → E × E} {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (h0U : (0 : ℝ) ∈ U₀)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z U₀) (hzt : ∀ s ∈ U₀, (z s).1 ∈ e₀.target) :
    ∀ t ∈ S.geodDom (dataP e₀ z 0) (dataV e₀ z 0),
      S.GoodPt (dataP e₀ z) (dataV e₀ z) ((0 : ℝ), t) := by
  set p := dataP e₀ z
  set v := dataV e₀ z
  set γ := S.geodAt (p 0) (v 0)
  set I := S.geodDom (p 0) (v 0)
  have hγ := S.geodAt_isGeodesic (p 0) (v 0)
  -- the data at time `0`, in the chart `e₀`
  have hdata : ∀ s ∈ U₀, (0 : ℝ) ∈ S.geodDom (p s) (v s) ∧ S.geodAt (p s) (v s) 0 ∈ e₀.source ∧
      e₀ (S.geodAt (p s) (v s) 0) = (z s).1 ∧
      deriv (fun τ => e₀ (S.geodAt (p s) (v s) τ)) 0 = (z s).2 := by
    intro s hs
    obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec (p s) (v s)
    have hps : p s ∈ e₀.source := e₀.map_target (hzt s hs)
    refine ⟨h0, by rw [hp]; exact hps, by rw [hp]; exact e₀.right_inv (hzt s hs), ?_⟩
    have hcd := (S.geodAt_isGeodesic (p s) (v s)).curveDiffAt S h0
    rw [deriv_chart hcd he₀ (by rw [hp]; exact hps)]
    simp only [rep]
    rw [hv, hp]
    exact trD_inv he₀ (chart_mem_atlas E _) hps (mem_chart_source E _) _
  have h0I : (0 : ℝ) ∈ I := (S.geodAt_spec (p 0) (v 0)).1
  have hgood0 : S.GoodPt p v ((0 : ℝ), 0) := by
    have hγ0 : γ 0 ∈ e₀.source := (hdata 0 h0U).2.1
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 h0I (hγ.continuousAt S h0I) hγ0
    exact S.goodPt_step he₀ hε hsub hse ⟨by linarith, by linarith⟩ hU₀ h0U hz hdata
  refine subset_of_open_closed (A := {t | S.GoodPt p v ((0 : ℝ), t)}) hγ.2.1 ?_ ?_ h0I hgood0
  · intro t _ ht
    have hc : ContinuousAt (fun t' : ℝ => ((0 : ℝ), t')) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hc.preimage_mem_nhds ((S.isOpen_goodPt p v).mem_nhds ht)
  · intro t₁ ht₁ hfreq
    set e := chartAt E (γ t₁)
    have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht₁ (hγ.continuousAt S ht₁)
      (mem_chart_source E (γ t₁))
    obtain ⟨t₂, hgood, ht₂⟩ := (hfreq.and_eventually
      (isOpen_Ioo.mem_nhds (show t₁ ∈ Ioo (t₁ - ε) (t₁ + ε) from ⟨by linarith, by linarith⟩))).exists
    obtain ⟨W, hW, hqW, hmem, hsm⟩ := S.goodPt_chart hgood he (hse t₂ ht₂)
    set F : ℝ × ℝ → E := fun q => e (S.geodAt (p q.1) (v q.1) q.2)
    set U₁ : Set ℝ := {s | (s, t₂) ∈ W}
    have hU₁ : IsOpen U₁ := hW.preimage (continuous_id.prodMk continuous_const)
    have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, t₂)) U₁ :=
      (contDiffOn_id.prodMk contDiffOn_const)
    have hDF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) W := hsm.fderiv_of_isOpen hW (by simp)
    have hst : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (F (s, t₂), fderiv ℝ F (s, t₂) (0, 1))) U₁ :=
      (hsm.comp hsl fun s hs => hs).prodMk ((hDF.comp hsl fun s hs => hs).clm_apply contDiffOn_const)
    refine S.goodPt_step he hε hsub hse ht₂ hU₁ hqW hst fun s hs => ⟨(hmem _ hs).1, (hmem _ hs).2,
      rfl, ?_⟩
    have hd : DifferentiableAt ℝ F (s, t₂) :=
      (hsm.contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp)
    exact (hasDerivAt_slice_snd hd).deriv

/-! ### Variation fields of geodesic families are Jacobi fields; realisation -/

/-- The variation field `∂_s c(0,t)` (preferred chart). -/
noncomputable def varField (c : ℝ × ℝ → X) (t : ℝ) : E := vel (fun s => c (s, t)) 0

theorem rep_congr_curve {e : OpenPartialHomeomorph X E} {γ₁ γ₂ : ℝ → X} {V : ℝ → E} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝 t] γ₂) : rep e γ₁ V =ᶠ[𝓝 t] rep e γ₂ V :=
  h.mono fun r hr => by simp only [rep, hr]

theorem covDA_congr_curve {γ₁ γ₂ : ℝ → X} {V : ℝ → E} {s : ℝ} (h : γ₁ =ᶠ[𝓝 s] γ₂) :
    S.covDA γ₁ V s = S.covDA γ₂ V s := by
  have e1 : γ₁ s = γ₂ s := h.self_of_nhds
  simp only [covDA]
  rw [e1]
  exact LorentzMetric.covD_congr (h.mono fun r hr => by simp only [hr]) (rep_congr_curve h)

/-- Along-curve objects only depend on the germ of the curve. -/
theorem JacobiAt.congr_curve {γ₁ γ₂ : ℝ → X} {J : ℝ → E} {t : ℝ} (h : γ₁ =ᶠ[𝓝 t] γ₂)
    (hJ : S.JacobiAt γ₁ J t) : S.JacobiAt γ₂ J t := by
  have e1 : γ₁ t = γ₂ t := h.self_of_nhds
  have hcovev : S.covDA γ₁ J =ᶠ[𝓝 t] S.covDA γ₂ J :=
    h.eventuallyEq_nhds.mono fun r hr => S.covDA_congr_curve hr
  obtain ⟨h1, h2, h3⟩ := hJ
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; exact h1.congr_of_eventuallyEq (rep_congr_curve h).symm
  · rw [← e1]
    exact h2.congr_of_eventuallyEq ((rep_congr_curve h).symm.trans (rep_congr hcovev).symm)
  · rw [← S.covDA_congr_curve h, ← S.covDA_congr hcovev]
    have hr : S.riemA γ₂ J (vel γ₂) (vel γ₂) t = S.riemA γ₁ J (vel γ₁) (vel γ₁) t := by
      simp only [riemA, e1, vel_congr h]
    rw [hr]; exact h3

/-- In a good chart box, the chart representative of the family is a geodesic variation. -/
theorem isGeodesicVariation_of_box {p : ℝ → X} {v : ℝ → E} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hmem : ∀ q ∈ W, q.2 ∈ S.geodDom (p q.1) (v q.1) ∧ S.geodAt (p q.1) (v q.1) q.2 ∈ e.source)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => e (S.geodAt (p q.1) (v q.1) q.2)) W) :
    (S.metric e he).IsGeodesicVariation (fun q => e (S.geodAt (p q.1) (v q.1) q.2)) W := by
  refine ⟨hW, fun q hq => (hsm.contDiffAt (hW.mem_nhds hq)).of_le (WithTop.coe_le_coe.2 le_top),
    fun q hq => by rw [S.domain]; exact e.map_source (hmem q hq).2, fun q hq => ?_⟩
  obtain ⟨s, t⟩ := q
  -- a small interval around `t` inside the slice of `W`
  have hsl : IsOpen {τ | (s, τ) ∈ W} := hW.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hsl t hq
  set K := Ioo (t - ε) (t + ε)
  have hK : ∀ τ ∈ K, (s, τ) ∈ W := fun τ hτ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  have hgeo := (S.geodAt_isGeodesic (p s) (v s)).chart S he isOpen_Ioo isPreconnected_Ioo ⟨t, htK⟩
    (fun τ hτ => (hmem _ (hK τ hτ)).1) (fun τ hτ => (hmem _ (hK τ hτ)).2)
  exact hgeo.hasDerivAt_deriv t htK

/-- **Variation fields of smooth geodesic families are Jacobi fields** (on the whole domain of the
central geodesic, across charts), with initial data read off from `z'(0)` in the chart `e₀`. -/
theorem geodFamily_jacobi {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X)
    {z : ℝ → E × E} {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (h0U : (0 : ℝ) ∈ U₀)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z U₀) (hzt : ∀ s ∈ U₀, (z s).1 ∈ e₀.target) :
    S.IsJacobiAlong (S.geodAt (dataP e₀ z 0) (dataV e₀ z 0))
        (varField fun q => S.geodAt (dataP e₀ z q.1) (dataV e₀ z q.1) q.2)
        (S.geodDom (dataP e₀ z 0) (dataV e₀ z 0)) ∧
      rep e₀ (S.geodAt (dataP e₀ z 0) (dataV e₀ z 0))
          (varField fun q => S.geodAt (dataP e₀ z q.1) (dataV e₀ z q.1) q.2) 0 =
        deriv (fun s => (z s).1) 0 ∧
      rep e₀ (S.geodAt (dataP e₀ z 0) (dataV e₀ z 0))
          (S.covDA (S.geodAt (dataP e₀ z 0) (dataV e₀ z 0))
            (varField fun q => S.geodAt (dataP e₀ z q.1) (dataV e₀ z q.1) q.2)) 0 =
        (S.metric e₀ he₀).covD (fun s => (z s).1) (fun s => (z s).2) 0 := by
  set p := dataP e₀ z
  set v := dataV e₀ z
  set c : ℝ × ℝ → X := fun q => S.geodAt (p q.1) (v q.1) q.2
  set γ := S.geodAt (p 0) (v 0)
  set I := S.geodDom (p 0) (v 0)
  have hγ := S.geodAt_isGeodesic (p 0) (v 0)
  have hgood := S.geodFamily_good he₀ hU₀ h0U hz hzt
  -- local Jacobi property and chart description of the variation field
  have hloc : ∀ t ∈ I, ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X), γ t ∈ e.source →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ ((0 : ℝ), t) ∈ W ∧
        (S.metric e he).IsGeodesicVariation (fun q => e (c q)) W ∧
        (∀ q ∈ W, q.2 ∈ S.geodDom (p q.1) (v q.1) ∧ c q ∈ e.source) ∧
        ∀ τ, ((0 : ℝ), τ) ∈ W → rep e γ (varField c) τ = deriv (fun s => e (c (s, τ))) 0 := by
    intro t ht e he hte
    obtain ⟨W, hW, htW, hmem, hsm⟩ := S.goodPt_chart (hgood t ht) he hte
    have hvar := S.isGeodesicVariation_of_box he hW hmem hsm
    refine ⟨W, hW, htW, hvar, hmem, fun τ hτ => ?_⟩
    -- the `s`-curve is a differentiable curve
    have hFd := hvar.differentiableAt hτ
    have hsd : HasDerivAt (fun s => e (c (s, τ))) (fderiv ℝ (fun q => e (c q)) (0, τ) (1, 0)) 0 :=
      hasDerivAt_slice_fst hFd
    have hcont : ContinuousAt (fun s => c (s, τ)) 0 := by
      have h1 : ContinuousAt (fun s => e.symm (e (c (s, τ)))) 0 :=
        ContinuousAt.comp (g := e.symm) (f := fun s => e (c (s, τ))) (x := 0)
          (e.continuousAt_symm (e.map_source (hmem _ hτ).2)) hsd.continuousAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hvar.eventually_mem_fst hτ] with s hs
      exact (e.left_inv (hmem _ hs).2).symm
    have hcd : CurveDiffAt (E := E) (fun s => c (s, τ)) 0 :=
      curveDiffAt_of_chart hcont he (hmem _ hτ).2 hsd.differentiableAt
    have := deriv_chart hcd he (hmem _ hτ).2
    rw [this]
    rfl
  have hJac : S.IsJacobiAlong γ (varField c) I := by
    intro t ht
    obtain ⟨W, hW, htW, hvar, hmem, hrep⟩ := hloc t ht (chart_mem_atlas E (γ t))
      (mem_chart_source E (γ t))
    set K : Set ℝ := {τ | ((0 : ℝ), τ) ∈ W}
    have hKo : IsOpen K := hW.preimage (continuous_const.prodMk continuous_id)
    have hKI : K ⊆ I := fun τ hτ => (hmem _ hτ).1
    have hJc := hvar.isJacobiField
    have hJc' : (S.metric _ (chart_mem_atlas E (γ t))).IsJacobiField
        (fun τ => chartAt E (γ t) (γ τ)) (rep (chartAt E (γ t)) γ (varField c)) K :=
      hJc.congr hKo fun τ hτ => (hrep τ hτ).symm
    exact ((S.isJacobiAlong_iff_chart hγ hKo hKI _ fun τ hτ => (hmem _ hτ).2).2 hJc') t htW
  refine ⟨hJac, ?_, ?_⟩
  · have h0I : (0 : ℝ) ∈ I := (S.geodAt_spec (p 0) (v 0)).1
    have hγ0 : γ 0 ∈ e₀.source := (S.data_spec he₀ (hzt 0 h0U)).2.1
    obtain ⟨W, hW, h0W, hvar, hmem, hrep⟩ := hloc 0 h0I he₀ hγ0
    rw [hrep 0 h0W]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU₀.mem_nhds h0U] with s hs
    have hp := (S.geodAt_spec (p s) (v s)).2.1
    simp only [c, hp]
    exact e₀.right_inv (hzt s hs)
  · have h0I : (0 : ℝ) ∈ I := (S.geodAt_spec (p 0) (v 0)).1
    have hγ0 : γ 0 ∈ e₀.source := (S.data_spec he₀ (hzt 0 h0U)).2.1
    obtain ⟨W, hW, h0W, hvar, hmem, hrep⟩ := hloc 0 h0I he₀ hγ0
    have hcd := hγ.curveDiffAt S h0I
    rw [S.rep_covDA hcd (hJac 0 h0I).1 he₀ hγ0]
    -- pass to the chart variation and use `D_t∂_s = D_s∂_t`
    have hevV : rep e₀ γ (varField c) =ᶠ[𝓝 0] fun τ => deriv (fun s => e₀ (c (s, τ))) 0 :=
      (hvar.eventually_mem_snd h0W).mono fun τ hτ => hrep τ hτ
    have hevγ : (fun τ => e₀ (γ τ)) =ᶠ[𝓝 0] fun τ => e₀ (c (0, τ)) := Filter.EventuallyEq.rfl
    rw [LorentzMetric.covD_congr hevγ hevV, hvar.covD_variation_symm h0W]
    refine LorentzMetric.covD_congr ?_ ?_
    · filter_upwards [hU₀.mem_nhds h0U] with s hs
      exact (S.data_spec he₀ (hzt s hs)).2.2.1
    · filter_upwards [hU₀.mem_nhds h0U] with s hs
      exact (S.data_spec he₀ (hzt s hs)).2.2.2

/-- **Realisation of Jacobi fields by geodesic variations.**  Every Jacobi field `J` along a
space-time geodesic `γ : I → X` (`0 ∈ I`; no chart condition) is the variation field of a real
geodesic variation `c`: an open set `O ⊇ {0} × I`, every slice `c(s,·)` a space-time geodesic, `c`
`C^∞` in charts near every point of `O` (chart representatives are `IsGeodesicVariation`s),
`c(0,·) = γ` and `∂_s c(0,·) = J` on `I`. -/
theorem exists_geodesicVariation_of_jacobi {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (h0 : (0 : ℝ) ∈ I) {J : ℝ → E}
    (hJ : S.IsJacobiAlong γ J I) :
    ∃ (c : ℝ × ℝ → X) (O : Set (ℝ × ℝ)), IsOpen O ∧ (∀ t ∈ I, ((0 : ℝ), t) ∈ O) ∧
      (∀ t ∈ I, c (0, t) = γ t) ∧
      (∀ q ∈ O, ∃ K : Set ℝ, q.2 ∈ K ∧ S.IsSpacetimeGeodesic (fun t => c (q.1, t)) K) ∧
      (∀ q ∈ O, ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (W : Set (ℝ × ℝ)),
        IsOpen W ∧ q ∈ W ∧ (∀ q' ∈ W, c q' ∈ e.source) ∧
        (S.metric e he).IsGeodesicVariation (fun q' => e (c q')) W) ∧
      ∀ t ∈ I, varField c t = J t := by
  classical
  set e₀ := chartAt E (γ 0)
  have he₀ : e₀ ∈ atlas E X := chart_mem_atlas E (γ 0)
  have hγ0 : γ 0 ∈ e₀.source := mem_chart_source E (γ 0)
  set M := S.metric e₀ he₀
  set x₀ := e₀ (γ 0)
  set T₀ := deriv (fun τ => e₀ (γ τ)) 0
  set J₀ := rep e₀ γ J 0
  set P₀ := rep e₀ γ (S.covDA γ J) 0
  set z : ℝ → E × E := fun s => (x₀ + s • J₀, T₀ + s • (P₀ - M.Γ x₀ J₀ T₀))
  set U₀ : Set ℝ := {s | (z s).1 ∈ e₀.target}
  have hzc : Continuous z := by fun_prop
  have hU₀ : IsOpen U₀ := e₀.open_target.preimage (continuous_fst.comp hzc)
  have h0U : (0 : ℝ) ∈ U₀ := by simp [U₀, z, x₀, e₀.map_source hγ0]
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) z U₀ := by fun_prop
  set p := dataP e₀ z
  set v := dataV e₀ z
  -- the central geodesic is `γ`
  have hp0 : p 0 = γ 0 := by simp [p, dataP, z, x₀, e₀.left_inv hγ0]
  have hv0 : v 0 = vel γ 0 := by
    show trD e₀ (chartAt E (p 0)) (p 0) (z 0).2 = _
    rw [hp0, trD_self hγ0]
    simp [z, T₀, vel, e₀]
  obtain ⟨-, -, -, -, hmax⟩ := S.geodAt_spec (p 0) (v 0)
  obtain ⟨hIsub, hIeq⟩ := hmax γ I hγ h0 hp0.symm hv0.symm
  set c : ℝ × ℝ → X := fun q => S.geodAt (p q.1) (v q.1) q.2
  have hgood := S.geodFamily_good he₀ hU₀ h0U hz fun s hs => hs
  obtain ⟨hJac, hV0, hDV0⟩ := S.geodFamily_jacobi he₀ hU₀ h0U hz fun s hs => hs
  set O := {q | S.GoodPt p v q}
  refine ⟨c, O, S.isOpen_goodPt p v, fun t ht => hgood t (hIsub ht), fun t ht => (hIeq ht).symm,
    fun q hq => ⟨S.geodDom (p q.1) (v q.1), ?_, S.geodAt_isGeodesic _ _⟩, fun q hq => ?_, ?_⟩
  · obtain ⟨e, he, W, hW, hqW, hmem, -⟩ := hq
    exact (hmem q hqW).1
  · obtain ⟨e, he, W, hW, hqW, hmem, hsm⟩ := hq
    exact ⟨e, he, W, hW, hqW, fun q' hq' => (hmem q' hq').2,
      S.isGeodesicVariation_of_box he hW hmem hsm⟩
  · -- uniqueness of Jacobi fields along `γ` on `I`
    have hγeq : ∀ t ∈ I, S.geodAt (p 0) (v 0) =ᶠ[𝓝 t] γ := fun t ht =>
      Filter.mem_of_superset (hγ.1.mem_nhds ht) fun r hr => (hIeq hr).symm
    have hJac' : S.IsJacobiAlong γ (varField c) I := fun t ht =>
      JacobiAt.congr_curve S (hγeq t ht) (hJac t (hIsub ht))
    have hz1 : deriv (fun s => (z s).1) 0 = J₀ := by
      have : HasDerivAt (fun s => (z s).1) J₀ 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const J₀).const_add x₀).congr_deriv (by simp)
      exact this.deriv
    have hz2 : M.covD (fun s => (z s).1) (fun s => (z s).2) 0 = P₀ := by
      have h2 : HasDerivAt (fun s => (z s).2) (P₀ - M.Γ x₀ J₀ T₀) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (P₀ - M.Γ x₀ J₀ T₀)).const_add T₀).congr_deriv
          (by simp)
      simp only [LorentzMetric.covD, h2.deriv, hz1]
      simp [z]
    have hrepγ : ∀ (V : ℝ → E), rep e₀ (S.geodAt (p 0) (v 0)) V 0 = rep e₀ γ V 0 := fun V => by
      simp only [rep, (hγeq 0 h0).self_of_nhds]
    have hV0' : varField c 0 = J 0 := by
      have h1 : rep e₀ γ (varField c) 0 = rep e₀ γ J 0 := by rw [← hrepγ, hV0, hz1]
      exact trD_injective (chart_mem_atlas E (γ 0)) he₀ (mem_chart_source E (γ 0)) hγ0 h1
    have hDV0' : S.covDA γ (varField c) 0 = S.covDA γ J 0 := by
      have h1 : rep e₀ γ (S.covDA γ (varField c)) 0 = rep e₀ γ (S.covDA γ J) 0 := by
        have := hDV0
        rw [hz2] at this
        simp only [rep] at this ⊢
        rw [(hγeq 0 h0).self_of_nhds, S.covDA_congr_curve (hγeq 0 h0)] at this
        exact this
      exact trD_injective (chart_mem_atlas E (γ 0)) he₀ (mem_chart_source E (γ 0)) hγ0 h1
    exact IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJac' hJ h0 hV0' hDV0'

end LorentzSpacetime

end SingularityLab.Geometry
