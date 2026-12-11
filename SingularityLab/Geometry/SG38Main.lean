import SingularityLab.Geometry.SG38Spec
import SingularityLab.Geometry.SG37Main
import SingularityLab.Geometry.SG35Chart

/-!
# SG-38 general results (P-03 main line, general Q2): actual families in a general `C²` space-time

* `familyDensityC2` (G27): chart-local `C²` regularity of the family reading **and** of its
  `t`-velocity reading at `(0,t)` gives joint `C²` of `(s,t) ↦ famDensity` at `(0,t)`.  The chart may
  depend on `t`.  The proof is local: in that chart, the actual pairing equals the chart expression
  (`S.gA_vel_chart`), so the density is a `C²` composition there.
* `familyUniformCriterion` (G28): chart-local regularity at every `(0,t)`, null base, vanishing first
  order, strictly negative second order, and a future base velocity give a single `δ` such that every
  slice `0 < |s| < δ` is continuous, `C¹`, pointwise timelike, future-directed timelike relative to
  `timeField`, and of negative energy.  The chart may switch with `t`; the future propagation is
  SG-37's G22.
* `normalBaseNullFuture` (G29), `normalFamilyCriterion` (G30), `longitudinalAveraging` (G31),
  `sg38MainRoot`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Slice facts in a chart (reused by G27 and G28) -/

/-- The slice reading `r ↦ e (c p.1 r)` inherits regularity from the joint reading. -/
theorem slice_contDiffAt {e : OpenPartialHomeomorph X E} {c : ℝ → ℝ → X} {p : ℝ × ℝ}
    {n : WithTop ℕ∞} (hF : ContDiffAt ℝ n (famRead e c) p) :
    ContDiffAt ℝ n (fun r => e (c p.1 r)) p.2 := by
  have hl : ContDiffAt ℝ n (fun r : ℝ => ((p.1, r) : ℝ × ℝ)) p.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have h := ContDiffAt.comp (g := famRead e c) (f := fun r : ℝ => ((p.1, r) : ℝ × ℝ)) p.2 hF hl
  exact h

/-- The slice through `p` is continuous at `p.2` when the joint reading is continuous at `p` and
the family stays in the chart source near `p`. -/
theorem slice_continuousAt {e : OpenPartialHomeomorph X E} {c : ℝ → ℝ → X} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 (famRead e c) p) (hsrc : ∀ᶠ q in 𝓝 p, c q.1 q.2 ∈ e.source) :
    ContinuousAt (c p.1) p.2 := by
  have hline : Tendsto (fun r : ℝ => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.tendsto
  have hsl : ∀ᶠ r in 𝓝 p.2, c p.1 r ∈ e.source := hline.eventually hsrc
  have hp : c p.1 p.2 ∈ e.source := hsrc.self_of_nhds
  have hFs : ContinuousAt (fun r => e (c p.1 r)) p.2 := (slice_contDiffAt hF).continuousAt
  have hsym : ContinuousAt (fun r => e.symm (e (c p.1 r))) p.2 :=
    ContinuousAt.comp (g := e.symm) (f := fun r => e (c p.1 r)) (x := p.2)
      (e.continuousAt_symm (e.map_source hp)) hFs
  exact hsym.congr_of_eventuallyEq (hsl.mono fun r hr => (e.left_inv hr).symm)

/-- In a chart containing the family near `p`, the actual density is the chart expression. -/
theorem famDensity_eq_chart (S : LorentzSpacetimeC2 E X) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {c : ℝ → ℝ → X} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 1 (famRead e c) p)
    (hsrc : ∀ᶠ q in 𝓝 p, c q.1 q.2 ∈ e.source) :
    famDensity S c p.1 p.2 =
      (S.metric e he).g (famRead e c p) (famVelRead e c p) (famVelRead e c p) := by
  have hp : c p.1 p.2 ∈ e.source := hsrc.self_of_nhds
  have hd : DifferentiableAt ℝ (fun r => e (c p.1 r)) p.2 :=
    (slice_contDiffAt hF).differentiableAt (by norm_num)
  have hcd : CurveDiffAt (E := E) (c p.1) p.2 :=
    curveDiffAt_of_chart (slice_continuousAt hF hsrc) he hp hd
  rw [famDensity, S.gA_vel_chart hcd he hp]
  rfl

/-- The slice through `p` is an actual `C¹` curve at `p.2`. -/
theorem slice_c1 {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {c : ℝ → ℝ → X}
    {p : ℝ × ℝ} (hF : ContDiffAt ℝ 1 (famRead e c) p)
    (hsrc : ∀ᶠ q in 𝓝 p, c q.1 q.2 ∈ e.source) : C1CurveAt (E := E) (c p.1) p.2 := by
  have hct := slice_continuousAt hF hsrc
  exact ⟨hct, contDiffAt_pref_of_chart hct he hsrc.self_of_nhds (slice_contDiffAt hF)⟩

/-! ### G27: joint `C²` of the actual density -/

/-- The actual density is `C²` at every point where the family is chart-`C²` (reading and
`t`-velocity reading) in some atlas chart. -/
theorem famDensity_contDiffAt_of_chart (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {c : ℝ → ℝ → X} {p : ℝ × ℝ}
    (hsrc : ∀ᶠ q in 𝓝 p, c q.1 q.2 ∈ e.source) (hread : ContDiffAt ℝ 2 (famRead e c) p)
    (hvel : ContDiffAt ℝ 2 (famVelRead e c) p) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => famDensity S c q.1 q.2) p := by
  have hUt : famRead e c p ∈ (S.metric e he).U := by
    rw [S.domain e he]; exact e.map_source hsrc.self_of_nhds
  have hchart : ContDiffAt ℝ 2 (fun q : ℝ × ℝ =>
      (S.metric e he).g (famRead e c q) (famVelRead e c q) (famVelRead e c q)) p :=
    ((((S.metric e he).c2.contDiffAt ((S.metric e he).isOpen_U.mem_nhds hUt)).comp
      p hread).clm_apply hvel).clm_apply hvel
  refine hchart.congr_of_eventuallyEq ?_
  filter_upwards [hread.eventually (by norm_num), hsrc.eventually_nhds] with q hq2 hqs
  exact famDensity_eq_chart S he (hq2.of_le (by norm_num)) hqs

/-- **G27.** -/
theorem familyDensityC2 (S : LorentzSpacetimeC2 E X) : FamilyDensityC2 S := by
  intro c t hfam
  obtain ⟨e, he, hsrc, hread, hvel⟩ := hfam
  exact famDensity_contDiffAt_of_chart S he hsrc hread hvel

/-! ### G28: the uniform criterion for actual families (cross-chart) -/

/-- **G28.**  Chart-local regularity at every `(0,t)` (the chart may depend on `t`), null base,
vanishing first order, strictly negative second order and a future base velocity at `t = 0` give one
`δ` for which every slice `0 < |s| < δ` is an actual `C¹` future-directed timelike curve on `[0,b]`
with negative energy.  The time orientation enters only through `timeField` (SG-37 G22 for the
propagation, `isFutureVecC2_iff_chart` at the start). -/
theorem familyUniformCriterion (S : LorentzSpacetimeC2 E X) : FamilyUniformCriterion S := by
  intro c b hb hreg hnull hfirst hsecond hfut
  -- (1) uniform sign of the density (SG-37 G23 + G27)
  obtain ⟨δ₁, hδ₁, hD⟩ := SG37Spec.uniformSecondOrderSign (fun s t => famDensity S c s t) b
    hb.le (fun t ht => familyDensityC2 S c t (hreg t ht)) hnull hfirst hsecond
  -- (2) a box on which the family is chart-`C²` (charts may vary from point to point)
  set O : Set (ℝ × ℝ) := {p | ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    (∀ᶠ q in 𝓝 p, c q.1 q.2 ∈ e.source) ∧ ContDiffAt ℝ 2 (famRead e c) p ∧
    ContDiffAt ℝ 2 (famVelRead e c) p} with hO_def
  have hOopen : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨e, he, hs, hr, hv⟩ := hp
    filter_upwards [hs.eventually_nhds, hr.eventually (by norm_num), hv.eventually (by norm_num)]
      with q h1 h2 h3
    exact ⟨e, he, h1, h2, h3⟩
  have hK : ∀ t ∈ Icc 0 b, ((0 : ℝ), t) ∈ O := fun t ht => hreg t ht
  obtain ⟨δ₂, hδ₂, hbox⟩ := SG35Chart.exists_box hOopen hb.le hK
  -- (3) the start: the pairing in the chart of `(0,0)` stays negative for small `s`
  obtain ⟨e₀, he₀, hs₀, hr₀, hv₀⟩ := hreg 0 ⟨le_rfl, hb.le⟩
  have hline0 : Tendsto (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.tendsto
  set f : ℝ → ℝ := fun s => (S.metric e₀ he₀).g (famRead e₀ c (s, 0))
    (S.timeField e₀ he₀ (famRead e₀ c (s, 0))) (famVelRead e₀ c (s, 0)) with hf_def
  have hx0 : c 0 0 ∈ e₀.source := hs₀.self_of_nhds
  have hU0 : famRead e₀ c ((0 : ℝ), (0 : ℝ)) ∈ e₀.target := e₀.map_source hx0
  have hfc : ContinuousAt f 0 := by
    have hR : ContinuousAt (fun s : ℝ => famRead e₀ c (s, 0)) 0 :=
      ContinuousAt.comp (g := famRead e₀ c) (f := fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (x := 0)
        hr₀.continuousAt (Continuous.prodMk continuous_id continuous_const).continuousAt
    have hV : ContinuousAt (fun s : ℝ => famVelRead e₀ c (s, 0)) 0 :=
      ContinuousAt.comp (g := famVelRead e₀ c) (f := fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ))
        (x := 0) hv₀.continuousAt (Continuous.prodMk continuous_id continuous_const).continuousAt
    have hG : ContinuousAt (S.metric e₀ he₀).g (famRead e₀ c ((0 : ℝ), (0 : ℝ))) :=
      (S.metric e₀ he₀).c2.continuousOn.continuousAt
        ((S.metric e₀ he₀).isOpen_U.mem_nhds (by rw [S.domain e₀ he₀]; exact hU0))
    have hT : ContinuousAt (S.timeField e₀ he₀) (famRead e₀ c ((0 : ℝ), (0 : ℝ))) :=
      (S.timeField_cont e₀ he₀).continuousAt (e₀.open_target.mem_nhds hU0)
    exact ((hG.comp_of_eq hR rfl).clm_apply (hT.comp_of_eq hR rfl)).clm_apply hV
  have hc10 : C1CurveAt (E := E) (c 0) 0 :=
    slice_c1 (p := ((0 : ℝ), (0 : ℝ))) he₀ (hr₀.of_le (by norm_num)) hs₀
  have hcd0 : CurveDiffAt (E := E) (c 0) 0 := ⟨hc10.1, hc10.2.differentiableAt (by norm_num)⟩
  have hv0 : vel (E := E) (c 0) 0 ≠ 0 := by
    intro h
    have h' := hfut
    unfold LorentzSpacetimeC2.IsFutureVecC2 at h'
    rw [h] at h'
    simp at h'
  have hf0 : f 0 < 0 := by
    have hnn : (S.met (c 0 0)).g (chartAt E (c 0 0) (c 0 0)) (vel (c 0) 0) (vel (c 0) 0) ≤ 0 :=
      (hnull 0 ⟨le_rfl, hb.le⟩).le
    have h := (S.isFutureVecC2_iff_chart hnn hv0 he₀ hx0).1 hfut
    have htr : trD (chartAt E (c 0 0)) e₀ (c 0 0) (vel (c 0) 0) = famVelRead e₀ c (0, 0) := by
      show _ = deriv (fun r => e₀ (c 0 r)) 0
      rw [deriv_chart hcd0 he₀ hx0]
      rfl
    rw [htr] at h
    exact h
  have hstart : ∀ᶠ s in 𝓝 (0 : ℝ), f s < 0 ∧ (∀ᶠ q in 𝓝 ((s, (0 : ℝ)) : ℝ × ℝ),
      c q.1 q.2 ∈ e₀.source) ∧ ContDiffAt ℝ 2 (famRead e₀ c) (s, 0) :=
    (hfc.eventually (gt_mem_nhds hf0)).and
      (hline0.eventually (hs₀.eventually_nhds.and (hr₀.eventually (by norm_num))))
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.eventually_nhds_iff.1 hstart
  -- assemble with `δ = min (min δ₁ δ₂) δ₃`
  refine ⟨min (min δ₁ δ₂) δ₃, hb, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun s hs hs0 => ?_⟩
  have hsabs : |s| < min (min δ₁ δ₂) δ₃ := abs_lt.2 ⟨hs.1, hs.2⟩
  have hs1 : |s| < δ₁ := lt_of_lt_of_le hsabs ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s| < δ₂ := lt_of_lt_of_le hsabs ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : |s| < δ₃ := lt_of_lt_of_le hsabs (min_le_right _ _)
  have hboxs : ∀ t ∈ Icc 0 b, ((s, t) : ℝ × ℝ) ∈ O := fun t ht =>
    hbox s (abs_le.1 hs2.le) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) (c s) t := by
    intro t ht
    obtain ⟨e, he, hsr, hr, _⟩ := hboxs t ht
    exact slice_c1 (p := (s, t)) he (hr.of_le (by norm_num)) hsr
  have hcontD : ∀ t ∈ Icc 0 b, ContinuousAt (fun r => famDensity S c s r) t := by
    intro t ht
    obtain ⟨e, he, hsr, hr, hv⟩ := hboxs t ht
    have h := (famDensity_contDiffAt_of_chart S he hsr hr hv).continuousAt
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ => famDensity S c q.1 q.2)
      (f := fun r : ℝ => ((s, r) : ℝ × ℝ)) (x := t) h
      (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hneg : ∀ t ∈ Icc 0 b, famDensity S c s t < 0 := fun t ht => hD s hs0 hs1 t ht
  have htime : IsPointwiseTimelikeOn S (c s) 0 b := fun t ht => hneg t ht
  -- future at the start
  obtain ⟨hfs, hsq, hrq⟩ := hball₃ (by rw [Real.dist_eq, sub_zero]; exact hs3)
  have hxs : c s 0 ∈ e₀.source := hsq.self_of_nhds
  have hc1s : C1CurveAt (E := E) (c s) 0 :=
    slice_c1 (p := (s, 0)) he₀ (hrq.of_le (by norm_num)) hsq
  have hcds : CurveDiffAt (E := E) (c s) 0 := ⟨hc1s.1, hc1s.2.differentiableAt (by norm_num)⟩
  have h0b : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hneg0 : (S.met (c s 0)).g (chartAt E (c s 0) (c s 0)) (vel (c s) 0) (vel (c s) 0) < 0 :=
    hneg 0 h0b
  have hvs : vel (E := E) (c s) 0 ≠ 0 := by
    intro h; rw [h] at hneg0; simp at hneg0
  have hfut0 : S.IsFutureVecC2 (c s 0) (vel (c s) 0) := by
    rw [S.isFutureVecC2_iff_chart hneg0.le hvs he₀ hxs]
    have htr : trD (chartAt E (c s 0)) e₀ (c s 0) (vel (c s) 0) = famVelRead e₀ c (s, 0) := by
      show _ = deriv (fun r => e₀ (c s r)) 0
      rw [deriv_chart hcds he₀ hxs]
      rfl
    rw [htr]
    exact hfs
  have hFT : S.IsFutureTimelikeC1On (c s) 0 b :=
    SG37Spec.chordTimelikeOfDensity S (c s) b hb hc1 htime hfut0
  refine ⟨fun t ht => (hc1 t ht).1.continuousWithinAt, hc1, htime, hFT, ?_⟩
  -- negative energy
  have hcontOn : ContinuousOn (fun r => famDensity S c s r) (Icc 0 b) :=
    fun t ht => (hcontD t ht).continuousWithinAt
  have hpos : 0 < ∫ t in (0 : ℝ)..b, -famDensity S c s t := by
    refine intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hb
    · exact (hcontOn.neg).intervalIntegrable_of_Icc hb.le
    · exact neg_pos.2 (hneg t (Ioo_subset_Icc_self ht))
  rw [intervalIntegral.integral_neg] at hpos
  show (1 : ℝ) / 2 * ∫ t in (0 : ℝ)..b, famDensity S c s t < 0
  linarith

/-! ### G29: null base and future base from the surface and the geodesic -/

/-- **G29.** -/
theorem normalBaseNullFuture (S : LorentzSpacetimeC2 E X) : NormalBaseNullFuture S := by
  intro d σ ℓ u₀ hσ
  obtain ⟨h0dom, h0pt, h0vel, hmax, -⟩ := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  have hgeo := hmax.1
  have hp : normalGeo S σ ℓ u₀ 0 = σ u₀ := h0pt
  have hv : vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ := h0vel
  refine ⟨fun t ht => ?_, fun hfutℓ => ?_⟩
  · have hconst : S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
        (vel (normalGeo S σ ℓ u₀)) t = S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
        (vel (normalGeo S σ ℓ u₀)) 0 := hgeo.gA_vel_const S ht h0dom
    rw [hconst]
    show (S.met (normalGeo S σ ℓ u₀ 0)).g (chartAt E (normalGeo S σ ℓ u₀ 0)
      (normalGeo S σ ℓ u₀ 0)) (vel (normalGeo S σ ℓ u₀) 0) (vel (normalGeo S σ ℓ u₀) 0) = 0
    rw [hv, hp]
    exact (hσ.2.2.2.2.1.self_of_nhds).1
  · rw [hv, hp]
    exact hfutℓ

/-! ### G30: the criterion for families based on the null normal geodesic -/

/-- **G30.** -/
theorem normalFamilyCriterion (S : LorentzSpacetimeC2 E X) : NormalFamilyCriterion S := by
  intro d σ ℓ u₀ w b c hb hσ hfutℓ hdom hbase hstart hend hreg hfirst hsecond
  obtain ⟨hnullγ, hfutγ⟩ := normalBaseNullFuture S d σ ℓ u₀ hσ
  have hnull : ∀ t ∈ Icc 0 b, famDensity S c 0 t = 0 := by
    intro t ht
    rw [famDensity, hbase]
    exact hnullγ t (hdom ht)
  have hfut : S.IsFutureVecC2 (c 0 0) (vel (c 0) 0) := by
    rw [hbase]; exact hfutγ hfutℓ
  obtain ⟨δ, hconn⟩ := familyUniformCriterion S c b hb hreg hnull hfirst hsecond hfut
  exact ⟨δ, hconn, fun t _ => by rw [hbase], fun s _ => ⟨hstart s, hend s⟩⟩

/-! ### G31: the averaging mechanism of longitudinal corrections -/

/-- **G31.** -/
theorem longitudinalAveraging : LongitudinalAveraging := by
  refine ⟨fun Q b hb hQ _ => ?_, fun Q ν ν' b hb hQc hν'c hder h0 hbν hpos => ?_⟩
  · set A : ℝ := (∫ r in (0 : ℝ)..b, Q r) / b with hA
    refine ⟨fun t => (∫ r in (0 : ℝ)..t, (Q r - A)) / 4, by simp, ?_, fun t => ?_⟩
    · show (∫ r in (0 : ℝ)..b, (Q r - A)) / 4 = 0
      rw [intervalIntegral.integral_sub (hQ.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hA]
      simp only [sub_zero, smul_eq_mul]
      field_simp
      ring
    · have hc : Continuous fun r => Q r - A := hQ.sub continuous_const
      have h : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, (Q r - A)) (Q t - A) t :=
        (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
      exact h.div_const 4
  · by_contra hcon
    push Not at hcon
    have hFTC : ∫ r in (0 : ℝ)..b, ν' r = ν b - ν 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hder x (by rwa [uIcc_of_le hb.le] at hx))
        (hν'c.intervalIntegrable_of_Icc hb.le)
    have hcont : ContinuousOn (fun r => Q r - 4 * ν' r) (Icc 0 b) :=
      hQc.sub (continuousOn_const.mul hν'c)
    have hneg : 0 < ∫ r in (0 : ℝ)..b, -(Q r - 4 * ν' r) := by
      refine intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hb
      · exact (hcont.neg).intervalIntegrable_of_Icc hb.le
      · exact neg_pos.2 (hcon x (Ioo_subset_Icc_self hx))
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_sub (hQc.intervalIntegrable_of_Icc hb.le)
        ((hν'c.intervalIntegrable_of_Icc hb.le).const_mul 4),
      intervalIntegral.integral_const_mul, hFTC, h0, hbν] at hneg
    linarith

/-- **SG-38 main root.** -/
theorem sg38MainRoot (S : LorentzSpacetimeC2 E X) : SG38MainRoot S :=
  ⟨familyDensityC2 S, familyUniformCriterion S, normalBaseNullFuture S, normalFamilyCriterion S,
    longitudinalAveraging⟩

end General

end SG38Spec

end SingularityLab.Geometry
