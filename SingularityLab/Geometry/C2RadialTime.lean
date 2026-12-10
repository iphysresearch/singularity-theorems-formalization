import SingularityLab.Geometry.C2RadialEnergy
import SingularityLab.Analysis.ParamIntegral

/-!
# SG-23 §5: proper time of the radial family and negative index ⇒ actually longer curves

* `cone_same_C2`: pointwise Lorentz algebra (re-proved here from the pointwise `Lorentz` lemmas;
  the smooth `Causal` module is not imported).
* `isFutureVecC2_iff_chart`: **chart dictionary** — for a nonzero causal vector, future
  direction in the preferred chart is equivalent to `g(T_e, v_e) < 0` in any atlas chart `e`
  (actual `timeField_compat`; no differentiability of the time field).
* `future_tube`: near `{0} × [a,b]` the slices are timelike and future (continuity in a fixed
  chart, chart dictionary, tube lemma).
* `properTimeProps`, `timelikeSecondVariation : SG23Spec.TimelikeSecondVariation` (uses the
  frozen metric-independent `Analysis.lt_of_deriv2_pos` and the new `s`-only integral tool).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lorentz algebra: two timelike vectors in the same cone test a causal nonzero
vector identically. -/
theorem cone_same_C2 {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {u w v : E} (hu : b u u < 0)
    (hw : b w w < 0) (huw : b u w < 0) (hv : b v v ≤ 0) (hv0 : v ≠ 0) (huv : b u v < 0) :
    b w v < 0 := by
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun l => (1 - l) * b u v + l * b w v
  have hfc : ContinuousOn f (Icc 0 1) := by fun_prop
  have h0 : f 0 ≤ 0 := by simp [f]; linarith
  have h1 : 0 ≤ f 1 := by simp [f]; linarith
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc (zero_le_one) hfc ⟨h0, h1⟩
  set ul : E := (1 - l) • u + l • w
  have hul : b ul ul < 0 := by
    rw [symm_form_comb hb.symm]
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h; simp; exact hu
    · have : 0 < l ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - l), mul_nonneg (sub_nonneg.2 hl.2) hl.1]
  have hperp : b ul v = 0 := by
    simp only [ul, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    simpa [f] using hfl
  have := hb.pos_of_perp_timelike hul hperp hv0
  linarith

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Chart dictionary for future direction** (same `C²` metric and time field). -/
theorem isFutureVecC2_iff_chart {x : X} {v : E} (hv : (S.met x).g (chartAt E x x) v v ≤ 0)
    (hv0 : v ≠ 0) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hx : x ∈ e.source) :
    S.IsFutureVecC2 x v ↔
      (S.metric e he).g (e x) (S.timeField e he (e x)) (trD (chartAt E x) e x v) < 0 := by
  set c := chartAt E x with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E x
  have hxc : x ∈ c.source := mem_chart_source E x
  set b := (S.metric e he).g (e x) with hb_def
  have hb : IsLorentzian b := (S.metric e he).lorentz _ (S.metric_mem_U he hx)
  set D := trD c e x with hD_def
  have hcomp := S.timeField_compat c hc e he (c x) (mem_transition_source hxc hx)
  rw [transition_apply_chart hxc] at hcomp
  have hTc : (S.metric c hc).g (c x) (S.timeField c hc (c x)) (S.timeField c hc (c x)) < 0 :=
    S.timeField_timelike c hc (c x) (c.map_source hxc)
  have hTe : b (S.timeField e he (e x)) (S.timeField e he (e x)) < 0 :=
    S.timeField_timelike e he (e x) (e.map_source hx)
  have hu : b (D (S.timeField c hc (c x))) (D (S.timeField c hc (c x))) < 0 := by
    rw [← S.g_trD hc he hxc hx]; exact hTc
  have hv' : b (D v) (D v) ≤ 0 := by rw [← S.g_trD hc he hxc hx]; exact hv
  have hv0' : D v ≠ 0 := fun h => hv0 (trD_injective hc he hxc hx (h.trans (map_zero D).symm))
  have huw : b (D (S.timeField c hc (c x))) (S.timeField e he (e x)) < 0 := by
    rw [hb.symm]; exact hcomp
  have hfut : S.IsFutureVecC2 x v ↔ b (D (S.timeField c hc (c x))) (D v) < 0 := by
    simp only [IsFutureVecC2, timeVecC2, met]
    rw [S.g_trD hc he hxc hx]
  rw [hfut]
  constructor
  · exact fun h => cone_same_C2 hb hu hTe huw hv' hv0' h
  · exact fun h => cone_same_C2 hb hTe hu (by rw [hb.symm]; exact huw) hv' hv0' h

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

theorem hasDerivAt_gA_V_vel (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ}
    (htI : t ∈ I) : HasDerivAt (S.gA γ V (vel γ)) (S.gA γ (S.covDA γ V) (vel γ) t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) ((hV t htI).differentiableAt (by norm_num))
    ((hγ.parallel_vel S t htI).1)
  have h0 : S.gA γ V (S.covDA γ (vel γ)) t = 0 := by
    show (S.met (γ t)).g _ (V t) (S.covDA γ (vel γ) t) = 0
    rw [hγ.covDA_vel S htI, map_zero]
  rw [h0, add_zero] at h
  exact h

variable (S)

/-- Orthogonality on the closed segment gives `g(D_tV, γ') = 0` on the closed segment
(interior by differentiation, endpoints by continuity). -/
theorem gPU_zero_eq_zero (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (horth : ∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) :
    ∀ t ∈ Icc a b, SG23Spec.gPU S γ V 0 t = 0 := by
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hc2 := continuousOn_slice (f := fun p : ℝ × ℝ => 2 * SG23Spec.gPU S γ V p.1 p.2)
    hE.2.2.2.1 (s := 0) (K := Icc a b) fun t ht => ⟨⟨by linarith, hη⟩, hab_sub ht⟩
  simp only at hc2
  have hin : EqOn (fun t => 2 * SG23Spec.gPU S γ V 0 t) (fun _ => (0 : ℝ)) (Ioo a b) := by
    intro t ht
    have htI : t ∈ I := hLR (Ioo_subset_Icc_self (hab_sub (Ioo_subset_Icc_self ht)))
    have hd := hasDerivAt_gA_V_vel hγ hV htI
    have hev : S.gA γ V (vel γ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact horth r (Ioo_subset_Icc_self hr)
    have hz := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    simp only
    rw [(S.energy_zero hγ hV hη hLR hbox (hab_sub (Ioo_subset_Icc_self ht))).2.1, hz, mul_zero]
  have hall := hin.of_subset_closure hc2 continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  intro t ht
  have := hall ht
  simp only at this
  linarith

/-- **Future-timelike tube** around `{0} × [a,b]`. -/
theorem future_tube (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ η ∧ ∀ s ∈ Ioo (-δ₀) δ₀, ∀ t ∈ Icc a b,
      S.energyDensity γ V s t < 0 ∧ S.IsFutureVecC2 (S.radialVar γ V s t) (S.radialU γ V t s) := by
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  set G : Set (ℝ × ℝ) := {p | S.energyDensity γ V p.1 p.2 < 0 ∧
    S.IsFutureVecC2 (S.radialVar γ V p.1 p.2) (S.radialU γ V p.2 p.1)} with hG_def
  have hsub : ({0} : Set ℝ) ×ˢ Icc a b ⊆ interior G := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at hs
    subst hs
    set c := chartAt E (γ t) with hc_def
    have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
    have htc : γ t ∈ c.source := mem_chart_source E (γ t)
    have hp : ((0 : ℝ), t) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨⟨by linarith, hη⟩, hab_sub ht⟩
    have h0t : S.radialVar γ V 0 t = γ t := radialCurve_zero t
    have hsrc : S.radialVar γ V 0 t ∈ c.source := by rw [h0t]; exact htc
    have hcE : ContinuousAt (fun q : ℝ × ℝ => S.energyDensity γ V q.1 q.2) ((0 : ℝ), t) :=
      (hE.2.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have he0 : S.energyDensity γ V 0 t < 0 := by
      rw [(S.energy_zero hγ hV hη hLR hbox (hab_sub ht)).1, hunit t ht]; norm_num
    have hFc : ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) ((0 : ℝ), t) :=
      (hF.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have hx : ContinuousAt (fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2)) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := c) (f := fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2)
        (c.continuousAt hsrc) hFc
    have hmem : c (S.radialVar γ V 0 t) ∈ (S.metric c hc).U := S.metric_mem_U hc hsrc
    have hg : ContinuousAt (fun q : ℝ × ℝ => (S.metric c hc).g (c (S.radialVar γ V q.1 q.2)))
        ((0 : ℝ), t) :=
      ContinuousAt.comp (g := (S.metric c hc).g) (f := fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2))
        ((S.metric c hc).contDiffAt_g hmem).continuousAt hx
    have hT : ContinuousAt (fun q : ℝ × ℝ => S.timeField c hc (c (S.radialVar γ V q.1 q.2)))
        ((0 : ℝ), t) :=
      ContinuousAt.comp (g := S.timeField c hc) (f := fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2))
        ((S.timeField_cont c hc).continuousAt (c.open_target.mem_nhds (c.map_source hsrc))) hx
    have hU := (S.radial_readings_continuousAt hγ hV hη hLR hbox hc hp hsrc).1
    have hfc := (hg.clm_apply hT).clm_apply hU
    have hfc0 : (S.metric c hc).g (c (S.radialVar γ V 0 t))
        (S.timeField c hc (c (S.radialVar γ V 0 t)))
        (rep c (S.radialCurve γ V t) (S.radialU γ V t) 0) < 0 := by
      have hr : rep c (S.radialCurve γ V t) (S.radialU γ V t) 0 = vel γ t := by
        simp only [rep]
        rw [show S.radialCurve γ V t 0 = γ t from h0t, trD_self htc]
        exact (S.radialJacobiProps hγ hV hη hLR hbox).2.1 t (hab_sub ht) |>.1
      rw [hr, h0t]
      exact hfut t ht
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hcE.eventually_lt continuousAt_const he0,
      hfc.eventually_lt continuousAt_const hfc0,
      hFc.preimage_mem_nhds (c.open_source.mem_nhds hsrc)] with q hqe hqf hqs
    refine ⟨hqe, ?_⟩
    have hvv : (S.met (S.radialVar γ V q.1 q.2)).g (chartAt E (S.radialVar γ V q.1 q.2)
        (S.radialVar γ V q.1 q.2)) (S.radialU γ V q.2 q.1) (S.radialU γ V q.2 q.1) < 0 := hqe
    have hv0 : S.radialU γ V q.2 q.1 ≠ 0 := fun h => by
      simp [h] at hvv

    exact (S.isFutureVecC2_iff_chart hvv.le hv0 hc hqs).2 hqf
  obtain ⟨u, v, hu, -, h0u, habv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsub
  obtain ⟨δ₀, hδ₀, hδu⟩ := Metric.isOpen_iff.1 hu 0 (h0u (mem_singleton 0))
  refine ⟨min δ₀ η, lt_min hδ₀ hη, min_le_right _ _, fun s hs t ht => ?_⟩
  have hs0 : s ∈ Metric.ball (0 : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left δ₀ η], by linarith [hs.2, min_le_left δ₀ η]⟩
  have hmem : (s, t) ∈ G := interior_subset (huv ⟨hδu hs0, habv ht⟩)
  exact hmem

end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

/-- **§5 `ProperTimeProps`** on a common box. -/
theorem properTimeProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) (hVa : V a = 0) (hVb : V b = 0)
    (horth : ∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) :
    SG23Spec.ProperTimeProps S γ V a b η := by
  obtain ⟨δ₀, hδ₀, hδ₀η, hgood⟩ :=
    S.future_tube hγ hV hη hLR hbox hLa hbR hab hunit hfut
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  set δ' : ℝ := 3 * δ₀ / 4 with hδ'_def
  have hK : Icc (-δ') δ' ×ˢ Icc a b ⊆ Ioo (-η) η ×ˢ Ioo L R := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hab_sub hp.2⟩
  have hneg : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, S.energyDensity γ V p.1 p.2 < 0 := fun p hp =>
    (hgood p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2 hp.2).1
  have hpos : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, 0 < 2 * √(-(S.energyDensity γ V p.1 p.2)) :=
    fun p hp => mul_pos two_pos (Real.sqrt_pos.2 (neg_pos.2 (hneg p hp)))
  have hcE := hE.2.2.1.mono hK
  have hcP := hE.2.2.2.1.mono hK
  have hcS := hE.2.2.2.2.1.mono hK
  have hcsq : ContinuousOn (fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := hcE.neg.sqrt
  have hcden : ContinuousOn (fun p : ℝ × ℝ => 2 * √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := continuousOn_const.mul hcsq
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
      (2 * √(-(S.energyDensity γ V p.1 p.2)))) (Icc (-δ') δ' ×ˢ Icc a b) :=
    hcP.neg.div hcden fun p hp => (hpos p hp).ne'
  have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
      ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
        (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
          (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) (Icc (-δ') δ' ×ˢ Icc a b) :=
    ((hcS.neg.mul hcden).sub (hcP.neg.mul (continuousOn_const.mul hc1))).div (hcden.pow 2)
      fun p hp => pow_ne_zero 2 (hpos p hp).ne'
  have hsη : ∀ s ∈ Ioo (-δ') δ', s ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => √(-(S.energyDensity γ V σ t)))
        ((-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t)))) s :=
    fun s hs t ht => (S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)).1.neg.sqrt
      (neg_ne_zero.2 (hneg (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne)
  have hq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => (-(2 * SG23Spec.gPU S γ V σ t)) / (2 * √(-(S.energyDensity γ V σ t))))
        (((-(2 * SG23Spec.gSecond S γ V s t)) * (2 * √(-(S.energyDensity γ V s t))) -
          (-(2 * SG23Spec.gPU S γ V s t)) * (2 * ((-(2 * SG23Spec.gPU S γ V s t)) /
            (2 * √(-(S.energyDensity γ V s t)))))) /
          (2 * √(-(S.energyDensity γ V s t))) ^ 2) s := fun s hs t ht => by
    have hd := S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)
    exact ((hd.2.const_mul 2).neg).div ((hsq s hs t ht).const_mul 2)
      (hpos (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne'
  set L₁ : ℝ → ℝ := fun s => ∫ t in a..b,
    (-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t))) with hL₁_def
  have hLd : ∀ s ∈ Ioo (-δ') δ', HasDerivAt
      (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b) (L₁ s) s := fun s hs =>
    Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (f₁ := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2)))) hab.le hcsq hc1 hsq hs
  have h0vals : ∀ t ∈ Icc a b, √(-(S.energyDensity γ V 0 t)) = 1 ∧
      SG23Spec.gPU S γ V 0 t = 0 ∧ SG23Spec.gSecond S γ V 0 t = S.indexDensity γ V t := by
    intro t ht
    have hz := S.energy_zero hγ hV hη hLR hbox (hab_sub ht)
    refine ⟨?_, S.gPU_zero_eq_zero hγ hV hη hLR hbox hLa hbR hab horth t ht, hz.2.2⟩
    rw [hz.1, hunit t ht, neg_neg, Real.sqrt_one]
  have hL₁0 : L₁ 0 = 0 := by
    simp only [hL₁_def]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      have h := h0vals t (by rwa [huIcc] at ht)
      simp only
      rw [h.2.1]; simp]
    simp
  have hL₁d : HasDerivAt L₁ (-S.indexForm γ V a b) 0 := by
    have h := Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))))
      (f₁ := fun p : ℝ × ℝ =>
        ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
          (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
            (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
          (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) hab.le hc1 hc2 hq
      (s₀ := 0) ⟨by linarith, by linarith⟩
    have hval : (∫ t in a..b,
        ((-(2 * SG23Spec.gSecond S γ V 0 t)) * (2 * √(-(S.energyDensity γ V 0 t))) -
          (-(2 * SG23Spec.gPU S γ V 0 t)) * (2 * ((-(2 * SG23Spec.gPU S γ V 0 t)) /
            (2 * √(-(S.energyDensity γ V 0 t)))))) /
          (2 * √(-(S.energyDensity γ V 0 t))) ^ 2) = -S.indexForm γ V a b := by
      show _ = -(∫ t in a..b, S.indexDensity γ V t)
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h := h0vals t (by rwa [huIcc] at ht)
      show _ = -(S.indexDensity γ V t)
      rw [h.1, h.2.1, h.2.2]
      ring
    rw [hval] at h

    exact h
  have hδ : 0 < δ₀ / 2 := by positivity
  refine ⟨δ₀ / 2, hδ, by linarith, fun s hs => ?_, ?_, L₁,
    fun s hs => hLd s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hL₁0, hL₁d⟩
  · have hsI : s ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsη' : s ∈ Ioo (-η) η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨fun t ht => ?_, (S.radialVar_of_zero hVa s).1, (S.radialVar_of_zero hVb s).1⟩
    obtain ⟨h1, h2⟩ := hF.2.2.2.1 s hsη' t (hab_sub ht)
    exact ⟨h1, h2, (hgood s hsI t ht).1, (hgood s hsI t ht).2⟩
  · show (∫ t in a..b, √(-(S.gA (S.radialSlice γ V 0) (vel (S.radialSlice γ V 0))
      (vel (S.radialSlice γ V 0)) t))) = b - a
    rw [radialSlice_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
      simp only
      rw [hunit t (by rwa [huIcc] at ht), neg_neg, Real.sqrt_one]]
    simp

end LorentzSpacetimeC2

/-- **SG-23 §5 main theorem.** -/
theorem timelikeSecondVariation : SG23Spec.TimelikeSecondVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV hunit hfut hVa hVb horth
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  have hPT := S.properTimeProps hγ hV hη hLR hbox hLa hbR hab hunit hfut hVa hVb horth
  refine ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox,
    S.energyProps hγ hV hη hLR hbox hLa hbR hab, hPT, fun hI => ?_⟩
  obtain ⟨δ, hδ, -, hslices, hL0, L₁, hLd, hL₁0, hL₁d⟩ := hPT
  obtain ⟨ε, hε, hlt⟩ := Analysis.lt_of_deriv2_pos hδ hLd hL₁0 (neg_pos.2 hI) hL₁d
  refine ⟨min ε δ, lt_min hε hδ, fun s hs0 hsε => ?_⟩
  have hsδ : s ∈ Icc (-δ) δ := by
    have h := lt_of_lt_of_le hsε (min_le_right ε δ)
    rw [abs_lt] at h
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨hT, ha, hb⟩ := hslices s hsδ
  refine ⟨hT, ha, hb, ?_⟩
  have h := hlt s hs0 (lt_of_lt_of_le hsε (min_le_left ε δ))
  rw [hL0] at h
  exact h

end SingularityLab.Geometry
