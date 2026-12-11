import SingularityLab.Geometry.C2NullPeano

/-!
# SG-25 §4: negative broken index ⇒ actual corrected future-timelike connection

* `indexDensity_continuousAt`: the actual index density `q_V` of a `C1Along` field is continuous
  on the whole open `I` (from the joint continuity of `e_rr` on a degenerate segment `[t,t]`).
* `corrPrim_hasDerivAt`: the actual primitive `h = H + ∫_τ^t (c − q)` has `h′ = c − q` on `I`
  (only `C¹`), and `corrField L h = −hL` is `C1Along` with `g(D_tZ, γ′) = c − q` (parallel `L`,
  `g(γ′, L) = −1`).
* `piece_timelike`: on one piece with `Q ≡ c < 0`, the uniform estimate with `ε = −c/2` gives
  `corrEnergy ≤ (c/2) s²` and the actual time-field chart dictionary with compactness gives the
  future direction (not deduced from the negative norm alone).
* `nullCorrectionBridge`, `nullCorrectionExists` (internal `L` from the normalized time field).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

theorem uIcc_subset_of_preconnected {I : Set ℝ} (hI : IsPreconnected I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : uIcc x y ⊆ I := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]; exact hI.Icc_subset hx hy
  · rw [uIcc_of_ge h]; exact hI.Icc_subset hy hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Prim

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}

theorem indexDensity_continuousAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    {t : ℝ} (ht : t ∈ I) : ContinuousAt (S.indexDensity γ V) t := by
  have hsub : Icc t t ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.aux_uniform hγ hV hV (le_refl t) hsub
  have hE := S.auxEnergyProps hγ hV hV hη hLR hbox
  have hbo : IsOpen (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hmem : (((0 : ℝ), ((0 : ℝ), t)) : ℝ × ℝ × ℝ) ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) :=
    ⟨⟨by linarith, hη⟩, ⟨by linarith, hη⟩, hLa, hbR⟩
  have hc := (hE.2.2.2.2.2 _ hmem).continuousAt (hbo.mem_nhds hmem)
  have hc2 : ContinuousAt (fun t' => 2 * SG23Spec.gSecond S γ (auxField V V 0) 0 t') t :=
    hc.comp (f := fun t' : ℝ => (((0 : ℝ), ((0 : ℝ), t')) : ℝ × ℝ × ℝ))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hev : (fun t' => 2 * SG23Spec.gSecond S γ (auxField V V 0) 0 t') =ᶠ[𝓝 t]
      fun t' => 2 * S.indexDensity γ V t' := by
    filter_upwards [Ioo_mem_nhds hLa hbR] with t' ht'
    exact hE.2.2.1 t' ht'
  refine ((hc2.congr hev).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun t' => ?_)
  dsimp only
  ring

theorem indexDensity_continuousOn (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) :
    ContinuousOn (S.indexDensity γ V) I :=
  fun _ ht => (S.indexDensity_continuousAt hγ hV ht).continuousWithinAt

theorem corrPrim_hasDerivAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c H : ℝ)
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    HasDerivAt (S.corrPrim γ V c H τ) (c - S.indexDensity γ V t) t := by
  have hcont : ContinuousOn (fun r => c - S.indexDensity γ V r) I :=
    continuousOn_const.sub (S.indexDensity_continuousOn hγ hV)
  have hint : IntervalIntegrable (fun r => c - S.indexDensity γ V r) volume τ t :=
    (hcont.mono (uIcc_subset_of_preconnected hγ.2.1 hτ ht)).intervalIntegrable
  have hmeas := hcont.stronglyMeasurableAtFilter (μ := volume) hγ.1 t ht
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (hγ.1.mem_nhds ht))).const_add H

theorem corrPrim_contDiffAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c H : ℝ)
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) : ContDiffAt ℝ 1 (S.corrPrim γ V c H τ) t :=
  contDiffAt_of_hasDerivAt_on hγ.1 ht (fun _ hs => S.corrPrim_hasDerivAt hγ hV c H hτ hs)
    (continuousOn_const.sub (S.indexDensity_continuousOn hγ hV))

theorem integral_c_sub (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c : ℝ)
    {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I) :
    ∫ r in α..β, (c - S.indexDensity γ V r) = (β - α) * c - S.indexForm γ V α β := by
  have hq : IntervalIntegrable (S.indexDensity γ V) volume α β :=
    ((S.indexDensity_continuousOn hγ hV).mono
      (uIcc_subset_of_preconnected hγ.2.1 hα hβ)).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const hq, intervalIntegral.integral_const,
    smul_eq_mul]
  rfl

theorem c1Along_corrField (hγ : S.IsSpacetimeGeodesic γ I) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) {h : ℝ → ℝ} (hh : ∀ t ∈ I, ContDiffAt ℝ 1 h t) :
    C1Along γ (corrField L h) I := fun t ht => by
  have hLc := S.c1Along_of_parallel hγ hL t ht
  show ContDiffAt ℝ 1 (rep (chartAt E (γ t)) γ (fun r => (-(h r)) • L r)) t
  rw [rep_fsmul]
  exact (hh t ht).neg.smul hLc

theorem gA_covDA_corrField {L : ℝ → E} (hL : S.IsParallelAlong γ L I)
    (hLg : ∀ t ∈ I, S.gA γ (vel γ) L t = -1) {h : ℝ → ℝ} {t d : ℝ} (ht : t ∈ I)
    (hd : HasDerivAt h d t) : S.gA γ (S.covDA γ (corrField L h)) (vel γ) t = d := by
  have hLd : AlongDiffAt γ L t := (hL t ht).1
  have hcov : S.covDA γ (corrField L h) t =
      deriv (fun r => -(h r)) t • L t + (-(h t)) • S.covDA γ L t :=
    S.covDA_fsmul (f := fun r => -(h r)) hd.differentiableAt.neg hLd
  rw [(hL t ht).2, smul_zero, add_zero, hd.fun_neg.deriv] at hcov

  have hsym : S.gA γ L (vel γ) t = -1 := by rw [S.gA_comm]; exact hLg t ht
  simp only [gA] at hsym ⊢
  rw [hcov, map_smul, _root_.smul_apply, smul_eq_mul, hsym]
  ring

theorem gA_covDA_vel_of_orth (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (horth : ∀ t ∈ I, S.gA γ V (vel γ) t = 0) {t : ℝ} (ht : t ∈ I) :
    S.gA γ (S.covDA γ V) (vel γ) t = 0 := by
  have h1 := S.hasDerivAt_gA_V_vel hγ hV ht
  have h2 : HasDerivAt (S.gA γ V (vel γ)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hγ.1.mem_nhds ht] with r hr
    exact horth r hr
  exact h1.unique h2

theorem gA_vel_parallel_eq (hγ : S.IsSpacetimeGeodesic γ I) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    S.gA γ (vel γ) L t = S.gA γ (vel γ) L t₀ := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) L) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hL u hu).1
    rwa [show S.gA γ (S.covDA γ (vel γ)) L u = 0 by simp [gA, (hv u hu).2],
      show S.gA γ (vel γ) (S.covDA γ L) u = 0 by simp [gA, (hL u hu).2], add_zero] at this
  obtain ⟨c, hc⟩ := hγ.1.exists_is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdh u hu).deriv)
  rw [hc t ht, hc t₀ ht₀]

end Prim

section Piece

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}

/-- One corrected piece with `Q ≡ c < 0`: negative energy `≤ (c/2) s²` and actual `C¹` future
timelike slices for all small `s ≠ 0` (future direction from the time-field chart dictionary,
continuity and compactness). -/
theorem piece_timelike (hγ : S.IsSpacetimeGeodesic γ I) {α β c : ℝ} (hαβ : α ≤ β)
    (hI : Icc α β ⊆ I) (hV : C1Along γ V I) (hZ : C1Along γ Z I)
    (hnull : ∀ t ∈ Icc α β, S.gA γ (vel γ) (vel γ) t = 0)
    (hne : ∀ t ∈ Icc α β, vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc α β, S.IsFutureVecC2 (γ t) (vel γ t))
    (hDV : ∀ t ∈ Icc α β, S.gA γ (S.covDA γ V) (vel γ) t = 0)
    (hQ : ∀ t ∈ Icc α β, S.corrDensity γ V Z t = c) (hc : c < 0) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (∀ t ∈ Icc α β, S.corrEnergy γ V Z s t ≤ c / 2 * s ^ 2) ∧
      S.IsFutureTimelikeC1On (S.corrSlice γ V Z s) α β := by
  obtain ⟨δ₁, hδ₁, hest⟩ := corrEnergyUniform S γ I V Z α β hγ hαβ hI hV hZ hnull hDV (-c / 2)
    (by linarith)
  obtain ⟨η, L, R, hη, hLα, hβR, -, -, -, hC⟩ := corrCommonFamily S γ I V Z α β hγ hαβ hI hV hZ
  have hsub : Icc α β ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  have hsl0 : S.corrSlice γ V Z 0 = γ := funext fun t => (S.maxGeo_spec (γ t) _ 0).2.1
  have hfutT : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc α β, ∃ (e : OpenPartialHomeomorph X E)
      (he : e ∈ atlas E X), S.corrVar γ V Z s t ∈ e.source ∧
      (S.metric e he).g (e (S.corrVar γ V Z s t)) (S.timeField e he (e (S.corrVar γ V Z s t)))
        (rep e (S.corrSlice γ V Z s) (vel (S.corrSlice γ V Z s)) t) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₁ ht₁ => ?_
    have he : chartAt E (γ t₁) ∈ atlas E X := chart_mem_atlas E (γ t₁)
    have hp : ((0 : ℝ), t₁) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨⟨by linarith, hη⟩, hsub ht₁⟩
    have h0 : S.corrVar γ V Z 0 t₁ = γ t₁ := hC.2.1 t₁ (hsub ht₁)
    have hsrc : S.corrVar γ V Z 0 t₁ ∈ (chartAt E (γ t₁)).source := by
      rw [h0]; exact mem_chart_source E _
    obtain ⟨hpos, hvel⟩ := hC.2.2.2.1 _ he _ hp hsrc
    have hposc := hpos.continuousAt
    have hxc : ContinuousAt (fun q : ℝ × ℝ => S.corrVar γ V Z q.1 q.2) ((0 : ℝ), t₁) :=
      (hC.2.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have hmem : (chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁) ∈ (S.metric _ he).U :=
      S.metric_mem_U he hsrc
    have hgc : ContinuousAt (fun q : ℝ × ℝ =>
        (S.metric _ he).g ((chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))) ((0 : ℝ), t₁) :=
      ContinuousAt.comp (g := (S.metric _ he).g)
        (f := fun q : ℝ × ℝ => (chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))
        ((S.metric _ he).contDiffAt_g hmem).continuousAt hposc
    have hTc : ContinuousAt (fun q : ℝ × ℝ =>
        S.timeField _ he ((chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))) ((0 : ℝ), t₁) :=
      ContinuousAt.comp (g := S.timeField _ he)
        (f := fun q : ℝ × ℝ => (chartAt E (γ t₁)) (S.corrVar γ V Z q.1 q.2))
        ((S.timeField_cont _ he).continuousAt
          ((chartAt E (γ t₁)).open_target.mem_nhds ((chartAt E (γ t₁)).map_source hsrc)))
        hposc
    have hFc := (hgc.clm_apply hTc).clm_apply hvel
    have hval : (S.metric _ he).g ((chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁))
        (S.timeField _ he ((chartAt E (γ t₁)) (S.corrVar γ V Z 0 t₁)))
        (rep (chartAt E (γ t₁)) (S.corrSlice γ V Z 0) (vel (S.corrSlice γ V Z 0)) t₁) < 0 := by
      rw [hsl0, h0]
      exact (S.isFutureVecC2_iff_chart (le_of_eq (hnull t₁ ht₁)) (hne t₁ ht₁) he
        (mem_chart_source E _)).1 (hfut t₁ ht₁)
    have hev := hFc.preimage_mem_nhds (Iio_mem_nhds hval)
    have hev2 := hxc.preimage_mem_nhds ((chartAt E (γ t₁)).open_source.mem_nhds hsrc)
    filter_upwards [hev, hev2] with q hq1 hq2
    exact ⟨_, he, hq2, hq1⟩
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hfutT
  refine ⟨min (min δ₁ δ₂) η, lt_min (lt_min hδ₁ hδ₂) hη, fun s hs0 hs => ?_⟩
  have hs1 : |s| < δ₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s| < δ₂ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hsη : s ∈ Ioo (-η) η := abs_lt.1 (lt_of_lt_of_le hs (min_le_right _ _))
  have hsq : 0 < s ^ 2 := sq_pos_iff.2 hs0
  have hE : ∀ t ∈ Icc α β, S.corrEnergy γ V Z s t ≤ c / 2 * s ^ 2 := fun t ht => by
    have h := (abs_le.1 (hest s hs1 t ht)).2
    rw [hQ t ht] at h
    calc S.corrEnergy γ V Z s t ≤ s ^ 2 * c + -c / 2 * s ^ 2 := by linarith
      _ = c / 2 * s ^ 2 := by ring
  refine ⟨hE, fun t ht => ?_⟩
  obtain ⟨hcont, hcd⟩ := hC.2.2.2.2 s hsη t (hsub ht)
  have hneg : S.corrEnergy γ V Z s t < 0 :=
    lt_of_le_of_lt (hE t ht) (mul_neg_of_neg_of_pos (by linarith) hsq)
  refine ⟨hcont, hcd, hneg, ?_⟩
  obtain ⟨e, he, hsrc, hF⟩ := hball (by rw [Real.dist_eq, sub_zero]; exact hs2) t ht
  have hlt : (S.met (S.corrSlice γ V Z s t)).g (chartAt E (S.corrSlice γ V Z s t)
      (S.corrSlice γ V Z s t)) (vel (S.corrSlice γ V Z s) t) (vel (S.corrSlice γ V Z s) t) < 0 :=
    hneg
  have hv0 : vel (E := E) (S.corrSlice γ V Z s) t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hlt

    exact lt_irrefl 0 hlt
  exact (S.isFutureVecC2_iff_chart hlt.le hv0 he hsrc).2 hF

end Piece

/-- **§4 negative broken index ⇒ actual corrected connection** (`NullCorrectionBridge`). -/
theorem nullCorrectionBridge : SG25Spec.NullCorrectionBridge (E := E) (X := X) := by
  intro S γ I V₀ V₁ V₂ L a m₁ m₂ b hγ hab habI ham₁ hm₁₂ hm₂b hnull hne hfut hV₀ hV₁ hV₂
    ho₀ ho₁ ho₂ hV0a hV01 hV12 hV2b hneg hL hLg
  have haI : a ∈ I := habI ⟨le_rfl, hab.le⟩
  have hm₁I : m₁ ∈ I := habI ⟨ham₁, hm₁₂.trans hm₂b⟩
  have hm₂I : m₂ ∈ I := habI ⟨ham₁.trans hm₁₂, hm₂b⟩
  have hbI : b ∈ I := habI ⟨hab.le, le_rfl⟩
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hc : (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) < 0 := div_neg_of_neg_of_pos hneg (sub_pos.2 hab)
  have hd0 : ∀ t ∈ I, HasDerivAt (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₀ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₀ _ 0 haI ht
  have hd1 : ∀ t ∈ I, HasDerivAt (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₁ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₁ _ _ hm₁I ht
  have hd2 : ∀ t ∈ I, HasDerivAt (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₂ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₂ _ _ hm₂I ht
  have hC0 : C1Along γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₀ _ 0 haI ht
  have hC1 : C1Along γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₁ _ _ hm₁I ht
  have hC2 : C1Along γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₂ _ _ hm₂I ht
  have hg0 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₀ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd0 t ht)
  have hg1 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₁ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd1 t ht)
  have hg2 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₂ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd2 t ht)
  have hQ0 : ∀ t ∈ I, S.corrDensity γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg0 t ht]; ring
  have hQ1 : ∀ t ∈ I, S.corrDensity γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg1 t ht]; ring
  have hQ2 : ∀ t ∈ I, S.corrDensity γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg2 t ht]; ring
  have hZ0a : (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) a = 0 := by
    simp only [corrZ0, corrField, corrH0, corrPrim, intervalIntegral.integral_same, add_zero,
      neg_zero, zero_smul]
  have hZ01 : (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ = (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ := by
    simp only [corrZ0, corrZ1, corrField, corrH1, corrPrim, intervalIntegral.integral_same,
      add_zero]
  have hZ12 : (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ = (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ := by
    simp only [corrZ1, corrZ2, corrField, corrH2, corrPrim, intervalIntegral.integral_same,
      add_zero]
  have hsum : (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b) b = 0 := by
    simp only [corrH2, corrH1, corrH0, corrPrim]
    rw [S.integral_c_sub hγ hV₀ _ haI hm₁I, S.integral_c_sub hγ hV₁ _ hm₁I hm₂I,
      S.integral_c_sub hγ hV₂ _ hm₂I hbI]
    simp only [corrSlope]
    field_simp
    ring
  have hZ2b : (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) b = 0 := by
    simp only [corrZ2, corrField]
    rw [hsum, neg_zero, zero_smul]
  have sub0 : Icc a m₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (hm₁₂.trans hm₂b)
  have sub1 : Icc m₁ m₂ ⊆ Icc a b := Icc_subset_Icc ham₁ hm₂b
  have sub2 : Icc m₂ b ⊆ Icc a b := Icc_subset_Icc (ham₁.trans hm₁₂) le_rfl
  obtain ⟨δ₀, hδ₀, hP0⟩ := S.piece_timelike hγ ham₁ (sub0.trans habI) hV₀ hC0
    (fun t ht => hnull t (sub0 ht)) (fun t ht => hne t (sub0 ht)) (fun t ht => hfut t (sub0 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₀ ho₀ (habI (sub0 ht)))
    (fun t ht => hQ0 t (habI (sub0 ht))) hc
  obtain ⟨δ₁, hδ₁, hP1⟩ := S.piece_timelike hγ hm₁₂ (sub1.trans habI) hV₁ hC1
    (fun t ht => hnull t (sub1 ht)) (fun t ht => hne t (sub1 ht)) (fun t ht => hfut t (sub1 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₁ ho₁ (habI (sub1 ht)))
    (fun t ht => hQ1 t (habI (sub1 ht))) hc
  obtain ⟨δ₂, hδ₂, hP2⟩ := S.piece_timelike hγ hm₂b (sub2.trans habI) hV₂ hC2
    (fun t ht => hnull t (sub2 ht)) (fun t ht => hne t (sub2 ht)) (fun t ht => hfut t (sub2 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₂ ho₂ (habI (sub2 ht)))
    (fun t ht => hQ2 t (habI (sub2 ht))) hc
  refine ⟨hc, fun t ht => ⟨hd0 t ht, hd1 t ht, hd2 t ht⟩, hC0, hC1, hC2,
    fun t ht => ⟨hg0 t ht, hg1 t ht, hg2 t ht⟩, fun t ht => ⟨hQ0 t ht, hQ1 t ht, hQ2 t ht⟩,
    hZ0a, hZ01, hZ12, hZ2b, fun s => ⟨?_, ?_, ?_, ?_⟩,
    ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun s hs0 hs => ?_⟩⟩
  · refine (S.radialVar_of_zero (V := fun r => V₀ r + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) r) ?_ s).1
    show V₀ a + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) a = 0
    rw [hV0a, hZ0a, smul_zero, add_zero]
  · show S.radialVar γ (fun r => V₀ r + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₁ =
      S.radialVar γ (fun r => V₁ r + (s / 2) • (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₁
    simp only [radialVar]
    rw [hV01, hZ01]
  · show S.radialVar γ (fun r => V₁ r + (s / 2) • (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₂ =
      S.radialVar γ (fun r => V₂ r + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₂
    simp only [radialVar]
    rw [hV12, hZ12]
  · refine (S.radialVar_of_zero (V := fun r => V₂ r + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) r) ?_ s).1
    show V₂ b + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) b = 0
    rw [hV2b, hZ2b, smul_zero, add_zero]
  · have h0 := hP0 s hs0 (lt_of_lt_of_le hs (min_le_left _ _))
    have h1 := hP1 s hs0 (lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := hP2 s hs0 (lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨h0.1, h1.1, h2.1, h0.2, h1.2, h2.2⟩

/-- **§4 complete existence root**: `L` constructed from the normalized time field at `γ a`. -/
theorem nullCorrectionExists : SG25Spec.NullCorrectionExists (E := E) (X := X) := by
  intro S γ I V₀ V₁ V₂ a m₁ m₂ b hγ hab habI ham₁ hm₁₂ hm₂b hnull hne hfut hV₀ hV₁ hV₂
    ho₀ ho₁ ho₂ hV0a hV01 hV12 hV2b hneg
  have haI : a ∈ I := habI ⟨le_rfl, hab.le⟩
  have hx : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a < 0 := by
    rw [S.gA_comm]; exact hfut a ⟨le_rfl, hab.le⟩
  obtain ⟨L, hL, hLa⟩ := S.exists_parallelAlong hγ haI
    ((-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a)⁻¹) • S.timeVecC2 (γ a))
  have hLg0 : S.gA γ (vel γ) L a = -1 := by
    have hne0 : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a ≠ 0 := hx.ne
    have hlin : S.gA γ (vel γ) L a = (-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a)⁻¹) *
        S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a := by
      show (S.met (γ a)).g (chartAt E (γ a) (γ a)) (vel γ a) (L a) = _
      rw [hLa, map_smul, smul_eq_mul]
      rfl
    rw [hlin, neg_mul, inv_mul_cancel₀ hne0]

  have hLg : ∀ t ∈ I, S.gA γ (vel γ) L t = -1 := fun t ht => by
    rw [S.gA_vel_parallel_eq hγ hL haI ht, hLg0]
  exact ⟨L, hL, hLa, hLg, nullCorrectionBridge S γ I V₀ V₁ V₂ L a m₁ m₂ b hγ hab habI ham₁
    hm₁₂ hm₂b hnull hne hfut hV₀ hV₁ hV₂ ho₀ ho₁ ho₂ hV0a hV01 hV12 hV2b hneg hL hLg⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
