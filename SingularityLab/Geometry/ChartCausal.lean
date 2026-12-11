import SingularityLab.Geometry.CausalCurve

/-!
# SG-03 A2: chart cones, time reversal, openness of `≪` with lower semicontinuous length

* `ChartT e he y u` / `ChartC e he y u`: future timelike / causal (nonzero) cone of the chart `e`;
  `tCone_iff_chart`, `cCone_iff_chart`: the intrinsic cones `TCone`, `CCone` read in any atlas
  chart; `isOpen_chartT`: the chart timelike cone is open in `E × E`.
* `isPiece_chartLine`: a chart segment with velocity in the chart timelike cone is a timelike piece.
* `rev`: the time-reversed space-time (same metric, `T ↦ -T`); timelike/causal curves reverse to
  timelike/causal curves of `rev`, `rev.Chron x y ↔ Chron y x`, proper time is unchanged.
* `exists_end_nbhd`, `exists_start_nbhd`, `chron_open_len`: if `c` is a timelike curve from `x` to
  `y` of proper time `L`, then for every `η > 0` all points `x'` near `x` and `y'` near `y` are
  joined by timelike curves of proper time `> L - η` (openness of `≪` in `X × X` and lower
  semicontinuity of the supremal length along timelike curves).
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

/-! ### Chart cones -/

/-- Future timelike cone of the chart `e` at `y`. -/
def ChartT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u : E) : Prop :=
  (S.metric e he).g y u u < 0 ∧ (S.metric e he).g y (S.timeField e he y) u < 0

/-- Future causal (nonzero) cone of the chart `e` at `y`. -/
def ChartC (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u : E) : Prop :=
  u ≠ 0 ∧ (S.metric e he).g y u u ≤ 0 ∧ (S.metric e he).g y (S.timeField e he y) u < 0

theorem tCone_iff_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) {v : E} :
    S.TCone x v ↔ S.ChartT e he (e x) (trD (chartAt E x) e x v) := by
  have hg : (S.met x).g (chartAt E x x) v v =
      (S.metric e he).g (e x) (trD (chartAt E x) e x v) (trD (chartAt E x) e x v) :=
    S.g_trD (chart_mem_atlas E x) he (mem_chart_source E x) hx v v
  constructor
  · rintro ⟨h1, h2⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at h1
    exact ⟨hg ▸ h1, (S.isFutureVec_iff_chart h1.le hv0 he hx).1 h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : (S.met x).g (chartAt E x x) v v < 0 := hg ▸ h1
    have hv0 : v ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨h1', (S.isFutureVec_iff_chart h1'.le hv0 he hx).2 h2⟩

theorem cCone_iff_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) {v : E} :
    S.CCone x v ↔ S.ChartC e he (e x) (trD (chartAt E x) e x v) := by
  have hg : (S.met x).g (chartAt E x x) v v =
      (S.metric e he).g (e x) (trD (chartAt E x) e x v) (trD (chartAt E x) e x v) :=
    S.g_trD (chart_mem_atlas E x) he (mem_chart_source E x) hx v v
  have hinj : trD (chartAt E x) e x v = 0 ↔ v = 0 :=
    ⟨fun h => trD_injective (chart_mem_atlas E x) he (mem_chart_source E x) hx
      (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun h => h0 (hinj.1 h), hg ▸ h1, (S.isFutureVec_iff_chart h1 h0 he hx).1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    have h0' : v ≠ 0 := fun h => h0 (hinj.2 h)
    have h1' : (S.met x).g (chartAt E x x) v v ≤ 0 := hg ▸ h1
    exact ⟨h0', h1', (S.isFutureVec_iff_chart h1' h0' he hx).2 h2⟩

/-- The chart velocity of a curve is the transported intrinsic velocity. -/
theorem trD_vel {σ : ℝ → X} {t : ℝ} (hσ : CurveDiffAt (E := E) σ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    trD (chartAt E (σ t)) e (σ t) (vel σ t) = deriv (fun s => e (σ s)) t :=
  (deriv_chart hσ he ht).symm

theorem tCone_vel_iff_chart {σ : ℝ → X} {t : ℝ} (hσ : CurveDiffAt (E := E) σ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    S.TCone (σ t) (vel σ t) ↔ S.ChartT e he (e (σ t)) (deriv (fun s => e (σ s)) t) := by
  rw [S.tCone_iff_chart he ht, trD_vel hσ he ht]

theorem cCone_vel_iff_chart {σ : ℝ → X} {t : ℝ} (hσ : CurveDiffAt (E := E) σ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    S.CCone (σ t) (vel σ t) ↔ S.ChartC e he (e (σ t)) (deriv (fun s => e (σ s)) t) := by
  rw [S.cCone_iff_chart he ht, trD_vel hσ he ht]

theorem continuousOn_g_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) :
    ContinuousOn (S.metric e he).g e.target := by
  have := (S.metric e he).smooth.continuousOn
  rwa [S.domain] at this

/-- The chart timelike cone is open in `E × E` (within the chart target). -/
theorem isOpen_chartT {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) :
    IsOpen {q : E × E | q.1 ∈ e.target ∧ S.ChartT e he q.1 q.2} := by
  have hs : IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ
  have hg : ContinuousOn (fun q : E × E => (S.metric e he).g q.1) (e.target ×ˢ univ) :=
    (S.continuousOn_g_chart he).comp continuousOn_fst fun q hq => hq.1
  have hT : ContinuousOn (fun q : E × E => S.timeField e he q.1) (e.target ×ˢ univ) :=
    (S.timeField_cont e he).comp continuousOn_fst fun q hq => hq.1
  have hF : ContinuousOn (fun q : E × E =>
      ((S.metric e he).g q.1 q.2 q.2, (S.metric e he).g q.1 (S.timeField e he q.1) q.2))
      (e.target ×ˢ univ) :=
    ((hg.clm_apply continuousOn_snd).clm_apply continuousOn_snd).prodMk
      ((hg.clm_apply hT).clm_apply continuousOn_snd)
  have := hF.isOpen_inter_preimage hs ((isOpen_Iio (a := (0 : ℝ))).prod (isOpen_Iio (a := (0 : ℝ))))
  convert this using 1
  ext q
  simp [ChartT]

/-- A chart segment with velocity in the chart timelike cone is a timelike piece. -/
theorem isPiece_chartLine {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ}
    (hab : a < b) {y₀ u : E} (hmem : ∀ t ∈ Icc a b, y₀ + (t - a) • u ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.ChartT e he (y₀ + (t - a) • u) u) :
    IsPiece S.TCone (fun t => e.symm (y₀ + (t - a) • u)) a b := by
  have hline : ∀ t, HasDerivAt (fun s : ℝ => y₀ + (s - a) • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const a).smul_const u |>.const_add y₀
  have hev : ∀ t ∈ Icc a b, (fun s => e (e.symm (y₀ + (s - a) • u))) =ᶠ[𝓝 t]
      fun s => y₀ + (s - a) • u := fun t ht => by
    have hc : ContinuousAt (fun s : ℝ => y₀ + (s - a) • u) t := (hline t).continuousAt
    filter_upwards [hc.preimage_mem_nhds (e.open_target.mem_nhds (hmem t ht))] with s hs
    exact e.right_inv hs
  have hsrc : ∀ t ∈ Icc a b, e.symm (y₀ + (t - a) • u) ∈ e.source := fun t ht =>
    e.map_target (hmem t ht)
  have hcont : ∀ t ∈ Icc a b, ContinuousAt (fun s => e.symm (y₀ + (s - a) • u)) t := fun t ht =>
    (e.continuousAt_symm (hmem t ht)).comp (f := fun s : ℝ => y₀ + (s - a) • u)
      (hline t).continuousAt
  have hc1 : ∀ t ∈ Icc a b, C1At (E := E) (fun s => e.symm (y₀ + (s - a) • u)) t := fun t ht => by
    refine c1At_of_chart (hcont t ht) he (hsrc t ht) ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hev t ht)
    fun_prop
  refine ⟨hab, hc1, fun t ht => ?_⟩
  rw [S.tCone_vel_iff_chart (hc1 t ht).curveDiffAt he (hsrc t ht), (hev t ht).deriv_eq,
    (hline t).deriv, e.right_inv (hmem t ht)]
  exact hcone t ht

/-! ### Time reversal -/

/-- The time-reversed space-time. -/
def rev : LorentzSpacetime E X where
  metric := S.metric
  domain := S.domain
  compat := S.compat
  timeField := fun e he y => -S.timeField e he y
  timeField_timelike := fun e he y hy => by simpa using S.timeField_timelike e he y hy
  timeField_cont := fun e he => (S.timeField_cont e he).neg
  timeField_compat := fun e he e' he' y hy => by simpa using S.timeField_compat e he e' he' y hy

@[simp] theorem rev_met (x : X) : S.rev.met x = S.met x := rfl

@[simp] theorem rev_gA : S.rev.gA = S.gA := rfl

@[simp] theorem rev_properTime : S.rev.properTime = S.properTime := rfl

theorem rev_rev : S.rev.rev = S := by
  cases S; simp [rev]

theorem rev_isFutureVec {x : X} {v : E} : S.rev.IsFutureVec x v ↔ S.IsFutureVec x (-v) := by
  simp [IsFutureVec, timeAt, rev, met]

theorem rev_tCone {x : X} {v : E} : S.rev.TCone x v ↔ S.TCone x (-v) := by
  simp [TCone, rev_isFutureVec]

theorem rev_cCone {x : X} {v : E} : S.rev.CCone x v ↔ S.CCone x (-v) := by
  simp [CCone, rev_isFutureVec]

theorem C1At.comp_neg {σ : ℝ → X} {t : ℝ} (h : C1At (E := E) σ (-t)) :
    C1At (E := E) (fun s => σ (-s)) t := by
  have := C1At.comp_affine (l := -1) (m := 0) (t := t) (by simpa using h)
  simpa using this

variable {S}

theorem IsPiece.reverse {K K' : X → E → Prop} (hK : ∀ x v, K x v → K' x (-v)) {σ : ℝ → X}
    {a b : ℝ} (h : IsPiece K σ a b) : IsPiece K' (fun t => σ (-t)) (-b) (-a) := by
  refine ⟨neg_lt_neg h.lt, fun t ht => (h.c1 (-t) ⟨?_, ?_⟩).comp_neg, fun t ht => ?_⟩
  · linarith [ht.2]
  · linarith [ht.1]
  · rw [vel_comp_neg]
    exact hK _ _ (h.cone (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

theorem PW.reverse {Q Q' : (ℝ → X) → ℝ → ℝ → Prop}
    (hQ : ∀ σ a b, Q σ a b → Q' (fun t => σ (-t)) (-b) (-a)) {c : ℝ → X} {a b : ℝ}
    (h : PW Q c a b) : PW Q' (fun t => c (-t)) (-b) (-a) := by
  induction h with
  | @piece a b σ hσ heq =>
    exact .piece _ (hQ _ _ _ hσ) fun t ht => heq ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem IsTimelikeCurve.reverse {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) :
    S.rev.IsTimelikeCurve (fun t => c (-t)) (-b) (-a) :=
  PW.reverse (fun _ _ _ hp => hp.reverse fun _ _ hv => S.rev_tCone.2 (by simpa using hv)) h

theorem IsCausalCurve.reverse {c : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b) :
    S.rev.IsCausalCurve (fun t => c (-t)) (-b) (-a) :=
  PW.reverse (fun _ _ _ hp => hp.reverse fun _ _ hv => S.rev_cCone.2 (by simpa using hv)) h

theorem IsTimelikeCurve.of_rev {c : ℝ → X} {a b : ℝ} (h : S.rev.IsTimelikeCurve c a b) :
    S.IsTimelikeCurve (fun t => c (-t)) (-b) (-a) := by
  have := h.reverse; rwa [S.rev_rev] at this

theorem IsCausalCurve.of_rev {c : ℝ → X} {a b : ℝ} (h : S.rev.IsCausalCurve c a b) :
    S.IsCausalCurve (fun t => c (-t)) (-b) (-a) := by
  have := h.reverse; rwa [S.rev_rev] at this

variable (S)

theorem rev_chron {x y : X} : S.rev.Chron x y ↔ S.Chron y x := by
  constructor
  · rintro ⟨c, a, b, hc, rfl, rfl⟩
    exact ⟨_, _, _, hc.of_rev, by simp, by simp⟩
  · rintro ⟨c, a, b, hc, rfl, rfl⟩
    exact ⟨_, _, _, hc.reverse, by simp, by simp⟩

theorem rev_caus {x y : X} : S.rev.Caus x y ↔ S.Caus y x := by
  constructor
  · rintro (rfl | ⟨c, a, b, hc, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, _, hc.of_rev, by simp, by simp⟩
  · rintro (rfl | ⟨c, a, b, hc, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, _, hc.reverse, by simp, by simp⟩

/-! ### Openness of `≪` with lower semicontinuous length -/

theorem tendsto_properTime_left {σ : ℝ → X} {b₀ b : ℝ} (hb : b₀ < b) (K : X → E → Prop)
    (hσ : IsPiece K σ b₀ b) :
    Tendsto (fun t => S.properTime σ t b) (𝓝[<] b) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.exists_bound_of_continuousOn (hσ.continuousOn_ptInt S))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM b ⟨hb.le, le_rfl⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (b - b₀) (ε / (M + 1)), lt_min (by linarith) (by positivity), fun t ht htb => ?_⟩
  rw [Real.dist_eq] at htb
  rw [Real.dist_eq, sub_zero]
  have htb' : b - t < min (b - b₀) (ε / (M + 1)) := by
    rw [abs_sub_comm, abs_of_pos (by linarith [show t < b from ht])] at htb; exact htb
  have hb₀t : b₀ ≤ t := by linarith [min_le_left (b - b₀) (ε / (M + 1))]
  have hbound : ‖S.properTime σ t b‖ ≤ M * |b - t| := by
    rw [properTime_eq_ptInt]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (le_of_lt ht)] at hs
    exact hM s ⟨hb₀t.trans hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs] at hbound
  calc |S.properTime σ t b| ≤ M * |b - t| := hbound
    _ = M * (b - t) := by rw [abs_of_pos (by linarith [show t < b from ht])]
    _ ≤ M * (ε / (M + 1)) := by
        gcongr; exact htb'.le.trans (min_le_right _ _)
    _ < ε := by
        rw [mul_div_assoc']; rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **End-point perturbation.**  The end point of a timelike curve can be moved anywhere in a
neighbourhood, keeping the start point and losing at most `η` of proper time. -/
theorem exists_end_nbhd {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) :
    ∃ V ∈ 𝓝 (c b), ∀ y ∈ V, ∃ c' : ℝ → X, S.IsTimelikeCurve c' a b ∧ c' a = c a ∧ c' b = y ∧
      S.properTime c a b - η < S.properTime c' a b := by
  have hab := hc.lt
  obtain ⟨σ, b₀, b', hσ, heq, hbm, hsub⟩ := PW.exists_piece IsPiece.lt' hc b ⟨hab.le, le_rfl⟩
  have hb' : b' = b := le_antisymm (hsub ⟨hσ.lt.le, le_rfl⟩).2 hbm.2
  subst hb'
  have hσb : C1At (E := E) σ b' := hσ.c1 b' ⟨hσ.lt.le, le_rfl⟩
  set e := chartAt E (σ b')
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b')
  have hxe : σ b' ∈ e.source := mem_chart_source E (σ b')
  set D := deriv (fun s => e (σ s)) b'
  have hD : HasDerivAt (fun s => e (σ s)) D b' :=
    (differentiableAt_chart hσb.curveDiffAt he hxe).hasDerivAt
  have hcone : S.ChartT e he (e (σ b')) D :=
    (S.tCone_vel_iff_chart hσb.curveDiffAt he hxe).1 (hσ.cone b' ⟨hσ.lt.le, le_rfl⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_chartT he) (e (σ b'), D)
    ⟨e.map_source hxe, hcone⟩
  -- choice of `t₁`
  have hcont : ContinuousAt (fun s => e (σ s)) b' := hD.continuousAt
  have h1 : ∀ᶠ t in 𝓝[<] b', max a b₀ < t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hab hσ.lt)) fun t ht => ht.1
  have h2 : ∀ᶠ t in 𝓝[<] b', ∀ s ∈ Icc t b', σ s ∈ e.source ∧
      dist (e (σ s)) (e (σ b')) < ρ / 2 := by
    have hev : ∀ᶠ s in 𝓝 b', σ s ∈ e.source ∧ dist (e (σ s)) (e (σ b')) < ρ / 2 :=
      (eventually_mem_source hσb.1 hxe).and
        (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hρ)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsLT (show b' - δ < b' by linarith)] with t ht s hs
    refine hδs ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1]
  have h3 : ∀ᶠ t in 𝓝[<] b', dist ((b' - t)⁻¹ • (e (σ b') - e (σ t))) D < ρ / 2 := by
    have hsl := hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b')
    filter_upwards [hsl.eventually (Metric.ball_mem_nhds _ (half_pos hρ)),
      self_mem_nhdsWithin] with t ht htb
    have : slope (fun s => e (σ s)) b' t = (b' - t)⁻¹ • (e (σ b') - e (σ t)) := by
      rw [slope_def_module]
      rw [show t - b' = -(b' - t) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]
    rw [← this]; exact ht
  have h4 : ∀ᶠ t in 𝓝[<] b', S.properTime σ t b' < η :=
    (S.tendsto_properTime_left hσ.lt _ hσ).eventually (gt_mem_nhds hη)
  obtain ⟨t₁, ht₁a, ht₁s, ht₁d, ht₁L, ht₁b⟩ :=
    (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
  have ht₁b : t₁ < b' := ht₁b
  have hat₁ : a < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁a
  have hb₀t₁ : b₀ < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁a
  have hpos : 0 < b' - t₁ := by linarith
  set z := e (σ t₁)
  set r := min (ρ / 2) ((b' - t₁) * (ρ / 2))
  have hr : 0 < r := lt_min (half_pos hρ) (mul_pos hpos (half_pos hρ))
  refine ⟨e.source ∩ (fun x => e x) ⁻¹' Metric.ball (e (σ b')) r, ?_, ?_⟩
  · exact Filter.inter_mem (e.open_source.mem_nhds (heq ⟨hσ.lt.le, le_rfl⟩ ▸ hxe))
      ((e.continuousAt (heq ⟨hσ.lt.le, le_rfl⟩ ▸ hxe)).preimage_mem_nhds
        (by rw [heq ⟨hσ.lt.le, le_rfl⟩]; exact Metric.ball_mem_nhds _ hr))
  rintro y ⟨hys, hyb⟩
  set u := (b' - t₁)⁻¹ • (e y - z)
  have hyb' : dist (e y) (e (σ b')) < r := hyb
  -- the chart segment
  have hpt : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ Metric.ball (e (σ b')) (ρ / 2) := by
    intro t ht
    have hl : z + (t - t₁) • u = (1 - (t - t₁) / (b' - t₁)) • z + ((t - t₁) / (b' - t₁)) • e y := by
      simp only [u, smul_smul, smul_sub]
      rw [show (t - t₁) * (b' - t₁)⁻¹ = (t - t₁) / (b' - t₁) by ring, sub_smul, one_smul]
      abel
    rw [hl]
    have hl0 : 0 ≤ (t - t₁) / (b' - t₁) := div_nonneg (by linarith [ht.1]) hpos.le
    have hl1 : (t - t₁) / (b' - t₁) ≤ 1 := (div_le_one hpos).2 (by linarith [ht.2])
    refine (convex_ball (e (σ b')) (ρ / 2)) ?_ ?_ (by linarith) hl0 (by ring)
    · exact (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).2
    · exact lt_of_lt_of_le hyb' (min_le_left _ _)
  have hu : dist u D < ρ := by
    have e1 : u = (b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) := by
      simp only [u, ← smul_add]; congr 1; abel
    rw [e1]
    calc dist ((b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b'))) D
        ≤ dist ((b' - t₁)⁻¹ • (e (σ b') - z)) D + ‖(b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖(b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) - D‖
              = ‖((b' - t₁)⁻¹ • (e (σ b') - z) - D) + (b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
                congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by
          refine add_lt_add ht₁d ?_
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← dist_eq_norm]
          rw [inv_mul_lt_iff₀ hpos]
          calc dist (e y) (e (σ b')) < r := hyb'
            _ ≤ (b' - t₁) * (ρ / 2) := min_le_right _ _
      _ = ρ := by ring
  have hseg : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ e.target ∧ S.ChartT e he (z + (t - t₁) • u) u :=
    fun t ht => hball (show (z + (t - t₁) • u, u) ∈ Metric.ball (e (σ b'), D) ρ by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.1 (hpt t ht)).trans (half_lt_self hρ)) hu)
  have hℓ := S.isPiece_chartLine he ht₁b (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
  have hℓ0 : e.symm (z + (t₁ - t₁) • u) = c t₁ := by
    rw [sub_self, zero_smul, add_zero, e.left_inv (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).1,
      heq ⟨hb₀t₁.le, ht₁b.le⟩]
  have hℓ1 : e.symm (z + (b' - t₁) • u) = y := by
    simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel, e.left_inv hys]
  have hc₁ : S.IsTimelikeCurve c a t₁ := hc.restrict le_rfl hat₁ ht₁b.le
  have hglue := hc₁.glue (PW.piece _ hℓ (fun t _ => rfl) : S.IsTimelikeCurve _ t₁ b') hℓ0.symm
  refine ⟨_, hglue, by simp [hat₁.le], by simp [not_le.2 ht₁b, hℓ1], ?_⟩
  -- proper time
  have hglueA : S.IsTimelikeCurve (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      a t₁ := hglue.restrict le_rfl hat₁ ht₁b.le
  have hglueB : S.IsTimelikeCurve (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      t₁ b' := hglue.restrict hat₁.le ht₁b le_rfl
  rw [S.pw_properTime_add hglueA hglueB, S.pw_properTime_add hc₁ (hc.restrict hat₁.le ht₁b le_rfl)]
  have e1 : S.properTime (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) a t₁ =
      S.properTime c a t₁ := S.properTime_congr hat₁.le fun t ht => by simp [ht.2]
  have e2 : S.properTime c t₁ b' = S.properTime σ t₁ b' :=
    S.properTime_congr ht₁b.le fun t ht => heq ⟨hb₀t₁.le.trans ht.1, ht.2⟩
  rw [e1, e2]
  have := S.pw_properTime_nonneg hglueB
  linarith

/-- **Start-point perturbation** (time reversal of `exists_end_nbhd`). -/
theorem exists_start_nbhd {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) :
    ∃ U ∈ 𝓝 (c a), ∀ x ∈ U, ∃ c' : ℝ → X, S.IsTimelikeCurve c' a b ∧ c' a = x ∧ c' b = c b ∧
      S.properTime c a b - η < S.properTime c' a b := by
  obtain ⟨U, hU, hUc⟩ := S.rev.exists_end_nbhd hc.reverse hη
  simp only [neg_neg] at hU
  refine ⟨U, hU, fun x hx => ?_⟩
  obtain ⟨c', hc', h0, h1, hL⟩ := hUc x hx
  refine ⟨fun t => c' (-t), by simpa using hc'.of_rev, by simpa using h1, by simpa using h0, ?_⟩
  have e1 := S.properTime_comp_neg c' (-b) (-a)
  have e2 := S.properTime_comp_neg c a b
  simp only [neg_neg, rev_properTime] at e1 e2 hL
  rw [e1]; rw [← e2]; exact hL

/-- **Openness of `≪` and lower semicontinuity of length.** -/
theorem chron_open_len {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) :
    ∃ U ∈ 𝓝 (c a), ∃ V ∈ 𝓝 (c b), ∀ x ∈ U, ∀ y ∈ V, ∃ (c' : ℝ → X) (a' b' : ℝ),
      S.IsTimelikeCurve c' a' b' ∧ c' a' = x ∧ c' b' = y ∧
      S.properTime c a b - η < S.properTime c' a' b' := by
  have hab := hc.lt
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have h₁ := hc.restrict le_rfl ham hmb.le
  have h₂ := hc.restrict ham.le hmb le_rfl
  obtain ⟨U, hU, hUc⟩ := S.exists_start_nbhd h₁ (half_pos hη)
  obtain ⟨V, hV, hVc⟩ := S.exists_end_nbhd h₂ (half_pos hη)
  refine ⟨U, hU, V, hV, fun x hx y hy => ?_⟩
  obtain ⟨c₁, hc₁, hc₁a, hc₁m, hL₁⟩ := hUc x hx
  obtain ⟨c₂, hc₂, hc₂m, hc₂b, hL₂⟩ := hVc y hy
  have hglue := hc₁.glue hc₂ (hc₁m.trans hc₂m.symm)
  refine ⟨_, a, b, hglue, by simp [ham.le, hc₁a], by simp [not_le.2 hmb, hc₂b], ?_⟩
  rw [S.pw_properTime_add (hglue.restrict le_rfl ham hmb.le) (hglue.restrict ham.le hmb le_rfl),
    S.pw_properTime_add h₁ h₂]
  have e1 : S.properTime (fun t => if t ≤ m then c₁ t else c₂ t) a m = S.properTime c₁ a m :=
    S.properTime_congr ham.le fun t ht => by simp [ht.2]
  have e2 : S.properTime (fun t => if t ≤ m then c₁ t else c₂ t) m b = S.properTime c₂ m b := by
    refine S.properTime_congr hmb.le fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hc₁m.trans hc₂m.symm]
    · simp [not_le.2 h]
  rw [e1, e2]; linarith

theorem chron_open {x y : X} (h : S.Chron x y) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V, S.Chron x' y' := by
  obtain ⟨c, a, b, hc, rfl, rfl⟩ := h
  obtain ⟨U, hU, V, hV, h⟩ := S.chron_open_len hc one_pos
  exact ⟨U, hU, V, hV, fun x hx y hy => by
    obtain ⟨c', a', b', hc', h0, h1, -⟩ := h x hx y hy
    exact ⟨c', a', b', hc', h0, h1⟩⟩

/-- `I⁺(x)` is open. -/
theorem isOpen_chronFuture (x : X) : IsOpen {y | S.Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U, hU, V, hV, h⟩ := S.chron_open hy
  exact Filter.mem_of_superset hV fun y' hy' => h x (mem_of_mem_nhds hU) y' hy'

/-- `I⁻(y)` is open. -/
theorem isOpen_chronPast (y : X) : IsOpen {x | S.Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, V, hV, h⟩ := S.chron_open hx
  exact Filter.mem_of_superset hU fun x' hx' => h x' hx' y (mem_of_mem_nhds hV)

end LorentzSpacetime

end SingularityLab.Geometry
