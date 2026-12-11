import SingularityLab.Geometry.LocalCausal

/-!
# SG-03 A6: local causal charts on the space-time

* `UNData.shrink`: uniform normal data with a smaller ball.
* `LCChart p`: an atlas chart around `p` with uniform normal data such that the time vector at the
  centre is future timelike on the whole ball (`exists_lcChart`: every point has one).
* `LCChart.causal_curve`, `LCChart.timelike_curve`: for a piecewise `C¹` future causal (timelike)
  curve inside the chart region, with base point `x` in the region, the radial vector
  `Φ(e x, e (c t))` stays in the closed future cone (becomes future timelike), and the proper time
  of the curve is bounded by the growth of the radial proper time `√(-g(Φ, Φ))`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E} {x₀ : E}

/-- Uniform normal data with a smaller ball. -/
def UNData.shrink (D : M.UNData x₀) (r' : ℝ) (hr' : 0 < r') (hle : r' ≤ D.r) : M.UNData x₀ where
  ρ := D.ρ
  ρ_pos := D.ρ_pos
  r := r'
  r_pos := hr'
  r_le := hle.trans D.r_le
  dom := D.dom
  inj := D.inj
  dinj := D.dinj
  Φ := D.Φ
  Φ_mem := fun x hx y hy => D.Φ_mem x (Metric.ball_subset_ball hle hx) y
    (Metric.ball_subset_ball hle hy)
  exp_Φ := fun x hx y hy => D.exp_Φ x (Metric.ball_subset_ball hle hx) y
    (Metric.ball_subset_ball hle hy)
  smooth := D.smooth.mono (prod_mono (Metric.ball_subset_ball hle) (Metric.ball_subset_ball hle))

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Local causal chart** at `p`. -/
structure LCChart (p : X) where
  e : OpenPartialHomeomorph X E
  he : e ∈ atlas E X
  hp : p ∈ e.source
  D : (S.metric e he).UNData (e p)
  hT : ∀ y ∈ Metric.ball (e p) D.r, S.ChartT e he y (S.timeField e he (e p))

variable {S}

namespace LCChart

variable {p : X} (L : S.LCChart p)

/-- The region of `X` covered by the uniform ball. -/
def R : Set X := L.e.source ∩ L.e ⁻¹' Metric.ball (L.e p) L.D.r

theorem isOpen_R : IsOpen L.R :=
  L.e.continuousOn.isOpen_inter_preimage L.e.open_source Metric.isOpen_ball

theorem mem_R_self : p ∈ L.R := ⟨L.hp, Metric.mem_ball_self L.D.r_pos⟩

theorem R_mem_nhds : L.R ∈ 𝓝 p := L.isOpen_R.mem_nhds L.mem_R_self

theorem mem_ball {x : X} (hx : x ∈ L.R) : L.e x ∈ Metric.ball (L.e p) L.D.r := hx.2

/-- Local causal relation (closed future cone of the radial vector). -/
def Rel (x y : X) : Prop := S.ChartCb L.e L.he (L.e x) (L.D.Φ (L.e x) (L.e y))

/-- Local chronological relation (future timelike radial vector). -/
def RelT (x y : X) : Prop := S.ChartT L.e L.he (L.e x) (L.D.Φ (L.e x) (L.e y))

theorem rel_self {x : X} (hx : x ∈ L.R) : L.Rel x x := by
  simp only [Rel, L.D.Φ_self (L.mem_ball hx)]; simp [ChartCb]

end LCChart

variable (S)

theorem exists_lcChart (p : X) : Nonempty (S.LCChart p) := by
  set e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  have hpt : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hU : e p ∈ (S.metric e he).U := by rw [S.domain]; exact hpt
  obtain ⟨D₀⟩ := LorentzMetric.exists_UNData hU
  set T₀ := S.timeField e he (e p)
  have hT₀ : S.ChartT e he (e p) T₀ := ⟨timeField_neg hpt, timeField_neg hpt⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_chartT he) (e p, T₀) ⟨hpt, hT₀⟩
  set r' := min D₀.r ε
  have hr' : 0 < r' := lt_min D₀.r_pos hε
  refine ⟨⟨e, he, mem_chart_source E p, D₀.shrink r' hr' (min_le_left _ _), fun y hy => ?_⟩⟩
  have : (y, T₀) ∈ Metric.ball (e p, T₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _)) hε
  exact (hball this).2

variable {S}

namespace LCChart

variable {p : X} (L : S.LCChart p)

/-- Chart data of a piece inside the chart region. -/
theorem piece_chart {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ} (hσ : IsPiece K σ a b)
    (hR : ∀ t ∈ Icc a b, σ t ∈ L.R) :
    (∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun s => L.e (σ s)) t) ∧
      (∀ t ∈ Icc a b, S.ptInt σ t = chartSpeed (S := S) (he := L.he) (fun s => L.e (σ s)) t) := by
  refine ⟨fun t ht => (hσ.c1 t ht).chart L.he (hR t ht).1, fun t ht => ?_⟩
  have hd := (hσ.c1 t ht).curveDiffAt
  simp only [ptInt, chartSpeed, S.gA_chart L.he (hR t ht).1]
  rw [deriv_chart hd L.he (hR t ht).1]

theorem properTime_piece {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ} (hσ : IsPiece K σ a b)
    (hR : ∀ t ∈ Icc a b, σ t ∈ L.R) :
    S.properTime σ a b = ∫ t in a..b, chartSpeed (S := S) (he := L.he) (fun s => L.e (σ s)) t := by
  rw [properTime_eq_ptInt]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hσ.lt.le] at ht
  exact (L.piece_chart hσ hR).2 t ht

/-- **Causal curves in a local causal chart.** -/
theorem causal_curve {x : X} (hx : x ∈ L.R) {c : ℝ → X} {a b : ℝ} (hc : S.IsCausalCurve c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ L.R) (h0 : L.Rel x (c a)) :
    L.Rel x (c b) ∧ (L.RelT x (c a) → L.RelT x (c b)) ∧
      S.properTime c a b ≤ radRho L.D (L.e x) (L.e (c b)) - radRho L.D (L.e x) (L.e (c a)) := by
  unfold IsCausalCurve at hc
  induction hc with
  | @piece a b σ hσ heq =>
    have hσR : ∀ t ∈ Icc a b, σ t ∈ L.R := fun t ht => heq ht ▸ hcR t ht
    obtain ⟨hη, -⟩ := L.piece_chart hσ hσR
    have hcone : ∀ t ∈ Icc a b, S.ChartCb L.e L.he (L.e (σ t)) (deriv (fun s => L.e (σ s)) t) :=
      fun t ht => ((S.cCone_vel_iff_chart (hσ.c1 t ht).curveDiffAt L.he (hσR t ht).1).1
        (hσ.cone t ht)).cb
    have ha : c a = σ a := heq ⟨le_rfl, hσ.lt.le⟩
    have hb : c b = σ b := heq ⟨hσ.lt.le, le_rfl⟩
    obtain ⟨hcb, hanti, hlen⟩ := local_causal_piece L.D L.hT (L.mem_ball hx) hσ.lt.le hη
      (fun t ht => L.mem_ball (hσR t ht)) hcone (by rw [← ha]; exact h0)
    refine ⟨by rw [hb]; exact hcb b ⟨hσ.lt.le, le_rfl⟩, fun hT => ?_, ?_⟩
    · have hQ := hanti ⟨le_rfl, hσ.lt.le⟩ ⟨hσ.lt.le, le_rfl⟩ hσ.lt.le
      simp only at hQ
      rw [hb]
      refine chartT_of_cb (target_of_W L.D (L.mem_ball hx)) (hcb b ⟨hσ.lt.le, le_rfl⟩) ?_
      have := hT.1; rw [ha] at this; linarith
    · rw [S.properTime_congr hσ.lt.le heq, L.properTime_piece hσ hσR, ha, hb]; exact hlen
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab := h₁.le IsPiece.lt'
    have hbd := h₂.le IsPiece.lt'
    obtain ⟨r1, t1, l1⟩ := ih₁ (fun t ht => hcR t ⟨ht.1, ht.2.trans hbd⟩) h0
    obtain ⟨r2, t2, l2⟩ := ih₂ (fun t ht => hcR t ⟨hab.trans ht.1, ht.2⟩) r1
    refine ⟨r2, fun h => t2 (t1 h), ?_⟩
    rw [S.pw_properTime_add h₁ h₂]; linarith

/-- **Timelike curves in a local causal chart.** -/
theorem timelike_curve {x : X} (hx : x ∈ L.R) {c : ℝ → X} {a b : ℝ}
    (hc : S.IsTimelikeCurve c a b) (hcR : ∀ t ∈ Icc a b, c t ∈ L.R) (h0 : L.Rel x (c a)) :
    L.RelT x (c b) := by
  unfold IsTimelikeCurve at hc
  induction hc with
  | @piece a b σ hσ heq =>
    have hσR : ∀ t ∈ Icc a b, σ t ∈ L.R := fun t ht => heq ht ▸ hcR t ht
    obtain ⟨hη, -⟩ := L.piece_chart hσ hσR
    have hcone : ∀ t ∈ Icc a b, S.ChartT L.e L.he (L.e (σ t)) (deriv (fun s => L.e (σ s)) t) :=
      fun t ht => (S.tCone_vel_iff_chart (hσ.c1 t ht).curveDiffAt L.he (hσR t ht).1).1
        (hσ.cone t ht)
    have ha : c a = σ a := heq ⟨le_rfl, hσ.lt.le⟩
    have hb : c b = σ b := heq ⟨hσ.lt.le, le_rfl⟩
    obtain ⟨hT, -⟩ := local_timelike_piece L.D (L.mem_ball hx) hσ.lt hη
      (fun t ht => L.mem_ball (hσR t ht)) hcone (by rw [← ha]; exact h0)
    rw [hb]; exact hT b ⟨hσ.lt, le_rfl⟩
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab := h₁.le IsPiece.lt'
    have hbd := h₂.le IsPiece.lt'
    have r1 := ih₁ (fun t ht => hcR t ⟨ht.1, ht.2.trans hbd⟩) h0
    exact ih₂ (fun t ht => hcR t ⟨hab.trans ht.1, ht.2⟩) r1.cb

/-! ### From the local relations to `≪` and `≤` -/

end LCChart

theorem c1At_chartCurve {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {η : ℝ → E} {t : ℝ}
    (hη : ContDiffAt ℝ 1 η t) (hmem : η t ∈ e.target) :
    C1At (E := E) (fun s => e.symm (η s)) t ∧
      (fun s => e (e.symm (η s))) =ᶠ[𝓝 t] η ∧ e.symm (η t) ∈ e.source := by
  have hev : (fun s => e (e.symm (η s))) =ᶠ[𝓝 t] η := by
    filter_upwards [hη.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with s hs
    exact e.right_inv hs
  have hsrc : e.symm (η t) ∈ e.source := e.map_target hmem
  have hcont : ContinuousAt (fun s => e.symm (η s)) t :=
    (e.continuousAt_symm hmem).comp (f := η) hη.continuousAt
  exact ⟨c1At_of_chart hcont he hsrc (hη.congr_of_eventuallyEq hev), hev, hsrc⟩

theorem isPiece_chartT {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ}
    (hab : a < b) {η : ℝ → E} (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hmem : ∀ t ∈ Icc a b, η t ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.ChartT e he (η t) (deriv η t)) :
    IsPiece S.TCone (fun t => e.symm (η t)) a b := by
  refine ⟨hab, fun t ht => (c1At_chartCurve he (hη t ht) (hmem t ht)).1, fun t ht => ?_⟩
  obtain ⟨hc1, hev, hsrc⟩ := c1At_chartCurve he (hη t ht) (hmem t ht)
  rw [S.tCone_vel_iff_chart hc1.curveDiffAt he hsrc, hev.deriv_eq, e.right_inv (hmem t ht)]
  exact hcone t ht

theorem isPiece_chartC {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ}
    (hab : a < b) {η : ℝ → E} (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hmem : ∀ t ∈ Icc a b, η t ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.ChartC e he (η t) (deriv η t)) :
    IsPiece S.CCone (fun t => e.symm (η t)) a b := by
  refine ⟨hab, fun t ht => (c1At_chartCurve he (hη t ht) (hmem t ht)).1, fun t ht => ?_⟩
  obtain ⟨hc1, hev, hsrc⟩ := c1At_chartCurve he (hη t ht) (hmem t ht)
  rw [S.cCone_vel_iff_chart hc1.curveDiffAt he hsrc, hev.deriv_eq, e.right_inv (hmem t ht)]
  exact hcone t ht

theorem chartC_smul {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E} {l : ℝ}
    (hl : 0 < l) (h : S.ChartC e he y u) : S.ChartC e he y (l • u) := by
  refine ⟨smul_ne_zero hl.ne' h.1, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.2.1, mul_pos hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hl h.2.2

/-- The radial curve `s ↦ expC x (s • w)` on `[0,1]` in a chart. -/
theorem radial_chart_data {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x w : E}
    (hfl : ((1 : ℝ), (x, w)) ∈ (S.metric e he).flowDom) :
    (∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun s => (S.metric e he).expC x (s • w)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (S.metric e he).expC x (s • w) ∈ e.target) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => (S.metric e he).expC x (s • w)) s =
        fderiv ℝ ((S.metric e he).expC x) (s • w) w) := by
  set M := S.metric e he
  have hx : x ∈ M.U := hfl.1
  obtain ⟨h0, -, -, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  have hsub : Icc (0 : ℝ) 1 ⊆ (M.maxG (x, w)).2 := hσ.isPreconnected.Icc_subset h0 hfl.2
  have hg := LorentzMetric.radial_isGeodesic (w := w) hx
  refine ⟨fun s hs => ((hg.contDiffOn).contDiffAt (hg.isOpen.mem_nhds (hsub hs))).of_le
      (by exact_mod_cast le_top), fun s hs => ?_, fun s hs => ?_⟩
  · have := LorentzMetric.expC_mem_U (LorentzMetric.flowDom_smul hfl hs)
    rwa [S.domain] at this
  · exact (LorentzMetric.hasDerivAt_radial (LorentzMetric.flowDom_smul hfl hs)).deriv

/-- Velocities of a radial geodesic with future timelike (causal) initial vector. -/
theorem radial_vel_cone {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x w : E}
    (hfl : ((1 : ℝ), (x, w)) ∈ (S.metric e he).flowDom) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.ChartT e he x w → S.ChartT e he ((S.metric e he).expC x (s • w))
      (fderiv ℝ ((S.metric e he).expC x) (s • w) w)) ∧
    (S.ChartC e he x w → S.ChartC e he ((S.metric e he).expC x (s • w))
      (fderiv ℝ ((S.metric e he).expC x) (s • w) w)) := by
  set M := S.metric e he
  have hx : x ∈ M.U := hfl.1
  have hfls := LorentzMetric.flowDom_smul hfl hs
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    simp only [zero_smul, LorentzMetric.fderiv_expC_zero hx, LorentzMetric.expC_zero hx]
    exact ⟨id, id⟩
  have hlin : fderiv ℝ (M.expC x) (s • w) (s • w) = s • fderiv ℝ (M.expC x) (s • w) w := by
    rw [map_smul]
  have hinv : fderiv ℝ (M.expC x) (s • w) w = s⁻¹ • fderiv ℝ (M.expC x) (s • w) (s • w) := by
    rw [hlin, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine ⟨fun hT => ?_, fun hC => ?_⟩
  · rw [hinv]
    exact chartT_smul (inv_pos.2 hpos) (radial_future_timelike hfls (chartT_smul hpos hT))
  · obtain ⟨h1, -⟩ := radial_future hfls (chartC_smul hpos hC)
    rw [hinv]
    exact chartC_smul (inv_pos.2 hpos) h1

namespace LCChart

variable {p : X} (L : S.LCChart p)

theorem radial_curve {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) :
    let c : ℝ → X := fun s => L.e.symm ((S.metric L.e L.he).expC (L.e x)
      (s • L.D.Φ (L.e x) (L.e y)))
    c 0 = x ∧ c 1 = y ∧ ((1 : ℝ), (L.e x, L.D.Φ (L.e x) (L.e y))) ∈ (S.metric L.e L.he).flowDom := by
  intro c
  have hxU : L.e x ∈ (S.metric L.e L.he).U := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
  refine ⟨?_, ?_, L.D.flowDom_Φ (L.mem_ball hx) (L.mem_ball hy)⟩
  · simp only [c, zero_smul, LorentzMetric.expC_zero hxU, L.e.left_inv hx.1]
  · simp only [c, one_smul, L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hy), L.e.left_inv hy.1]

theorem chron_of_relT {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.RelT x y) : S.Chron x y := by
  obtain ⟨h0, h1, hfl⟩ := L.radial_curve hx hy
  obtain ⟨hd1, hd2, hd3⟩ := S.radial_chart_data L.he hfl
  refine ⟨_, 0, 1, PW.piece _ (S.isPiece_chartT L.he zero_lt_one hd1 hd2 fun s hs => ?_)
    fun _ _ => rfl, h0, h1⟩
  rw [hd3 s hs]
  exact (S.radial_vel_cone L.he hfl hs).1 h

theorem caus_of_rel {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.Rel x y) : S.Caus x y := by
  by_cases hw : L.D.Φ (L.e x) (L.e y) = 0
  · left
    have hxU : L.e x ∈ (S.metric L.e L.he).U := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
    have := L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hy)
    rw [hw, LorentzMetric.expC_zero hxU] at this
    exact L.e.injOn hx.1 hy.1 this
  right
  obtain ⟨h0, h1, hfl⟩ := L.radial_curve hx hy
  obtain ⟨hd1, hd2, hd3⟩ := S.radial_chart_data L.he hfl
  have hC : S.ChartC L.e L.he (L.e x) (L.D.Φ (L.e x) (L.e y)) :=
    chartC_of_cb (target_of_W L.D (L.mem_ball hx)) h hw
  refine ⟨_, 0, 1, PW.piece _ (S.isPiece_chartC L.he zero_lt_one hd1 hd2 fun s hs => ?_)
    fun _ _ => rfl, h0, h1⟩
  rw [hd3 s hs]
  exact (S.radial_vel_cone L.he hfl hs).2 hC

end LCChart

/-! ### Push-up -/

/-- **Push-up**: `x ≤ y ≪ z ⇒ x ≪ z`. -/
theorem Caus.trans_chron {x y z : X} (h₁ : S.Caus x y) (h₂ : S.Chron y z) : S.Chron x z := by
  classical
  rcases h₁ with rfl | ⟨c, a, b, hc, rfl, rfl⟩
  · exact h₂
  have hab := hc.lt
  have hcc := hc.continuousOn
  by_contra hcon
  set A := {t | t ∈ Icc a b ∧ ¬ S.Chron (c t) z}
  have hAc : IsClosed A := by
    have := hcc.preimage_isClosed_of_isClosed isClosed_Icc (S.isOpen_chronPast z).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' {u | S.Chron u z}ᶜ := by ext t; simp [A]
    rw [hAeq]; exact this
  have hAne : A.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, hcon⟩
  have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set ts := sSup A
  have htsA : ts ∈ A := hAc.csSup_mem hAne hAb
  have htsb : ts < b := lt_of_le_of_ne htsA.1.2 fun h => htsA.2 (h ▸ h₂)
  have hafter : ∀ t ∈ Ioc ts b, S.Chron (c t) z := fun t ht => by
    by_contra hn
    exact absurd (le_csSup hAb ⟨⟨htsA.1.1.trans ht.1.le, ht.2⟩, hn⟩) (not_le.2 ht.1)
  -- local chart at `c ts`
  obtain ⟨L⟩ := S.exists_lcChart (c ts)
  have hcont : ContinuousWithinAt c (Icc a b) ts := hcc ts htsA.1
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.preimage_mem_nhdsWithin L.R_mem_nhds)
  set t₁ := min b (ts + δ / 2)
  have hts1 : ts < t₁ := lt_min htsb (by linarith)
  have ht₁b : t₁ ≤ b := min_le_left _ _
  have hseg : ∀ t ∈ Icc ts t₁, c t ∈ L.R := fun t ht => by
    refine hδR ⟨?_, ⟨htsA.1.1.trans ht.1, ht.2.trans ht₁b⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right b (ts + δ / 2)]
  obtain ⟨κ, a', b', hκ, hκa, hκb⟩ := hafter t₁ ⟨hts1, ht₁b⟩
  have hκc := hκ.continuousOn
  have hab' := hκ.lt
  have hR1 : κ a' ∈ L.R := hκa ▸ hseg t₁ ⟨hts1.le, le_rfl⟩
  obtain ⟨δ', hδ', hδ'R⟩ := Metric.mem_nhdsWithin_iff.1
    ((hκc a' ⟨le_rfl, hab'.le⟩).preimage_mem_nhdsWithin (L.isOpen_R.mem_nhds hR1))
  set a'' := min ((a' + b') / 2) (a' + δ' / 2)
  have ha'a'' : a' < a'' := lt_min (by linarith) (by linarith)
  have ha''b' : a'' < b' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hκseg : ∀ t ∈ Icc a' a'', κ t ∈ L.R := fun t ht => by
    refine hδ'R ⟨?_, ⟨ht.1, ht.2.trans ha''b'.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ((a' + b') / 2) (a' + δ' / 2)]
  have hpR : c ts ∈ L.R := hseg ts ⟨le_rfl, hts1.le⟩
  obtain ⟨hrel, -, -⟩ := L.causal_curve hpR (hc.restrict htsA.1.1 hts1 ht₁b) hseg (L.rel_self hpR)
  have hrelT := L.timelike_curve hpR (hκ.restrict le_rfl ha'a'' ha''b'.le) hκseg
    (by rw [hκa]; exact hrel)
  have h1 : S.Chron (c ts) (κ a'') := L.chron_of_relT hpR (hκseg a'' ⟨ha'a''.le, le_rfl⟩) hrelT
  have h2 : S.Chron (κ a'') z := ⟨κ, a'', b', hκ.restrict ha'a''.le ha''b' le_rfl, rfl, hκb⟩
  exact htsA.2 (h1.trans h2)

/-- **Push-up**: `x ≪ y ≤ z ⇒ x ≪ z`. -/
theorem Chron.trans_caus {x y z : X} (h₁ : S.Chron x y) (h₂ : S.Caus y z) : S.Chron x z := by
  have := ((S.rev_caus).2 h₂).trans_chron ((S.rev_chron).2 h₁)
  exact (S.rev_chron).1 this


end LorentzSpacetime

end SingularityLab.Geometry
