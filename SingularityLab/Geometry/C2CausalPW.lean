import SingularityLab.Geometry.C2CausalPiece

/-!
# SG-27 M1d: actual finite piecewise `C¹` curves — proper time and local comparison

* `PWC2.lt`, `PWC2.mono`: the metric-free skeleton.
* `c1_eventually`, `speed_eventuallyEq`, `continuousAt_speed`: an actual curve that is `C¹` at `t`
  (preferred chart, two-sided) is `C¹` near `t` in every atlas chart containing `σ t`, and its
  actual proper-time integrand `√(-gA(vel,vel))` agrees near `t` with the chart integrand
  (`gA_vel_chart`), hence is continuous at `t`.
* `pwProperTimeProps`: integrability (each piece continuous on its closed interval; `c` agrees with
  the piece on the open interval, junctions are a null set), identification with the piece
  integral, additivity; timelike pieces are causal pieces.  No derivative of `c` at a junction is
  used.
* `piece_chart_cone(T)`: chart dictionary of the actual cones (`gA_vel_chart`, `deriv_chart`,
  `isFutureVecC2_iff_chart`).
* `pw_compare`, `pw_compare_timelike`: the finite piecewise comparison inside
  `R = chartBallSet e x₀ r` from the single pieces of `C2CausalPiece`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}

theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mono (hQQ : ∀ σ a b, Q σ a b → Q' σ a b) (h : PWC2 Q c a b) : PWC2 Q' c a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ (hQQ _ _ _ hσ) heq
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

end PWC2

namespace PWC2

/-- Transport a finite piecewise curve along an endpoint-preserving equality on its whole
parameter interval.  The `hQlt` hypothesis lets the inductive trans case restrict the equality to
each subinterval. -/
theorem congr
    {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop} {c c' : ℝ → Y} {a b : ℝ}
    (hQlt : ∀ {σ s t}, Q σ s t → s < t)
    (h : PWC2 Q c a b) (heq : EqOn c c' (Icc a b)) : PWC2 Q c' a b := by
  induction h with
  | piece σ hσ hσeq =>
      exact PWC2.piece σ hσ (fun t ht => (heq ht).symm.trans (hσeq ht))
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
      have hab : a ≤ b := (h₁.lt (fun _ _ _ hσ => hQlt hσ)).le
      have hbd : b ≤ d := (h₂.lt (fun _ _ _ hσ => hQlt hσ)).le
      exact PWC2.trans
        (ih₁ (fun t ht => heq ⟨ht.1, ht.2.trans hbd⟩))
        (ih₂ (fun t ht => heq ⟨hab.trans ht.1, ht.2⟩))

/-- Positive affine reparametrisation of a finite piecewise curve.  The hypothesis `hQ`
transports one piece; the concatenation shape is purely metric-free. -/
theorem comp_affine
    {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b l m : ℝ}
    (hQ : ∀ {σ s t}, Q σ s t →
      Q' (fun u => σ (l * u + m)) ((s - m) / l) ((t - m) / l))
    (h : PWC2 Q c a b) (hl : 0 < l) :
    PWC2 Q' (fun u => c (l * u + m)) ((a - m) / l) ((b - m) / l) := by
  induction h with
  | piece σ hσ heq =>
      apply PWC2.piece (fun u => σ (l * u + m)) (hQ hσ)
      intro u hu
      apply heq
      constructor
      · have h₁ := (div_le_iff₀ hl).1 hu.1
        linarith
      · have h₂ := (le_div_iff₀ hl).1 hu.2
        linarith
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
      exact PWC2.trans ih₁ ih₂

end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc

/-- Generic restriction of a finite `PWC2` concatenation. -/
theorem pwc2_restrict {Q : (ℝ → X) → ℝ → ℝ → Prop}
    (hR : ∀ σ a b s t, Q σ a b → a ≤ s → s < t → t ≤ b → Q σ s t)
    {c : ℝ → X} {a b : ℝ} (h : PWC2 Q c a b) :
    ∀ {s t : ℝ}, a ≤ s → s < t → t ≤ b → PWC2 Q c s t := by
  induction h with
  | piece σ hσ heq =>
    intro s t has hst htb
    exact .piece σ (hR _ _ _ _ _ hσ has hst htb) fun u hu =>
      heq ⟨has.trans hu.1, hu.2.trans htb⟩
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro s t has hst htd
    rcases le_or_gt t b with htb | hbt
    · exact ih₁ has hst htb
    · rcases le_or_gt b s with hbs | hsb
      · exact ih₂ hbs hst htd
      · exact .trans (ih₁ has hsb le_rfl) (ih₂ le_rfl hbt htd)

/-- Continuity of one actual C² causal piece. -/
theorem CCPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt

/-- Continuity of one actual C² timelike piece. -/
theorem TLPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt

/-- A finite piecewise actual C² causal curve is continuous on its full closed parameter segment. -/
theorem IsPWFutureCausalC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureCausalC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => CCPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² causal curve to a strictly shorter closed segment. -/
theorem IsPWFutureCausalC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureCausalC2 c s t := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb

/-- A finite piecewise actual C² timelike curve is continuous on its full closed parameter segment. -/
theorem IsPWFutureTimelikeC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureTimelikeC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => TLPiece.continuousOn hσ) h

/-- Restrict a finite piecewise actual C² timelike curve to a strictly shorter closed segment. -/
theorem IsPWFutureTimelikeC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureTimelikeC2 c s t := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb

theorem c1_eventually {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ∀ᶠ s in 𝓝 t, σ s ∈ e.source ∧ ContinuousAt σ s ∧ ContDiffAt ℝ 1 (fun r => e (σ r)) s := by
  have hce := contDiffAt_chart_of_pref hc h he ht
  have hev := eventually_mem_source hc ht
  have hcd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 (fun s => e (σ s)) s := hce.eventually (by simp)
  filter_upwards [hev.eventually_nhds, hcd] with s hs hcs
  refine ⟨hs.self_of_nhds, ?_, hcs⟩
  have h1 : ContinuousAt (fun s => e.symm (e (σ s))) s :=
    (e.continuousAt_symm (e.map_source hs.self_of_nhds)).comp (f := fun s => e (σ s))
      hcs.continuousAt
  exact h1.congr (hs.mono fun u hu => e.left_inv hu)

theorem curveDiffAt_of_c1 {σ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hs : σ t ∈ e.source) (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun r => e (σ r)) t) : CurveDiffAt (E := E) σ t :=
  ⟨hc, (contDiffAt_pref_of_chart hc he hs h).differentiableAt (by norm_num)⟩

theorem speed_eventuallyEq {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) =ᶠ[𝓝 t]
      S.chartSpeedC2 e he (fun s => e (σ s)) := by
  filter_upwards [c1_eventually hc h he ht] with s hs
  simp only [chartSpeedC2]
  rw [S.gA_vel_chart (curveDiffAt_of_c1 he hs.1 hs.2.1 hs.2.2) he hs.1]

theorem continuousAt_speed {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t) :
    ContinuousAt (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) t := by
  have he := chart_mem_atlas E (σ t)
  have ht := mem_chart_source E (σ t)
  have := continuousAt_chartSpeedC2 (S := S) (he := he)
    (contDiffAt_chart_of_pref hc h he ht) ((chartAt E (σ t)).map_source ht)
  exact this.congr (speed_eventuallyEq hc h he ht).symm

theorem CCPiece.continuousOn_speed {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) (Icc a b) :=
  fun t ht => (continuousAt_speed (h.2 t ht).1 (h.2 t ht).2.1).continuousWithinAt

theorem speed_congr {c σ : ℝ → X} {t : ℝ} (h : c =ᶠ[𝓝 t] σ) :
    Real.sqrt (-(S.gA c (vel c) (vel c) t)) = Real.sqrt (-(S.gA σ (vel σ) (vel σ) t)) := by
  simp only [gA, vel_congr (E := E) h, h.self_of_nhds]

theorem speed_eqOn {c σ : ℝ → X} {a b : ℝ} (heq : EqOn c σ (Icc a b)) :
    EqOn (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t)))
      (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) (Ioo a b) := fun _ ht =>
  speed_congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    fun _ hu => heq (Ioo_subset_Icc_self hu))

theorem pw_integrable {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureCausalC2 c a b) :
    IntervalIntegrable (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t))) volume a b := by
  unfold IsPWFutureCausalC2 at h
  induction h with
  | @piece a b σ hσ heq =>
    have hσ' : S.CCPiece σ a b := hσ
    have hi : IntervalIntegrable (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) volume a b :=
      (CCPiece.continuousOn_speed hσ').intervalIntegrable_of_Icc hσ'.1.le
    rw [intervalIntegrable_iff] at hi ⊢
    exact hi.congr (aeEq_uIoc_of_eqOn_Ioo hσ'.1.le (speed_eqOn heq).symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pw_properTime_add {c : ℝ → X} {a b d : ℝ} (h₁ : S.IsPWFutureCausalC2 c a b)
    (h₂ : S.IsPWFutureCausalC2 c b d) :
    S.properTimeC2 c a d = S.properTimeC2 c a b + S.properTimeC2 c b d :=
  (intervalIntegral.integral_add_adjacent_intervals (pw_integrable h₁) (pw_integrable h₂)).symm

theorem properTime_congr_piece {c σ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (heq : EqOn c σ (Icc a b)) : S.properTimeC2 c a b = S.properTimeC2 σ a b := by
  unfold properTimeC2
  refine intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ?_)
  exact aeEq_uIoc_of_eqOn_Ioo hab (speed_eqOn heq)

theorem TLPiece.cc {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) : S.CCPiece σ a b :=
  ⟨h.1, fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
    refine ⟨h1, h2, fun h0 => ?_, h3.le, h4⟩
    simp [gA, h0] at h3⟩

theorem pw_timelike_causal {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) :
    S.IsPWFutureCausalC2 c a b :=
  PWC2.mono (fun _ _ _ hσ => TLPiece.cc hσ) h

/-- §3 block `PWProperTimeProps`. -/
theorem pwProperTimeProps (S : LorentzSpacetimeC2 E X) : PWProperTimeProps S :=
  ⟨fun _ _ _ h => pw_integrable h, fun _ _ _ _ h₁ h₂ => pw_properTime_add h₁ h₂,
    fun _ _ _ _ hσ heq => properTime_congr_piece hσ.1.le heq,
    fun _ _ _ h => pw_timelike_causal h⟩

/-! ### Chart dictionary of the actual cones along a curve -/

theorem piece_chart_cone {σ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : σ t ∈ e.source) (hc : ContinuousAt σ t)
    (h1 : ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t) (hv0 : vel (E := E) σ t ≠ 0)
    (hgA : S.gA σ (vel σ) (vel σ) t ≤ 0) (hF : S.IsFutureVecC2 (σ t) (vel σ t)) :
    S.coneC e he (e (σ t)) (deriv (fun s => e (σ s)) t) ∧
      (S.metric e he).g (e (σ t)) (S.timeField e he (e (σ t))) (deriv (fun s => e (σ s)) t) < 0 ∧
      S.gA σ (vel σ) (vel σ) t = (S.metric e he).g (e (σ t)) (deriv (fun s => e (σ s)) t)
        (deriv (fun s => e (σ s)) t) := by
  have hd : CurveDiffAt (E := E) σ t := ⟨hc, h1.differentiableAt (by norm_num)⟩
  have hg := S.gA_vel_chart hd he ht
  have hder := deriv_chart hd he ht
  have hfut := (S.isFutureVecC2_iff_chart hgA hv0 he ht).1 hF
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hg⟩
  · rw [hder]; intro h0
    exact hv0 (trD_injective (chart_mem_atlas E (σ t)) he (mem_chart_source E (σ t)) ht
      (h0.trans (map_zero (trD (chartAt E (σ t)) e (σ t))).symm))
  · rw [← hg]; exact hgA
  · rw [hder]; exact hfut.le
  · rw [hder]; exact hfut

theorem piece_chart_coneT {σ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : σ t ∈ e.source) (hc : ContinuousAt σ t)
    (h1 : ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t)
    (hgA : S.gA σ (vel σ) (vel σ) t < 0) (hF : S.IsFutureVecC2 (σ t) (vel σ t)) :
    S.coneT e he (e (σ t)) (deriv (fun s => e (σ s)) t) := by
  have hv0 : vel (E := E) σ t ≠ 0 := fun h0 => by simp [gA, h0] at hgA
  obtain ⟨-, hfut, hg⟩ := piece_chart_cone he ht hc h1 hv0 hgA.le hF
  exact ⟨by rw [← hg]; exact hgA, hfut⟩

/-! ### Finite piecewise comparison inside `R` -/

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}

theorem logVec_apply (x y : X) : logVec e Φ x y = Φ (e x) (e y) := rfl

/-- **Finite piecewise causal comparison** (closed-cone propagation, `Q` antitone, length). -/
theorem pw_compare (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    {x : X} (hx : x ∈ chartBallSet e x₀ r) {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) :
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ r) → S.logRel0 e he Φ x (c a) →
      (∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t)) ∧
      AntitoneOn (fun t => S.logQ e he Φ x (c t)) (Icc a b) ∧
      S.properTimeC2 c a b ≤ S.logRho e he Φ x (c b) - S.logRho e he Φ x (c a) := by
  unfold IsPWFutureCausalC2 at hc
  induction hc with
  | @piece a b σ hσ heq =>
    intro hR' h0
    have hσ' : S.CCPiece σ a b := hσ
    have hab := hσ'.1
    set η : ℝ → E := fun s => e (σ s) with hη_def
    have hσt : ∀ t ∈ Icc a b, σ t ∈ e.source ∧ e (σ t) ∈ Metric.ball x₀ r := fun t ht => by
      have := hR' t ht; rw [heq ht] at this; exact this
    have hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t := fun t ht =>
      contDiffAt_chart_of_pref (hσ'.2 t ht).1 (hσ'.2 t ht).2.1 he (hσt t ht).1
    have hdict := fun t (ht : t ∈ Icc a b) => piece_chart_cone he (hσt t ht).1 (hσ'.2 t ht).1
      (hσ'.2 t ht).2.1 (hσ'.2 t ht).2.2.1 (hσ'.2 t ht).2.2.2.1 (hσ'.2 t ht).2.2.2.2
    have hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t) := fun t ht => (hdict t ht).1.2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h0' : S.coneC0 e he (e x) (Φ (e x) (η a)) := by
      have := h0; simp only [logRel0, logVec_apply] at this; rw [heq ha] at this; exact this
    obtain ⟨h1, h2, h3⟩ := piece_causal hD hκ hZ hL hR hG hT₀ hx.2 hab.le hη
      (fun t ht => (hσt t ht).2) hcone h0'
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · show S.coneC0 e he (e x) (Φ (e x) (e (c t)))
      rw [heq ht]; exact h1 t ht
    · intro s hs t ht hst
      show S.logQ e he Φ x (c t) ≤ S.logQ e he Φ x (c s)
      simp only [logQ, logVec_apply]; rw [heq hs, heq ht]; exact h2 hs ht hst
    · rw [properTime_congr_piece hab.le heq]
      have hint : S.properTimeC2 σ a b = ∫ t in a..b, S.chartSpeedC2 e he η t := by
        unfold properTimeC2
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab.le] at ht
        simp only [chartSpeedC2]
        rw [(hdict t ht).2.2]
      rw [hint]
      simp only [logRho, logQ, logVec_apply]; rw [heq ha, heq hb]
      exact h3
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro hR' h0
    have hab := h₁.lt (fun _ _ _ hσ => hσ.1)
    have hbd := h₂.lt (fun _ _ _ hσ => hσ.1)
    obtain ⟨A1, A2, A3⟩ := ih₁ (fun t ht => hR' t ⟨ht.1, ht.2.trans hbd.le⟩) h0
    obtain ⟨B1, B2, B3⟩ := ih₂ (fun t ht => hR' t ⟨hab.le.trans ht.1, ht.2⟩)
      (A1 b ⟨hab.le, le_rfl⟩)
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · rcases le_total t b with htb | hbt
      · exact A1 t ⟨ht.1, htb⟩
      · exact B1 t ⟨hbt, ht.2⟩
    · intro s hs t ht hst
      rcases le_total t b with htb | hbt
      · exact A2 ⟨hs.1, hst.trans htb⟩ ⟨ht.1, htb⟩ hst
      · rcases le_total s b with hsb | hbs
        · exact (B2 ⟨le_rfl, hbd.le⟩ ⟨hbt, ht.2⟩ hbt).trans
            (A2 ⟨hs.1, hsb⟩ ⟨hab.le, le_rfl⟩ hsb)
        · exact B2 ⟨hbs, hs.2⟩ ⟨hbt, ht.2⟩ hst
    · rw [pw_properTime_add h₁ h₂]; linarith

/-- **Finite piecewise timelike comparison**: future timelike log on `(a,b]`. -/
theorem pw_compare_timelike (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {x : X} (hx : x ∈ chartBallSet e x₀ r) {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureTimelikeC2 c a b) :
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ r) → S.logRel0 e he Φ x (c a) →
      ∀ t ∈ Ioc a b, S.logRelT e he Φ x (c t) := by
  unfold IsPWFutureTimelikeC2 at hc
  induction hc with
  | @piece a b σ hσ heq =>
    intro hR' h0
    have hσ' : S.TLPiece σ a b := hσ
    have hab := hσ'.1
    set η : ℝ → E := fun s => e (σ s) with hη_def
    have hσt : ∀ t ∈ Icc a b, σ t ∈ e.source ∧ e (σ t) ∈ Metric.ball x₀ r := fun t ht => by
      have := hR' t ht; rw [heq ht] at this; exact this
    have hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t := fun t ht =>
      contDiffAt_chart_of_pref (hσ'.2 t ht).1 (hσ'.2 t ht).2.1 he (hσt t ht).1
    have hcone : ∀ t ∈ Icc a b, S.coneT e he (η t) (deriv η t) := fun t ht =>
      piece_chart_coneT he (hσt t ht).1 (hσ'.2 t ht).1 (hσ'.2 t ht).2.1 (hσ'.2 t ht).2.2.1
        (hσ'.2 t ht).2.2.2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have h0' : S.coneC0 e he (e x) (Φ (e x) (η a)) := by
      have := h0; simp only [logRel0, logVec_apply] at this; rw [heq ha] at this; exact this
    have h1 := (piece_timelike_log hD hκ hZ hL hR hG hx.2 hab hη (fun t ht => (hσt t ht).2) hcone
      h0').1
    intro t ht
    show S.coneT e he (e x) (Φ (e x) (e (c t)))
    rw [heq (Ioc_subset_Icc_self ht)]; exact h1 t ht
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro hR' h0
    have hab := h₁.lt (fun _ _ _ hσ => hσ.1)
    have hbd := h₂.lt (fun _ _ _ hσ => hσ.1)
    have A := ih₁ (fun t ht => hR' t ⟨ht.1, ht.2.trans hbd.le⟩) h0
    have B := ih₂ (fun t ht => hR' t ⟨hab.le.trans ht.1, ht.2⟩)
      (A b ⟨hab, le_rfl⟩).c0
    intro t ht
    rcases le_or_gt t b with htb | hbt
    · exact A t ⟨ht.1, htb⟩
    · exact B t ⟨hbt, ht.2⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
