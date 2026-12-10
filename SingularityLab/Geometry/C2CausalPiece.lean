import SingularityLab.Geometry.C2CausalRadial

/-!
# SG-27 M1c: single chart pieces from a base point (actual `C²` data, null/zero boundary)

Hypotheses are only the SG-26 blocks of one actual `Exp` with log radius `r` and, for causal
pieces, one constant vector `T₀` future timelike on `B(x₀, r)`.  For a base reading `x` and a
chart curve `η` in `B(x₀,r)`, `w(t) = Φ(x, η t)`, `Q(t) = g_x(w,w)`:

* `piece_timelike_log`: future timelike `C¹` velocity and `w(a)` in the closed future cone (zero,
  null or timelike) ⇒ `w(t)` future timelike on `(a,b]` and `∫ √(-g(η′,η′)) ≤ √(-Q b) - √(-Q a)`
  (`√(-Q)` is differentiated only where `Q < 0`).
* `perturb_constants`, `timelike_perturbation`: on a compact set the actual `C²` metric is
  Lipschitz (bounded actual `Dg`), the cone constants are uniform, and the actual short
  perturbations `η + δ (t - a′) T₀` are future timelike with a step `h` independent of `a′`, `δ`.
* `piece_causal`: future causal (possibly zero) velocity and `w(a)` in the closed future cone ⇒
  `w(t)` stays in the closed future cone (limit `δ → 0` of the perturbed timelike pieces with the
  same start, chained over steps of length `h`), `Q` is antitone, the null initial segment
  `Q = 0` carries zero speed (zero integral), and the length comparison holds.

The proof structure follows the SG-03 A5 smooth module (`LocalCausal`), rewritten for the SG-26
actual `C¹` `Exp`/log/Gauss; none of its conclusions is used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem continuousAt_deriv_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)

theorem aeEq_uIoc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h)

namespace LorentzSpacetimeC2

/-- (Construction) the chart proper-time integrand `√(-g_e(η)(η′,η′))`. -/
noncomputable def chartSpeedC2 (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (η : ℝ → E) (t : ℝ) : ℝ :=
  Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t)))

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

theorem continuousAt_chartSpeedC2 {η : ℝ → E} {t : ℝ} (hη : ContDiffAt ℝ 1 η t)
    (ht : η t ∈ e.target) : ContinuousAt (S.chartSpeedC2 e he η) t := by
  have hU : η t ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      ((S.metric e he).contDiffAt_g hU).continuousAt hη.continuousAt
  have hd := continuousAt_deriv_of_c1 hη
  exact ((hg.clm_apply hd).clm_apply hd).neg.sqrt

theorem expRead_zero (hZ : ExpZeroProps S e x₀ ρ) {x : E} (hx : x ∈ Metric.ball x₀ ρ) :
    S.expRead e x 0 = x := (hZ.1 x hx).2.1

theorem fderiv_expRead_zero (hZ : ExpZeroProps S e x₀ ρ) {x : E} (hx : x ∈ Metric.ball x₀ ρ) :
    fderiv ℝ (S.expRead e x) 0 = ContinuousLinearMap.id ℝ E := (hZ.1 x hx).2.2.2.1.fderiv

/-- The radial velocity `P` at the log of a point of the ball. -/
theorem log_radial (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) (hc : S.coneC e he x (Φ x y)) :
    S.coneC e he y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) ∧
      (S.metric e he).g y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y))
        (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) = (S.metric e he).g x (Φ x y) (Φ x y) := by
  have hV := radialVelocityProps hD hκ hL hR hG x (ball_r_sub hL hx) (Φ x y) (log_mem hL hx hy)
  have h1 := hV.2.2.2.2.1 hc
  have h2 := hV.2.2.1
  rw [log_exp hL hx hy] at h1 h2
  exact ⟨h1, h2⟩

/-- **Timelike piece from a base point.** -/
theorem piece_timelike_log (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ}
    (hab : a < b) (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a))) :
    (∀ t ∈ Ioc a b, S.coneT e he x (Φ x (η t))) ∧
      ∫ t in a..b, S.chartSpeedC2 e he η t ≤
        Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
          Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))) := by
  classical
  set w : ℝ → E := fun t => Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ (S.expRead e x) (w t) (w t)
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  have hxt : x ∈ e.target := hD.1 hxρ
  have hbx : IsLorentzian ((S.metric e he).g x) := isLorentzian_target hxt
  have hTx : (S.metric e he).g x (S.timeField e he x) (S.timeField e he x) < 0 :=
    timeField_neg_target hxt
  have hWt : ∀ t ∈ Icc a b, η t ∈ e.target := fun t ht => hD.1 (ball_r_sub hL (hW t ht))
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hwd : ∀ t ∈ Icc a b, ∃ w', HasDerivAt w w' t ∧
      deriv η t = fderiv ℝ (S.expRead e x) (w t) w' := fun t ht =>
    hasDerivAt_log hL hx (hW t ht) (hd t ht)
  have hwc : ∀ t ∈ Icc a b, ContinuousAt w t := fun t ht => by
    obtain ⟨w', h, -⟩ := hwd t ht; exact h.continuousAt
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t :=
    fun t ht => hasDerivAt_logQ hD hL hG hx (hW t ht) (hd t ht)
  have hexp : ∀ t ∈ Icc a b, S.expRead e x (w t) = η t := fun t ht => log_exp hL hx (hW t ht)
  have hQneg : ∀ t ∈ Icc a b, S.coneC e he x (w t) →
      2 * (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by
    intro t ht hc
    obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t ht) hc
    have := coneT_inner_neg (hWt t ht) (hcone t ht) hP
    linarith
  -- Step 1: future timelike just after `a`
  have hstart : ∀ᶠ t in 𝓝[>] a, S.coneT e he x (w t) := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    by_cases hw0 : w a = 0
    · obtain ⟨w', hw', hdη⟩ := hwd a ha
      rw [hw0, fderiv_expRead_zero hZ hxρ] at hdη
      have hηa : η a = x := by rw [← hexp a ha, hw0, expRead_zero hZ hxρ]
      have hw'T : S.coneT e he x w' := by
        have := hcone a ha
        rw [hdη, hηa] at this
        simpa using this
      have hsl := hw'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      filter_upwards [hsl.eventually ((isOpen_coneT (S := S) (he := he) x).mem_nhds hw'T),
        self_mem_nhdsWithin] with t ht hta
      have hta' : 0 < t - a := sub_pos.2 hta
      have : w t = (t - a) • slope w a t := by
        rw [slope_def_module, smul_smul, mul_inv_cancel₀ hta'.ne', one_smul, hw0, sub_zero]
      rw [this]; exact coneT_smul hta' ht
    · have hca : S.coneC e he x (w a) := coneC_of_c0 h0 hw0
      have hsl := (hQd a ha).tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      have hQa := hQneg a ha hca
      have hT : ∀ᶠ t in 𝓝 a, (S.metric e he).g x (S.timeField e he x) (w t) < 0 :=
        ((continuous_const.clm_apply continuous_id).continuousAt.comp (hwc a ha)).eventually
          (gt_mem_nhds (coneC_time_neg hxt hca))
      filter_upwards [hsl.eventually (gt_mem_nhds hQa), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hT] with t ht hta hTt
      refine ⟨?_, hTt⟩
      have hta' : 0 < t - a := sub_pos.2 hta
      have : Q t - Q a < 0 := by
        rw [slope_def_field] at ht
        exact (div_neg_iff.1 ht).resolve_left (fun h => by linarith [h.2]) |>.1
      have := h0.1
      show Q t < 0
      linarith
  obtain ⟨u₀, hu₀, hu₀s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hstart
  -- Step 2: future timelike on all of `(a,b]`
  have hall : ∀ t ∈ Ioc a b, S.coneT e he x (w t) := by
    by_contra hcon
    push Not at hcon
    set Bad := {t | t ∈ Ioc a b ∧ ¬ S.coneT e he x (w t)}
    have hne : Bad.Nonempty := by
      obtain ⟨t, ht, hnt⟩ := hcon; exact ⟨t, ht, hnt⟩
    have hbdd : BddBelow Bad := ⟨a, fun t ht => ht.1.1.le⟩
    set ts := sInf Bad
    have hlow : ∀ t ∈ Bad, u₀ ≤ t := fun t ht => by
      by_contra hlt; push Not at hlt
      exact ht.2 (hu₀s ⟨ht.1.1, hlt⟩)
    have hts_ge : u₀ ≤ ts := le_csInf hne hlow
    have hats : a < ts := lt_of_lt_of_le hu₀ hts_ge
    have htsb : ts ≤ b := by
      obtain ⟨t, ht⟩ := hne; exact (csInf_le hbdd ht).trans ht.1.2
    have htsI : ts ∈ Icc a b := ⟨hats.le, htsb⟩
    have hgood : ∀ t ∈ Ioo a ts, S.coneT e he x (w t) := by
      intro t ht
      by_contra hnt
      exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans htsb⟩, hnt⟩) (not_le.2 ht.2)
    set t₁ := (a + ts) / 2
    have ht₁ : t₁ ∈ Ioo a ts := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
    have hanti : AntitoneOn Q (Icc t₁ ts) := by
      have hsub : ∀ t ∈ Icc t₁ ts, t ∈ Icc a b := fun t ht =>
        ⟨ht₁.1.le.trans ht.1, ht.2.trans htsb⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht =>
        (hQd t (hsub t ht)).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hQd t (hsub t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have htI := hsub t (Ioo_subset_Icc_self ht)
        rw [(hQd t htI).deriv]
        exact (hQneg t htI (hgood t ⟨ht₁.1.trans ht.1, ht.2⟩).coneC).le
    have hQts : Q ts < 0 :=
      lt_of_le_of_lt (hanti ⟨le_rfl, ht₁.2.le⟩ ⟨ht₁.2.le, le_rfl⟩ ht₁.2.le) (hgood t₁ ht₁).1
    have hTts : (S.metric e he).g x (S.timeField e he x) (w ts) < 0 := by
      have hle : (S.metric e he).g x (S.timeField e he x) (w ts) ≤ 0 := by
        have hc : ContinuousAt (fun t => (S.metric e he).g x (S.timeField e he x) (w t)) ts :=
          (continuous_const.clm_apply continuous_id).continuousAt.comp (hwc ts htsI)
        refine le_of_tendsto (x := 𝓝[<] ts) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hats] with t ht
        exact (hgood t ht).2.le
      exact lt_of_le_of_ne hle (SG27Cone.T_ne_of_causal hbx hTx hQts.le (by
        rintro h; simp [Q, h] at hQts))
    have htsT : S.coneT e he x (w ts) := ⟨hQts, hTts⟩
    have hev : ∀ᶠ t in 𝓝 ts, S.coneT e he x (w t) :=
      (hwc ts htsI).eventually ((isOpen_coneT (S := S) (he := he) x).mem_nhds htsT)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
    have : ts + δ ≤ ts := by
      refine le_csInf hne fun t ht => ?_
      by_contra hlt; push Not at hlt
      have hts_t : ts ≤ t := csInf_le hbdd ht
      exact ht.2 (hδb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  refine ⟨hall, ?_⟩
  -- Step 3: length
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in a..t, S.chartSpeedC2 e he η s
  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt t ht)).continuousWithinAt
  have hint : ∀ t ∈ Icc a b, IntervalIntegrable (S.chartSpeedC2 e he η) volume a t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFc : ContinuousOn F (Icc a b) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := S.chartSpeedC2 e he η) (a := a) (b := b)
      (by rw [uIcc_of_le hab.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hab.le] at this
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) / (2 * Real.sqrt (-Q t)) -
        S.chartSpeedC2 e he η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hQt : Q t < 0 := (hall t ⟨ht.1, ht.2.le⟩).1
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeedC2 (hη t htI) (hWt t htI))
    exact h1.sub h2
  have hFnn : ∀ t ∈ Ioo a b, 0 ≤ (-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) /
      (2 * Real.sqrt (-Q t)) - S.chartSpeedC2 e he η t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hct := hall t ⟨ht.1, ht.2.le⟩
    obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx (hW t htI) hct.coneC
    have hηt : η t ∈ e.target := hWt t htI
    have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηt
    have hPt : (S.metric e he).g (η t) (P t) (P t) < 0 := by
      show (S.metric e he).g (η t) (fderiv ℝ (S.expRead e x) (w t) (w t))
        (fderiv ℝ (S.expRead e x) (w t) (w t)) < 0
      rw [hPP]; exact hct.1
    have hcs := SG27Cone.reverse_cs hb (timeField_neg_target hηt) (P := P t) (v := deriv η t) hPt
    have hneg : (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by
      linarith [hQneg t htI hct.coneC]
    have hsym : (S.metric e he).g (η t) (P t) (deriv η t) =
        (S.metric e he).g (η t) (deriv η t) (P t) := hb.symm _ _
    have hPP' : (S.metric e he).g (η t) (P t) (P t) = Q t := hPP
    rw [hsym, hPP'] at hcs
    set q := -Q t
    have hq : 0 < q := by simp only [q]; linarith [hct.1]
    set G := -(S.metric e he).g (η t) (deriv η t) (deriv η t)
    have hG : 0 < G := by simp only [G]; linarith [(hcone t htI).1]
    have hsq : Real.sqrt q * S.chartSpeedC2 e he η t ≤
        -(S.metric e he).g (η t) (deriv η t) (P t) := by
      rw [show S.chartSpeedC2 e he η t = Real.sqrt G from rfl, ← Real.sqrt_mul hq.le]
      rw [show -(S.metric e he).g (η t) (deriv η t) (P t) =
          Real.sqrt (((S.metric e he).g (η t) (deriv η t) (P t)) ^ 2) by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]]
      exact Real.sqrt_le_sqrt (by simp only [q, G]; nlinarith)
    have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  have hmono : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hFd t ht).deriv]; exact hFnn t ht
  have := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  simp only [F, intervalIntegral.integral_same, sub_zero] at this
  linarith

/-! ### Timelike approximation of short causal pieces -/

/-- Constants for the perturbation estimate on a compact set `K ⊆ O ⊆ target`: the actual `C²`
metric is Lipschitz near `K` (bounded actual `Dg` on a compact thickening). -/
theorem perturb_constants {K : Set E} (hK : IsCompact K) {O : Set E} (hO : IsOpen O)
    (hOt : O ⊆ e.target) (hKO : K ⊆ O) {T₀ : E} (hT₀ : ∀ y ∈ O, S.coneT e he y T₀) :
    ∃ ε₁ > 0, ∃ L ≥ 0, ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O) ∧
      (∀ y ∈ K, ∀ y' ∈ Metric.closedBall y ε₁,
        ‖(S.metric e he).g y' - (S.metric e he).g y‖ ≤ L * ‖y' - y‖) ∧
      (∀ y ∈ K, ∀ v, S.coneC0 e he y v → (S.metric e he).g y T₀ v ≤ -c₁ * ‖v‖) ∧
      (∀ y ∈ K, (S.metric e he).g y T₀ T₀ ≤ -c₂) := by
  classical
  set M := S.metric e he with hMdef
  have hOU : O ⊆ M.U := by rw [S.domain]; exact hOt
  obtain ⟨ε₁, hε₁, hth⟩ := hK.exists_cthickening_subset_open hO hKO
  have hball : ∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O := fun y hy z hz =>
    hth (Metric.mem_cthickening_of_dist_le z y ε₁ K hy (Metric.mem_closedBall.1 hz))
  have hKth : IsCompact (Metric.cthickening ε₁ K) := hK.cthickening
  have hfc := (M.c2.continuousOn_fderiv_of_isOpen M.isOpen_U (by norm_num)).mono
    (hth.trans hOU)
  obtain ⟨C, hC⟩ := hKth.exists_bound_of_continuousOn hfc
  refine ⟨ε₁, hε₁, max C 0, le_max_right _ _, ?_⟩
  have hlip : ∀ y ∈ K, ∀ y' ∈ Metric.closedBall y ε₁, ‖M.g y' - M.g y‖ ≤ max C 0 * ‖y' - y‖ := by
    intro y hy y' hy'
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall y ε₁)
      (fun z hz => M.differentiableAt_g (hOU (hball y hy hz)))
      (fun z hz => (hC z (Metric.mem_cthickening_of_dist_le z y ε₁ K hy
        (Metric.mem_closedBall.1 hz))).trans (le_max_left _ _))
      (convex_closedBall y ε₁) (Metric.mem_closedBall_self hε₁.le) hy'
  set Cset := {p : E × E | p.1 ∈ K ∧ ‖p.2‖ = 1 ∧ S.coneC0 e he p.1 p.2}
  have hgc : ContinuousOn (fun p : E × E => M.g p.1) (K ×ˢ univ) := fun p hp =>
    ((M.contDiffAt_g (hOU (hKO hp.1))).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hTc : ContinuousOn (fun p : E × E => S.timeField e he p.1) (K ×ˢ univ) := fun p hp =>
    ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hOt (hKO hp.1)))).comp
      continuous_fst.continuousAt |>.continuousWithinAt
  have hCset : IsCompact Cset := by
    have hcl : IsClosed ((K ×ˢ Metric.sphere (0 : E) 1) ∩
        (fun p : E × E => (M.g p.1 p.2 p.2, M.g p.1 (S.timeField e he p.1) p.2)) ⁻¹'
          (Iic 0 ×ˢ Iic 0)) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hK.isClosed.prod Metric.isClosed_sphere)
        (isClosed_Iic.prod isClosed_Iic)
      have hsub : K ×ˢ Metric.sphere (0 : E) 1 ⊆ K ×ˢ univ := prod_mono le_rfl (subset_univ _)
      exact (((hgc.mono hsub).clm_apply continuousOn_snd).clm_apply continuousOn_snd).prodMk
        (((hgc.mono hsub).clm_apply (hTc.mono hsub)).clm_apply continuousOn_snd)
    refine (hK.prod (isCompact_sphere 0 1)).of_isClosed_subset ?_ ?_
    · convert hcl using 1
      ext p
      simp only [Cset, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Iic,
        mem_sphere_iff_norm, sub_zero, coneC0]
      tauto
    · rintro p ⟨h1, h2, -⟩; exact ⟨h1, by simpa using h2⟩
  have hneg : ∀ p ∈ Cset, M.g p.1 T₀ p.2 < 0 := by
    rintro ⟨y, v⟩ ⟨hy, hv1, hcb⟩
    have hyt := hOt (hKO hy)
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    exact coneT_inner_neg hyt (hT₀ y (hKO hy)) (coneC_of_c0 hcb hv0)
  obtain ⟨c₁, hc₁, hc₁b⟩ : ∃ c₁ > 0, ∀ p ∈ Cset, M.g p.1 T₀ p.2 ≤ -c₁ := by
    rcases Cset.eq_empty_or_nonempty with he' | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he'] at hp; simp at hp⟩
    · have hfc' : ContinuousOn (fun p : E × E => M.g p.1 T₀ p.2) Cset :=
        ((hgc.mono fun p hp => ⟨hp.1, mem_univ _⟩).clm_apply continuousOn_const).clm_apply
          continuousOn_snd
      obtain ⟨p, hp, hmax⟩ := hCset.exists_isMaxOn hne hfc'
      exact ⟨-M.g p.1 T₀ p.2, by linarith [hneg p hp], fun q hq => by
        have := hmax hq; simp only [mem_ofPred_eq] at this; linarith⟩
  refine ⟨c₁, hc₁, ?_⟩
  obtain ⟨c₂, hc₂, hc₂b⟩ : ∃ c₂ > 0, ∀ y ∈ K, M.g y T₀ T₀ ≤ -c₂ := by
    rcases K.eq_empty_or_nonempty with he' | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he'] at hy; simp at hy⟩
    · have hfc' : ContinuousOn (fun y => M.g y T₀ T₀) K := fun y hy =>
        (((M.contDiffAt_g (hOU (hKO hy))).continuousAt.clm_apply continuousAt_const).clm_apply
          continuousAt_const).continuousWithinAt
      obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hfc'
      exact ⟨-M.g y T₀ T₀, by linarith [(hT₀ y (hKO hy)).1], fun z hz => by
        have := hmax hz; simp only [mem_ofPred_eq] at this; linarith⟩
  refine ⟨c₂, hc₂, hball, hlip, fun y hy v hv => ?_, hc₂b⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hmem : (y, ‖v‖⁻¹ • v) ∈ Cset :=
    ⟨hy, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'],
      coneC0_smul (inv_nonneg.2 hn.le) hv⟩
  have := hc₁b _ hmem
  simp only [map_smul, smul_eq_mul] at this
  have h2 : M.g y T₀ v = ‖v‖ * (‖v‖⁻¹ * M.g y T₀ v) := by field_simp
  rw [h2]; nlinarith

/-- **Short causal pieces are limits of timelike pieces with the same start.** -/
theorem timelike_perturbation {η : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) {O : Set E} (hO : IsOpen O) (hOt : O ⊆ e.target)
    (hηO : ∀ t ∈ Icc a b, η t ∈ O) (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    {T₀ : E} (hT₀ : ∀ y ∈ O, S.coneT e he y T₀) :
    ∃ h > 0, ∃ δ₀ > 0, ∀ a' ∈ Icc a b, ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b, a' ≤ t → t ≤ a' + h →
      η t + (δ * (t - a')) • T₀ ∈ O ∧
      S.coneT e he (η t + (δ * (t - a')) • T₀) (deriv η t + δ • T₀) := by
  set M := S.metric e he with hMdef
  have hηc : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hK : IsCompact (η '' Icc a b) := isCompact_Icc.image_of_continuousOn hηc
  have hKO : η '' Icc a b ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact hηO t ht
  obtain ⟨ε₁, hε₁, L, hL, c₁, hc₁, c₂, hc₂, hball, hlip, hc₁b, hc₂b⟩ :=
    perturb_constants hK hO hOt hKO hT₀
  have hdc : ContinuousOn (deriv η) (Icc a b) := fun t ht =>
    (continuousAt_deriv_of_c1 (hη t ht)).continuousWithinAt
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  set τ := ‖T₀‖
  set A := max Kv 0 + τ + 1
  have hA : 0 < A := by positivity
  set m := min c₁ (c₂ / 2)
  have hm : 0 < m := lt_min hc₁ (by positivity)
  set den := L * τ * A * (1 + τ) + 1
  have hden : 0 < den := by positivity
  set h := m / den
  have hh : 0 < h := div_pos hm hden
  have hB : L * h * τ * A * (1 + τ) ≤ m := by
    have : L * h * τ * A * (1 + τ) = h * (den - 1) := by simp only [den]; ring
    rw [this]
    have : h * den = m := by simp only [h]; field_simp
    nlinarith
  set δ₀ := min 1 (ε₁ / (h * τ + 1))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (div_pos hε₁ (by positivity))
  refine ⟨h, hh, δ₀, hδ₀, fun a' ha' δ hδ t ht hat hth => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδpos : 0 < δ := hδ.1
  set y := η t
  have hy : y ∈ η '' Icc a b := ⟨t, ht, rfl⟩
  set sp := t - a'
  have hs0 : 0 ≤ sp := sub_nonneg.2 hat
  have hsh : sp ≤ h := by simp only [sp]; linarith
  set Δ := (δ * sp) • T₀
  have hΔ : ‖Δ‖ ≤ δ * h * τ := by
    simp only [Δ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδpos.le hs0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsh hδpos.le) (norm_nonneg _)
  have hΔε : ‖Δ‖ ≤ ε₁ := by
    refine hΔ.trans ?_
    have h1 : δ ≤ ε₁ / (h * τ + 1) := hδ.2.trans (min_le_right _ _)
    have h2 : δ * (h * τ + 1) ≤ ε₁ := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hδpos.le (mul_nonneg hh.le (norm_nonneg T₀))]
  have hy' : y + Δ ∈ Metric.closedBall y ε₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hΔε
  have hyO : y + Δ ∈ O := hball y hy hy'
  refine ⟨hyO, ?_⟩
  set v := deriv η t
  have hv : ‖v‖ ≤ max Kv 0 := (hKv t ht).trans (le_max_left _ _)
  set u := v + δ • T₀
  have hu : ‖u‖ ≤ ‖v‖ + δ * τ := by
    simp only [u]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
  have hGdiff : ‖M.g (y + Δ) - M.g y‖ ≤ L * (δ * h * τ) := by
    have := hlip y hy (y + Δ) hy'
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left hΔ hL)
  have hyt : y ∈ e.target := hOt (hKO hy)
  have hsym : M.g y v T₀ = M.g y T₀ v := (isLorentzian_target (S := S) (he := he) hyt).symm _ _
  have hvT : M.g y T₀ v ≤ -c₁ * ‖v‖ := hc₁b y hy v (hcone t ht)
  have hTT : M.g y T₀ T₀ ≤ -c₂ := hc₂b y hy
  have hvv : M.g y v v ≤ 0 := (hcone t ht).1
  have hkey : L * h * τ * A * (‖v‖ + δ * τ) ≤ m * (‖v‖ + δ) := by
    have h1 : ‖v‖ + δ * τ ≤ (1 + τ) * (‖v‖ + δ) := by
      nlinarith [norm_nonneg v, norm_nonneg T₀, hδpos.le]
    have h2 : 0 ≤ L * h * τ * A := by positivity
    calc L * h * τ * A * (‖v‖ + δ * τ) ≤ L * h * τ * A * ((1 + τ) * (‖v‖ + δ)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (L * h * τ * A * (1 + τ)) * (‖v‖ + δ) := by ring
      _ ≤ m * (‖v‖ + δ) := mul_le_mul_of_nonneg_right hB (by positivity)
  have hvA : ‖v‖ + δ * τ ≤ A := by
    have : δ * τ ≤ τ := by nlinarith [norm_nonneg T₀]
    simp only [A]; linarith
  have hm1 : m ≤ c₁ := min_le_left _ _
  have hm2 : m ≤ c₂ / 2 := min_le_right _ _
  have hi : M.g (y + Δ) u u < 0 := by
    have e1 : M.g (y + Δ) u u = M.g y u u + (M.g (y + Δ) - M.g y) u u := by
      simp [sub_apply]
    have e2 : M.g y u u = M.g y v v + 2 * δ * M.g y T₀ v + δ ^ 2 * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]; ring
    have e3 : (M.g (y + Δ) - M.g y) u u ≤ L * (δ * h * τ) * ‖u‖ ^ 2 := by
      calc (M.g (y + Δ) - M.g y) u u ≤ ‖(M.g (y + Δ) - M.g y) u u‖ :=
            (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖M.g (y + Δ) - M.g y‖ * ‖u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ L * (δ * h * τ) * ‖u‖ * ‖u‖ := by gcongr
        _ = L * (δ * h * τ) * ‖u‖ ^ 2 := by ring
    have e4 : ‖u‖ ^ 2 ≤ A * (‖v‖ + δ * τ) := by
      calc ‖u‖ ^ 2 ≤ (‖v‖ + δ * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        _ = (‖v‖ + δ * τ) * (‖v‖ + δ * τ) := sq _
        _ ≤ A * (‖v‖ + δ * τ) := mul_le_mul_of_nonneg_right hvA (by positivity)
    have e5 : L * (δ * h * τ) * ‖u‖ ^ 2 ≤ δ * (m * (‖v‖ + δ)) := by
      calc L * (δ * h * τ) * ‖u‖ ^ 2 ≤ L * (δ * h * τ) * (A * (‖v‖ + δ * τ)) :=
            mul_le_mul_of_nonneg_left e4 (by positivity)
        _ = δ * (L * h * τ * A * (‖v‖ + δ * τ)) := by ring
        _ ≤ δ * (m * (‖v‖ + δ)) := mul_le_mul_of_nonneg_left hkey hδpos.le
    have t1 : 2 * δ * M.g y T₀ v ≤ -(2 * δ * c₁ * ‖v‖) := by
      have := mul_le_mul_of_nonneg_left hvT (by positivity : (0 : ℝ) ≤ 2 * δ); linarith
    have t2 : δ ^ 2 * M.g y T₀ T₀ ≤ -(δ ^ 2 * c₂) := by
      have := mul_le_mul_of_nonneg_left hTT (sq_nonneg δ); linarith
    have t4 : δ * (m * (‖v‖ + δ)) ≤ δ * c₁ * ‖v‖ + δ ^ 2 * (c₂ / 2) := by
      have a1 : δ * m * ‖v‖ ≤ δ * c₁ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hδpos.le) (norm_nonneg v)
      have a2 : δ * m * δ ≤ δ * (c₂ / 2) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hδpos.le) hδpos.le
      calc δ * (m * (‖v‖ + δ)) = δ * m * ‖v‖ + δ * m * δ := by ring
        _ ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) * δ := add_le_add a1 a2
        _ = δ * c₁ * ‖v‖ + δ ^ 2 * (c₂ / 2) := by ring
    have t5 : 0 < δ ^ 2 * (c₂ / 2) := by positivity
    have t6 : 0 ≤ δ * c₁ * ‖v‖ := by positivity
    rw [e1, e2]
    linarith [e3.trans e5]
  have hii : M.g (y + Δ) T₀ u < 0 := by
    have e1 : M.g (y + Δ) T₀ u = M.g y T₀ u + (M.g (y + Δ) - M.g y) T₀ u := by
      simp [sub_apply]
    have e2 : M.g y T₀ u = M.g y T₀ v + δ * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, smul_eq_mul]
    have e3 : (M.g (y + Δ) - M.g y) T₀ u ≤ L * (δ * h * τ) * τ * ‖u‖ := by
      calc (M.g (y + Δ) - M.g y) T₀ u ≤ ‖(M.g (y + Δ) - M.g y) T₀ u‖ :=
            (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖M.g (y + Δ) - M.g y‖ * ‖T₀‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ L * (δ * h * τ) * τ * ‖u‖ := by gcongr
    have e4 : L * (δ * h * τ) * τ * ‖u‖ ≤ δ * (m * (‖v‖ + δ)) := by
      have hτA : τ ≤ A := by simp only [A]; linarith [le_max_right Kv 0]
      have h1 : τ * ‖u‖ ≤ A * (‖v‖ + δ * τ) := mul_le_mul hτA hu (norm_nonneg _) hA.le
      calc L * (δ * h * τ) * τ * ‖u‖ = L * (δ * h * τ) * (τ * ‖u‖) := by ring
        _ ≤ L * (δ * h * τ) * (A * (‖v‖ + δ * τ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ * (L * h * τ * A * (‖v‖ + δ * τ)) := by ring
        _ ≤ δ * (m * (‖v‖ + δ)) := mul_le_mul_of_nonneg_left hkey hδpos.le
    have t1 : δ * M.g y T₀ T₀ ≤ -(δ * c₂) := by
      have := mul_le_mul_of_nonneg_left hTT hδpos.le; linarith
    have t4 : δ * (m * (‖v‖ + δ)) ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) := by
      have a1 : δ * m * ‖v‖ ≤ δ * c₁ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hδpos.le) (norm_nonneg v)
      have a2 : δ * m * δ ≤ δ * (c₂ / 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm2 hδpos.le) hδ1 hδpos.le (by positivity)
      calc δ * (m * (‖v‖ + δ)) = δ * m * ‖v‖ + δ * m * δ := by ring
        _ ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) * 1 := add_le_add a1 a2
        _ = δ * c₁ * ‖v‖ + δ * (c₂ / 2) := by ring
    have t5 : δ * c₁ * ‖v‖ ≤ c₁ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hc₁.le (norm_nonneg v))
      calc δ * c₁ * ‖v‖ = δ * (c₁ * ‖v‖) := by ring
        _ ≤ 1 * (c₁ * ‖v‖) := this
        _ = c₁ * ‖v‖ := one_mul _
    have t6 : 0 < δ * (c₂ / 2) := by positivity
    rw [e1, e2]
    linarith [e3.trans e4]
  exact coneT_of_ref (hOt hyO) (hT₀ _ hyO) hi hii

/-! ### Causal pieces -/

/-- Through the base point with timelike velocity, the log is future timelike just afterwards. -/
theorem eventually_coneT_of_zero (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) (hw0 : Φ x (η t) = 0)
    (hT : S.coneT e he (η t) (deriv η t)) :
    ∀ᶠ s in 𝓝[>] t, S.coneT e he x (Φ x (η s)) := by
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  obtain ⟨w', hw', hdη⟩ := hasDerivAt_log hL hx hηt hd
  rw [hw0, fderiv_expRead_zero hZ hxρ] at hdη
  have hηx : η t = x := by
    rw [← log_exp hL hx hηt, hw0, expRead_zero hZ hxρ]
  have hw'T : S.coneT e he x w' := by
    have := hT
    rw [hdη, hηx] at this
    simpa using this
  have hsl := hw'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [hsl.eventually ((isOpen_coneT (S := S) (he := he) x).mem_nhds hw'T),
    self_mem_nhdsWithin] with s hs hts
  have hts' : 0 < s - t := sub_pos.2 hts
  have : Φ x (η s) = (s - t) • slope (fun s => Φ x (η s)) t s := by
    rw [slope_def_module, smul_smul, mul_inv_cancel₀ hts'.ne', one_smul, hw0, sub_zero]
  rw [this]; exact coneT_smul hts' hs

/-- Lower bound for the derivative of `√(-Q)` against the speed, for a causal velocity. -/
theorem rho_deriv_nonneg (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r)
    (hct : S.coneT e he x (Φ x (η t))) (hv : S.coneC0 e he (η t) (deriv η t)) :
    0 ≤ (-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))))) /
        (2 * Real.sqrt (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t))))) -
      S.chartSpeedC2 e he η t := by
  set P := fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))
  set Q := (S.metric e he).g x (Φ x (η t)) (Φ x (η t))
  obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx hηt hct.coneC
  have hηT : η t ∈ e.target := hD.1 (ball_r_sub hL hηt)
  have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηT
  have hPt : (S.metric e he).g (η t) P P < 0 := by rw [hPP]; exact hct.1
  have hcs := SG27Cone.reverse_cs hb (timeField_neg_target hηT) (P := P) (v := deriv η t) hPt
  have hnp : (S.metric e he).g (η t) (deriv η t) P ≤ 0 := coneC0_inner_nonpos hηT hv hP.2
  have hsym : (S.metric e he).g (η t) P (deriv η t) = (S.metric e he).g (η t) (deriv η t) P :=
    hb.symm _ _
  rw [hsym, hPP] at hcs
  have hq : 0 < -Q := by simp only [Q]; linarith [hct.1]
  have hG' : 0 ≤ -(S.metric e he).g (η t) (deriv η t) (deriv η t) := by linarith [hv.1]
  have hsq : Real.sqrt (-Q) * S.chartSpeedC2 e he η t ≤
      -(S.metric e he).g (η t) (deriv η t) P := by
    rw [show S.chartSpeedC2 e he η t =
      Real.sqrt (-(S.metric e he).g (η t) (deriv η t) (deriv η t)) from rfl,
      ← Real.sqrt_mul hq.le]
    rw [show -(S.metric e he).g (η t) (deriv η t) P =
        Real.sqrt (((S.metric e he).g (η t) (deriv η t) P) ^ 2) by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hnp]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqpos : 0 < Real.sqrt (-Q) := Real.sqrt_pos.2 hq
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  nlinarith

/-- **Causal piece from a base point** (null and zero velocities, zero/null/timelike initial
log): closed-cone propagation, `Q` antitone, length comparison. -/
theorem piece_causal (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a))) :
    (∀ t ∈ Icc a b, S.coneC0 e he x (Φ x (η t))) ∧
      AntitoneOn (fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t))) (Icc a b) ∧
      ∫ t in a..b, S.chartSpeedC2 e he η t ≤
        Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
          Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))) := by
  classical
  set w : ℝ → E := fun t => Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ (S.expRead e x) (w t) (w t)
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  have hxt : x ∈ e.target := hD.1 hxρ
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t :=
    fun t ht => hasDerivAt_logQ hD hL hG hx (hW t ht) (hd t ht)
  have hWt : Metric.ball x₀ r ⊆ e.target := fun y hy => hD.1 (ball_r_sub hL hy)
  -- (1) cone membership, by timelike approximation on short subintervals
  obtain ⟨h, hh, δ₀, hδ₀, hpert⟩ := timelike_perturbation hab hη Metric.isOpen_ball hWt hW hcone
    hT₀
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc a b, t ≤ a + n * h → S.coneC0 e he x (w t) := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = a := le_antisymm (by simpa using htn) ht.1
      rw [this]; exact h0
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ a + n * h
      · exact ih t ht hle
      push Not at hle
      set a' := a + n * h
      have ha'a : a ≤ a' := le_add_of_nonneg_right (by positivity)
      have ha' : a' ∈ Icc a b := ⟨ha'a, hle.le.trans ht.2⟩
      have hwa' := ih a' ha' le_rfl
      have hth : t ≤ a' + h := by simp only [a']; push_cast at htn; linarith
      have hlim : Tendsto (fun δ => Φ x (η t + (δ * (t - a')) • T₀)) (𝓝[>] 0) (𝓝 (w t)) := by
        have hc : ContinuousAt (fun q : E × E => Φ q.1 q.2) (x, η t) :=
          (contDiffAt_log hL hx (hW t ht)).continuousAt
        have hc2 : Continuous fun δ : ℝ => (x, η t + (δ * (t - a')) • T₀) := by fun_prop
        have := (ContinuousAt.comp_of_eq (g := fun q : E × E => Φ q.1 q.2) hc
          (hc2.continuousAt (x := (0 : ℝ))) (by simp)).tendsto
        simp only [Function.comp_def, zero_mul, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (isClosed_coneC0 (S := S) (he := he) x).mem_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
      set ηδ : ℝ → E := fun s => η s + (δ * (s - a')) • T₀
      have hsub : ∀ s ∈ Icc a' t, s ∈ Icc a b := fun s hs => ⟨ha'a.trans hs.1, hs.2.trans ht.2⟩
      have hderiv : ∀ s ∈ Icc a' t, deriv ηδ s = deriv η s + δ • T₀ := fun s hs => by
        have h1 := (hd s (hsub s hs)).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => (δ * (s - a')) • T₀) (δ • T₀) s := by
          simpa using (((hasDerivAt_id s).sub_const a').const_mul δ).smul_const T₀
        exact (h1.add h2).deriv
      have hηδ : ∀ s ∈ Icc a' t, ContDiffAt ℝ 1 ηδ s := fun s hs =>
        (hη s (hsub s hs)).add (by fun_prop)
      have hpiece := piece_timelike_log hD hκ hZ hL hR hG hx hle hηδ
        (fun s hs => (hpert a' ha' δ hδ s (hsub s hs) hs.1 (hs.2.trans hth)).1)
        (fun s hs => by rw [hderiv s hs]; exact (hpert a' ha' δ hδ s (hsub s hs) hs.1
          (hs.2.trans hth)).2)
        (by simpa [ηδ] using hwa')
      exact (hpiece.1 t ⟨hle, le_rfl⟩).c0
  have hcb : ∀ t ∈ Icc a b, S.coneC0 e he x (w t) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
    refine hstep n t ht ?_
    have : b - a ≤ n * h := by rwa [div_le_iff₀ hh] at hn
    linarith [ht.2]
  -- (2) `Q` is antitone
  have hQnp : ∀ t ∈ Icc a b, 2 * (S.metric e he).g (η t) (deriv η t) (P t) ≤ 0 := by
    intro t ht
    by_cases hw0 : w t = 0
    · simp [P, hw0]
    obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t ht) (coneC_of_c0 (hcb t ht) hw0)
    have := coneC0_inner_nonpos (hWt (hW t ht)) (hcone t ht) hP.2
    linarith
  have hanti : AntitoneOn Q (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht =>
      (hQd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hQd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hQd t (Ioo_subset_Icc_self ht)).deriv]; exact hQnp t (Ioo_subset_Icc_self ht)
  refine ⟨hcb, hanti, ?_⟩
  -- (3) proper time
  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt (hW t ht))).continuousWithinAt
  have hmonoF : ∀ c ∈ Icc a b, (∀ t ∈ Ioc c b, Q t < 0) →
      ∫ t in c..b, S.chartSpeedC2 e he η t ≤ Real.sqrt (-Q b) - Real.sqrt (-Q c) := by
    intro c hc hQc
    rcases eq_or_lt_of_le hc.2 with hcb' | hcb'
    · subst hcb'; simp
    set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, S.chartSpeedC2 e he η s
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    have hint : ∀ t ∈ Icc c b, IntervalIntegrable (S.chartSpeedC2 e he η) volume c t :=
      fun t ht => ((hsc.mono hsub).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hFc : ContinuousOn F (Icc c b) := by
      refine ContinuousOn.sub (fun t ht =>
        ((hQd t (hsub ht)).continuousAt.neg.sqrt).continuousWithinAt) ?_
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (f := S.chartSpeedC2 e he η) (a := c) (b := b)
        (by rw [uIcc_of_le hc.2]; exact (hsc.mono hsub).integrableOn_Icc)
      rwa [uIcc_of_le hc.2] at this
    have hmono : MonotoneOn F (Icc c b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        have htI : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
        have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 (hQc t ⟨ht.1, ht.2.le⟩)).ne'
        have h2 := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hsc.mono hsub).mono Ioo_subset_Icc_self) t ht)
          (continuousAt_chartSpeedC2 (hη t htI) (hWt (hW t htI)))
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have htI : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
        have hQt := hQc t ⟨ht.1, ht.2.le⟩
        have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
        have h2 := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hsc.mono hsub).mono Ioo_subset_Icc_self) t ht)
          (continuousAt_chartSpeedC2 (hη t htI) (hWt (hW t htI)))
        rw [HasDerivAt.deriv (f := F) (h1.sub h2)]
        exact rho_deriv_nonneg hD hκ hL hR hG hx (hW t htI)
          (coneT_of_c0 hxt (hcb t htI) hQt) (hcone t htI)
    have := hmono ⟨le_rfl, hc.2⟩ ⟨hc.2, le_rfl⟩ hc.2
    simp only [F, intervalIntegral.integral_same, sub_zero] at this
    linarith
  have hQa : Q a ≤ 0 := (hcb a ⟨le_rfl, hab⟩).1
  rcases lt_or_eq_of_le hQa with hQa' | hQa'
  · exact hmonoF a ⟨le_rfl, hab⟩ fun t ht =>
      lt_of_le_of_lt (hanti ⟨le_rfl, hab⟩ ⟨ht.1.le, ht.2⟩ ht.1.le) hQa'
  -- `Q a = 0`: the null initial segment `[a, t₀]` carries no proper time
  set Z := {t | t ∈ Icc a b ∧ Q t = 0}
  have hZc : IsClosed Z := by
    have : ContinuousOn Q (Icc a b) := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
    have h' := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    have hZeq : Z = Icc a b ∩ Q ⁻¹' {0} := by ext t; simp [Z]
    rw [hZeq]; exact h'
  have hZne : Z.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hQa'⟩
  have hZb : BddAbove Z := ⟨b, fun t ht => ht.1.2⟩
  set t₀ := sSup Z
  have ht₀Z : t₀ ∈ Z := hZc.csSup_mem hZne hZb
  have hZall : ∀ t ∈ Icc a t₀, Q t = 0 := fun t ht => by
    have h1 := hanti ⟨ht.1, ht.2.trans ht₀Z.1.2⟩ ht₀Z.1 ht.2
    have h2 := hanti ⟨le_rfl, hab⟩ ⟨ht.1, ht.2.trans ht₀Z.1.2⟩ ht.1
    rw [ht₀Z.2] at h1; rw [hQa'] at h2; linarith
  have hneg : ∀ t ∈ Ioc t₀ b, Q t < 0 := fun t ht => by
    have hta : t ∈ Icc a b := ⟨ht₀Z.1.1.trans ht.1.le, ht.2⟩
    refine lt_of_le_of_ne (hcb t hta).1 fun h0 => ?_
    exact absurd (le_csSup hZb ⟨hta, h0⟩) (not_le.2 ht.1)
  have hsp0 : ∀ t ∈ Ioo a t₀, S.chartSpeedC2 e he η t = 0 := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans ht₀Z.1.2⟩
    have hQev : Q =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs =>
        hZall s ⟨hs.1.le, hs.2.le⟩
    have hQ0 : 2 * (S.metric e he).g (η t) (deriv η t) (P t) = 0 :=
      (hQd t htI).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hQev)
    have hηT := hWt (hW t htI)
    have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηT
    suffices hnull : (S.metric e he).g (η t) (deriv η t) (deriv η t) = 0 by
      simp [chartSpeedC2, hnull]
    by_cases hv0 : deriv η t = 0
    · simp [hv0]
    by_cases hw0 : w t = 0
    · by_contra hne
      have hT : S.coneT e he (η t) (deriv η t) :=
        coneT_of_c0 hηT (hcone t htI) (lt_of_le_of_ne (hcone t htI).1 hne)
      have hev := eventually_coneT_of_zero hZ hL hx (hW t htI) (hd t htI) hw0 hT
      obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
      exact absurd (hZall s ⟨ht.1.le.trans hs2.1.le, hs2.2.le⟩) hs1.1.ne
    · obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t htI) (coneC_of_c0 (hcb t htI) hw0)
      exact (SG27Cone.parallel_of_inner_zero hb (timeField_neg_target hηT) (hcone t htI).1 hv0
        (coneC_time_neg hηT (coneC_of_c0 (hcone t htI) hv0)) hP.2.1 hP.1
        (coneC_time_neg hηT hP) (by linarith)).1
  have hI0 : ∫ t in a..t₀, S.chartSpeedC2 e he η t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      ((ae_restrict_iff' measurableSet_uIoc).1
        (aeEq_uIoc_of_eqOn_Ioo ht₀Z.1.1 hsp0))]
    simp
  have hρa : Real.sqrt (-Q a) = 0 := by rw [hQa']; simp
  have hρt₀ : Real.sqrt (-Q t₀) = 0 := by rw [ht₀Z.2]; simp
  have hrest := hmonoF t₀ ht₀Z.1 hneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hsc.mono (Icc_subset_Icc le_rfl ht₀Z.1.2)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.1)
    ((hsc.mono (Icc_subset_Icc ht₀Z.1.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.2)
  show ∫ t in a..b, S.chartSpeedC2 e he η t ≤ Real.sqrt (-Q b) - Real.sqrt (-Q a)
  rw [← hsplit, hI0, hρa]; rw [hρt₀] at hrest; linarith

end LorentzSpacetimeC2

end SingularityLab.Geometry
