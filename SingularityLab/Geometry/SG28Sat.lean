import SingularityLab.Geometry.SG28Spec
import SingularityLab.Geometry.C2CausalMain

/-!
# SG-28 M2a: pointwise equality case, continuity of the radial data, and the discriminant

Same actual `C¹` `Exp`/log/Gauss of SG-26 with only `C²` metric, `C¹` `Γ`, continuous `R` and
continuous time field.

* `eq_smul_of_reverse_cs_eq`: equality case of reverse Cauchy–Schwarz for a future causal pair.
* `continuousOn_expReadRadial`: the actual radial direction `w ↦ D_v expRead(x, w) w` is continuous
  in the starting reading `w` (slice of the same `C¹` family + continuity of its derivative).
* `continuousAt_logQ'`, `continuousAt_logSpeed`, `continuousAt_discQ`: continuity of the chart
  function `Q`, of the actual chart speed and of the discriminant along a `C¹` chart curve.
* `discQ`: the reverse-Cauchy–Schwarz discriminant `g_{η t}(P, η′)^2 - Q · g_{η t}(η′, η′)` of the
  actual radial pair at one parameter.
* `discQ_eq_zero`: a vanishing derivative of `√(-Q) - ∫ speed` forces the discriminant to vanish.
* `discQ_zero_of_eq`: if the single-piece comparison is attained and the log is strictly timelike,
  the discriminant vanishes in the interior.
* `parallel_of_discQ`: a vanishing discriminant makes the actual velocity a positive multiple of the
  actual radial direction at the same reading.

No `D²flow`, no `log C²`, no derivative of `rho` at a null log and no smooth normal data are used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **Equality case of reverse Cauchy–Schwarz**: for a nonzero future causal `P` and a nonzero
future causal `v` with `b P v ≤ 0` and `b P P * b v v = (b P v)^2`, `v` is a positive multiple of
`P` (both null in the null case). -/
theorem eq_smul_of_reverse_cs_eq {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E}
    (hT : b T T < 0) {P v : E} (hP : b P P ≤ 0) (hP0 : P ≠ 0)
    (hv : b v v ≤ 0) (hv0 : v ≠ 0) (hTP : b T P < 0) (hTv : b T v < 0)
    (hin : b P v ≤ 0) (hid : b P P * b v v = b P v ^ 2) :
    ∃ c : ℝ, 0 < c ∧ v = c • P := by
  rcases lt_or_eq_of_le hP with hPneg | hPz
  · have hPP : b P P ≠ 0 := hPneg.ne
    set a := b P v / b P P with ha
    set n := v - a • P with hn
    have hPn : b P n = 0 := by
      have h1 : b P n = b P v - a * b P P := by
        simp only [hn, map_sub, map_smul, smul_eq_mul]
      rw [h1, ha]
      field_simp
      ring
    have hPnP : b n P = 0 := by rw [hb.symm]; exact hPn
    have hvv : b v v = a ^ 2 * b P P + b n n := by
      have hv' : v = a • P + n := by simp [hn]
      rw [hv']
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPn, hPnP]
      ring
    have hPv : b P v = a * b P P := by
      rw [ha]; field_simp
    rw [hvv, hPv] at hid
    have hnn : b n n = 0 := by
      have hzero : b P P * b n n = 0 := by nlinarith [hid]
      exact (mul_eq_zero.1 hzero).resolve_left hPP
    have hn0 : n = 0 := by
      by_contra hne
      exact absurd (hb.pos_of_perp_timelike hPneg hPn hne) (not_lt.2 (le_of_eq hnn))
    have hPvneg : b P v < 0 := by
      rcases lt_or_eq_of_le hin with h | h
      · exact h
      · exfalso
        exact hv0 (by
          have hp := hb.pos_of_perp_timelike hPneg (by rw [h]) hv0
          linarith)
    refine ⟨a, ?_, ?_⟩
    · rw [ha]
      exact div_pos_of_neg_of_neg hPvneg hPneg
    · have : v - a • P = 0 := by rw [← hn]; exact hn0
      exact sub_eq_zero.1 this
  · have hPv0 : b P v = 0 := by
      rw [hPz, zero_mul] at hid
      exact sq_eq_zero_iff.1 hid.symm
    obtain ⟨-, -, c, hc, hcv⟩ :=
      SG27Cone.parallel_of_inner_zero hb hT hP hP0 hTP hv hv0 hTv hPv0
    exact ⟨c, hc, hcv⟩

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

/-- The actual radial direction `w ↦ D_v expRead(x, w) w` is continuous in `w` on the ball of the
same `ExpDomainProps`: slice the `C¹` family in the starting reading and use continuity of its
Fréchet derivative on the open ball. -/
theorem continuousOn_expReadRadial (hD : ExpDomainProps S e x₀ ρ κ) {x : E}
    (hx : x ∈ Metric.ball x₀ ρ) :
    ContinuousOn (fun w : E => fderiv ℝ (S.expRead e x) w w) (Metric.ball (0 : E) ρ) := by
  have hE : ContDiffOn ℝ 1 (fun z : E × E => S.expRead e z.1 z.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ) := hD.2.2.2.2
  have hslice : ContDiffOn ℝ 1 (fun w : E => S.expRead e x w) (Metric.ball (0 : E) ρ) := by
    have h := ContDiffOn.comp (g := fun z : E × E => S.expRead e z.1 z.2)
      (f := fun v : E => (x, v)) hE
      ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun v hv => ⟨hx, hv⟩)
    simpa [Function.comp_def] using h
  have hfd : ContinuousOn (fderiv ℝ (S.expRead e x)) (Metric.ball (0 : E) ρ) :=
    hslice.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  exact hfd.clm_apply continuousOn_id

/-- Continuity of the actual chart function `Q_x(η t) = g_x(Φ(x, η t), Φ(x, η t))` along a `C¹`
chart curve in the ball. -/
theorem continuousAt_logQ' (hL : ExpLogProps S e x₀ ρ r Φ)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r) (hd : ContDiffAt ℝ 1 η t) :
    ContinuousAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s))) t := by
  have hΦ : ContDiffAt ℝ 1 (fun s => Φ x (η s)) t :=
    ContDiffAt.comp (x := t) (g := fun q : E × E => Φ q.1 q.2)
      (f := fun s : ℝ => (x, η s)) (contDiffAt_log hL hx hηt)
      ((contDiffAt_const (c := x)).prodMk hd)
  have hg : ContinuousAt (fun w : E => (S.metric e he).g x w w) (Φ x (η t)) :=
    (continuousAt_const.clm_apply continuousAt_id).clm_apply continuousAt_id
  exact ContinuousAt.comp (x := t) (f := fun s : ℝ => Φ x (η s)) hg hΦ.continuousAt

/-- Continuity of the actual chart speed `√(-g(η t)(η′ t, η′ t))` along a `C¹` chart curve in the
target of the same domain block. -/
theorem continuousAt_logSpeed (hD : ExpDomainProps S e x₀ ρ κ)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ ρ) (hd : ContDiffAt ℝ 1 η t) :
    ContinuousAt (S.chartSpeedC2 e he η) t :=
  continuousAt_chartSpeedC2 hd (hD.1 hηt)

/-- (Construction) the reverse-Cauchy–Schwarz discriminant of the actual radial pair at `t`:
`g_{η t}(P, η′)^2 - Q · g_{η t}(η′, η′)` with `P = D_v expRead(x, Φ(x, η t)) Φ(x, η t)` and
`Q = g_x(Φ(x, η t), Φ(x, η t))`.  It stores nothing beyond these actual quantities. -/
noncomputable def discQ (x : E) (η : ℝ → E) (t : ℝ) : ℝ :=
  (S.metric e he).g (η t) (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))) (deriv η t) ^ 2 -
    (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) *
      (S.metric e he).g (η t) (deriv η t) (deriv η t)

/-- `discQ` is continuous along a `C¹` chart curve in the ball of the same data. -/
theorem continuousAt_discQ (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r) (hd : ContDiffAt ℝ 1 η t) :
    ContinuousAt (discQ (S := S) (e := e) (he := he) (Φ := Φ) x η) t := by
  have hηT : η t ∈ e.target := hD.1 (ball_r_sub hL hηt)
  have hwt : Φ x (η t) ∈ Metric.ball (0 : E) ρ := log_mem hL hx hηt
  have hw : ContinuousAt (fun s => Φ x (η s)) t :=
    (ContDiffAt.comp (x := t) (g := fun q : E × E => Φ q.1 q.2)
      (f := fun s : ℝ => (x, η s)) (contDiffAt_log hL hx hηt)
      ((contDiffAt_const (c := x)).prodMk hd)).continuousAt
  have hR := continuousOn_expReadRadial hD (ball_r_sub hL hx)
  have hP : ContinuousAt (fun s => fderiv ℝ (S.expRead e x) (Φ x (η s)) (Φ x (η s))) t :=
    ContinuousAt.comp (x := t) (f := fun s : ℝ => Φ x (η s))
      (hR.continuousAt (Metric.isOpen_ball.mem_nhds hwt)) hw
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      (((S.metric e he).contDiffAt_g (by rw [S.domain]; exact hηT)).continuousAt) hd.continuousAt
  have hdη : ContinuousAt (deriv η) t := continuousAt_deriv_of_c1 hd
  have hQ := continuousAt_logQ' (S := S) (he := he) (ρ := ρ) hL hx hηt hd
  exact ((((hg.clm_apply hP).clm_apply hdη).pow 2).sub
    (hQ.mul ((hg.clm_apply hdη).clm_apply hdη)))

/-- A vanishing derivative of `√(-Q) - ∫ speed` forces the reverse-Cauchy–Schwarz discriminant to
vanish. -/
theorem discQ_eq_zero (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r)
    (hct : S.coneT e he x (Φ x (η t))) (hv : S.coneC0 e he (η t) (deriv η t))
    (h0 : (-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))))) /
        (2 * Real.sqrt (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t))))) -
      S.chartSpeedC2 e he η t = 0) :
    discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t = 0 := by
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  have hηρ : η t ∈ Metric.ball x₀ ρ := ball_r_sub hL hηt
  have hηT : η t ∈ e.target := hD.1 hηρ
  obtain ⟨-, hPP⟩ := log_radial hD hκ hL hR hG hx hηt hct.coneC
  have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηT
  have hq : 0 < -((S.metric e he).g x (Φ x (η t)) (Φ x (η t))) := by linarith [hct.1]
  have hG' : 0 ≤ -(S.metric e he).g (η t) (deriv η t) (deriv η t) := by linarith [hv.1]
  have hA : -(S.metric e he).g (η t) (deriv η t)
      (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))) =
      Real.sqrt (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t)))) *
        S.chartSpeedC2 e he η t := by
    have h1 : (-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))))) /
        (2 * Real.sqrt (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t))))) =
        S.chartSpeedC2 e he η t := by linarith
    rw [div_eq_iff (by positivity)] at h1
    linarith
  have hsq : ((S.metric e he).g (η t) (deriv η t)
      (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) ^ 2 =
      (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t)))) *
        (-(S.metric e he).g (η t) (deriv η t) (deriv η t)) := by
    have h2 : ((S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) ^ 2 =
        (Real.sqrt (-((S.metric e he).g x (Φ x (η t)) (Φ x (η t)))) *
          S.chartSpeedC2 e he η t) ^ 2 := by rw [← hA]; ring
    rw [h2, mul_pow, Real.sq_sqrt hq.le]
    simp only [chartSpeedC2]
    rw [Real.sq_sqrt hG']
  simp only [discQ]
  have hsym : (S.metric e he).g (η t) (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))
      (deriv η t) = (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))) :=
    hb.symm _ _
  rw [hsym, hsq]
  ring

/-- If the single-piece comparison is attained on `[c,d]` and the log is strictly timelike on
`(c,d)`, then the reverse-Cauchy–Schwarz discriminant vanishes on `(c,d)`. -/
theorem discQ_zero_of_eq (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {c d : ℝ} (hcd : c < d)
    (hη : ∀ t ∈ Icc c d, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc c d, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc c d, S.coneC0 e he (η t) (deriv η t))
    (hT : ∀ t ∈ Ioc c d, S.coneT e he x (Φ x (η t)))
    (heq : ∫ t in c..d, S.chartSpeedC2 e he η t =
      Real.sqrt (-((S.metric e he).g x (Φ x (η d)) (Φ x (η d)))) -
        Real.sqrt (-((S.metric e he).g x (Φ x (η c)) (Φ x (η c))))) :
    ∀ t ∈ Ioo c d, discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t = 0 := by
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) with hQ_def
  have hWt : ∀ t ∈ Icc c d, η t ∈ e.target := fun t ht => hD.1 (ball_r_sub hL (hW t ht))
  have hQd : ∀ t ∈ Icc c d, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t)
      (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t := by
    intro t ht
    have h := hasDerivAt_logQ hD hL hG (x := x) (η := η)
      hx (hW t ht) ((hη t ht).differentiableAt (by norm_num))

    exact h



  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc c d) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt t ht)).continuousWithinAt
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, S.chartSpeedC2 e he η s with hF_def
  have hint : ∀ t ∈ Icc c d, IntervalIntegrable (S.chartSpeedC2 e he η) volume c t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFd : ∀ t ∈ Ioo c d, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))))) /
        (2 * Real.sqrt (-Q t)) - S.chartSpeedC2 e he η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 (hT t ⟨ht.1, ht.2.le⟩).1).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeedC2 (hη t htI) (hWt t htI))
    exact h1.sub h2
  have hFc : ContinuousOn F (Icc c d) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := S.chartSpeedC2 e he η) (a := c) (b := d)
      (by rw [uIcc_of_le hcd.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hcd.le] at this
  have hmono : MonotoneOn F (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [HasDerivAt.deriv (f := F) (hFd t ht)]
      have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
      exact rho_deriv_nonneg hD hκ hL hR hG (x := x) (η := η) (t := t)
        hx (hW t htI) (hT t ⟨ht.1, ht.2.le⟩) (hcone t htI)



  have hFcd : F c = F d := by
    simp only [hF_def, intervalIntegral.integral_same, sub_zero]
    rw [heq]
    ring
  have hconst : ∀ t ∈ Icc c d, F t = F c := fun t ht =>
    le_antisymm (hFcd ▸ hmono ht ⟨hcd.le, le_rfl⟩ ht.2) (hmono ⟨le_rfl, hcd.le⟩ ht ht.1)
  intro t ht
  have hev : F =ᶠ[𝓝 t] fun _ => F c :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hconst s (Ioo_subset_Icc_self hs)
  have h0 := (hFd t ht).unique ((hasDerivAt_const t (F c)).congr_of_eventuallyEq hev)
  have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
  exact discQ_eq_zero hD hκ hL hR hG (x := x) (η := η) (t := t) hx (hW t htI)
    (hT t ⟨ht.1, ht.2.le⟩) (hcone t htI) h0




/-- From a vanishing discriminant to proportional future vectors at the same reading. -/
theorem parallel_of_discQ (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ r) (hwc : S.coneC e he x (Φ x (η t)))
    (hv : S.coneC e he (η t) (deriv η t))
    (h : discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t = 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η t =
      c • fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)) := by
  set P := fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)) with hP_def
  set Q := (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) with hQ_def
  have hηρ : η t ∈ Metric.ball x₀ ρ := ball_r_sub hL hηt
  have hηT : η t ∈ e.target := hD.1 hηρ
  obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx hηt hwc
  have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηT
  have hTη : (S.metric e he).g (η t) (S.timeField e he (η t)) (S.timeField e he (η t)) < 0 :=
    timeField_neg_target hηT
  have hQPP : (S.metric e he).g (η t) P P = Q := hPP
  have hkey : (S.metric e he).g (η t) P (deriv η t) ^ 2 =
      Q * (S.metric e he).g (η t) (deriv η t) (deriv η t) := by
    have h1 : discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t =
        (S.metric e he).g (η t) P (deriv η t) ^ 2 -
          Q * (S.metric e he).g (η t) (deriv η t) (deriv η t) := rfl
    rw [h1] at h
    linarith
  have hid : (S.metric e he).g (η t) P P *
      (S.metric e he).g (η t) (deriv η t) (deriv η t) =
      (S.metric e he).g (η t) P (deriv η t) ^ 2 := by
    rw [hQPP]
    exact hkey.symm
  exact eq_smul_of_reverse_cs_eq hb hTη hP.2.1 hP.1 hv.2.1 hv.1
    (coneC_time_neg hηT hP) (coneC_time_neg hηT hv)
    (coneC0_inner_nonpos hηT hP.2 hv.2) hid

end LorentzSpacetimeC2

end SingularityLab.Geometry
