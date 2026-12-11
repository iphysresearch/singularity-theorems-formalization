import SingularityLab.Geometry.SG28Sat
import SingularityLab.Geometry.SG28Splice

/-!
# SG-28 M2b: saturation at the two ends of a piece (contract §5)

From the single-piece comparison of SG-27 and the discriminant bridge of `SG28Sat`:

* `eq_end_parallel`: if the piece comparison is attained and the log at the end is nonzero, the
  actual end velocity is a positive multiple of the actual radial direction at the end (the
  `Q < 0` case passes to the endpoint by continuity of the discriminant; the `Q = 0` case uses the
  vanishing derivative of `Q` and the null parallel lemma).
* `eq_start_parallel`: the same statement at the start point (the interior case is `Q < 0` on some
  `(a, t₁]`, or the `Q = 0` initial null segment, both through the same tools).

These are the two halves of the SG-28 corner argument: two pieces meeting at one point share the
same base reading and the same log, hence the same radial direction, and saturation at both ends
forces the two actual velocities to be positively proportional.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

/-- **Saturation at the end point.** -/
theorem eq_end_parallel (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a)))
    (heq : ∫ t in a..b, S.chartSpeedC2 e he η t =
      Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
        Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))))
    (hwb : Φ x (η b) ≠ 0) (hvb : deriv η b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η b =
      c • fderiv ℝ (S.expRead e x) (Φ x (η b)) (Φ x (η b)) := by
  obtain ⟨hcb, hanti, -⟩ := piece_causal hD hκ hZ hL hR hG hT₀ hx hab.le hη hW hcone h0
  have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hηb : η b ∈ Metric.ball x₀ r := hW b hb'
  have hwc : S.coneC e he x (Φ x (η b)) := coneC_of_c0 (hcb b hb') hwb
  have hvC : S.coneC e he (η b) (deriv η b) := coneC_of_c0 (hcone b hb') hvb
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) with hQ_def
  rcases lt_or_eq_of_le (hcb b hb').1 with hlt | hzero
  · -- `Q < 0` on a left neighbourhood of `b`
    have hQc : ContinuousAt Q b := continuousAt_logQ' hL hx hηb (hη b hb')
    obtain ⟨t₁, ht₁, ht₁b⟩ : ∃ t₁ ∈ Ioo a b, ∀ t ∈ Icc t₁ b, Q t < 0 := by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hQc.eventually (gt_mem_nhds hlt))
      refine ⟨max ((a + b) / 2) (b - δ / 2), ⟨lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith)⟩, fun t ht => hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_max_right ((a + b) / 2) (b - δ / 2)]
    have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc ht₁.1.le le_rfl
    have heq' : ∫ t in t₁..b, S.chartSpeedC2 e he η t = Real.sqrt (-Q b) - Real.sqrt (-Q t₁) := by
      have hη1 := hη
      have hW1 := hW
      have hc1 := hcone
      obtain ⟨-, -, hL1⟩ := piece_causal hD hκ hZ hL hR hG hT₀ hx ht₁.1.le
        (fun t ht => hη1 t ⟨ht.1, ht.2.trans ht₁.2.le⟩)
        (fun t ht => hW1 t ⟨ht.1, ht.2.trans ht₁.2.le⟩)
        (fun t ht => hc1 t ⟨ht.1, ht.2.trans ht₁.2.le⟩) h0
      obtain ⟨-, -, hL2⟩ := piece_causal hD hκ hZ hL hR hG hT₀ hx ht₁.2.le
        (fun t ht => hη t (hsub ht)) (fun t ht => hW t (hsub ht)) (fun t ht => hcone t (hsub ht))
        (hcb t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
      have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc a b) := fun t ht =>
        (continuousAt_chartSpeedC2 (hη t ht) (hD.1 (ball_r_sub hL (hW t ht)))).continuousWithinAt
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hsc.mono (Icc_subset_Icc le_rfl ht₁.2.le)).intervalIntegrable_of_Icc (μ := volume) ht₁.1.le)
        ((hsc.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht₁.2.le)
      linarith
    have hdisc : ∀ t ∈ Ioo t₁ b, discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t = 0 := by
      refine discQ_zero_of_eq hD hκ hL hR hG hx ht₁.2
        (fun t ht => hη t (hsub ht)) (fun t ht => hW t (hsub ht)) (fun t ht => hcone t (hsub ht))
        (fun t ht => ?_) ?_
      · have htI : t ∈ Icc a b := hsub (Ioc_subset_Icc_self ht)
        have hne : Q t ≠ 0 := (ht₁b t ⟨ht.1.le, ht.2⟩).ne
        exact coneT_of_c0 (hD.1 (ball_r_sub hL hx))
          (hcb t htI) (lt_of_le_of_ne (hcb t htI).1 hne)

      · show ∫ t in t₁..b, S.chartSpeedC2 e he η t = _
        rw [heq']

    have hdb : discQ (S := S) (e := e) (he := he) (Φ := Φ) x η b = 0 := by
      have hc := continuousAt_discQ (S := S) (e := e) (he := he) (Φ := Φ) hD hL hx hηb (hη b hb')

      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
      exact (hdisc t ht).symm
    exact parallel_of_discQ hD hκ hL hR hG hx hηb hwc hvC hdb
  · -- `Q b = 0`: `Q` vanishes on the whole interval
    have hQ0 : ∀ t ∈ Icc a b, Q t = 0 := by
      intro t ht
      have h1 := hanti ht hb' ht.2
      exact le_antisymm (hcb t ht).1 (hzero ▸ h1)

    have hQd := hasDerivAt_logQ hD hL hG (x := x) (η := η) hx hηb
      ((hη b hb').differentiableAt (by norm_num))
    have hder : 2 * (S.metric e he).g (η b) (deriv η b)
        (fderiv ℝ (S.expRead e x) (Φ x (η b)) (Φ x (η b))) = 0 := by
      have h1 := hQd.hasDerivWithinAt (s := Icc a b)
      have h2 : HasDerivWithinAt Q 0 (Icc a b) b :=
        (hasDerivWithinAt_const b (Icc a b) (0 : ℝ)).congr (fun t ht => hQ0 t ht) (hQ0 b hb')
      exact (uniqueDiffOn_Icc hab b hb').eq_deriv _ h1 h2
    obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx hηb hwc
    set P := fderiv ℝ (S.expRead e x) (Φ x (η b)) (Φ x (η b)) with hP_def
    have hQPP : (S.metric e he).g (η b) P P = 0 := hPP.trans hzero

    have hηT : η b ∈ e.target := hD.1 (ball_r_sub hL hηb)
    have hb := isLorentzian_target (S := S) (e := e) (he := he) hηT
    have hgv : (S.metric e he).g (η b) (deriv η b) P = 0 := by
      have h2 : 2 * (S.metric e he).g (η b) (deriv η b) P = 0 := hder
      linarith
    obtain ⟨-, -, c, hc, hceq⟩ :=
      SG27Cone.parallel_of_inner_zero hb (timeField_neg_target (S := S) hηT) hP.2.1 hP.1
        (coneC_time_neg (S := S) hηT hP) hvC.2.1 hvC.1 (coneC_time_neg (S := S) hηT hvC)
        (by rw [hb.symm]; exact hgv)


    exact ⟨c, hc, hceq⟩

/-- **Saturation at the start point.** -/
theorem eq_start_parallel (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a)))
    (heq : ∫ t in a..b, S.chartSpeedC2 e he η t =
      Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
        Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))))
    (hwa : Φ x (η a) ≠ 0) (hva : deriv η a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η a =
      c • fderiv ℝ (S.expRead e x) (Φ x (η a)) (Φ x (η a)) := by
  obtain ⟨hcb, hanti, -⟩ := piece_causal hD hκ hZ hL hR hG hT₀ hx hab.le hη hW hcone h0
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hηa : η a ∈ Metric.ball x₀ r := hW a ha
  have hwc : S.coneC e he x (Φ x (η a)) := coneC_of_c0 h0 hwa
  have hvC : S.coneC e he (η a) (deriv η a) := coneC_of_c0 (hcone a ha) hva
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) with hQ_def
  by_cases hz : ∃ t₁ ∈ Ioc a b, Q t₁ = 0
  · -- a zero segment starts at `a`: `Q ≡ 0` on `[a, t₁]`
    obtain ⟨t₁, ht₁, hQt₁⟩ := hz
    have hQ0 : ∀ t ∈ Icc a t₁, Q t = 0 := by
      intro t ht
      have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans ht₁.2⟩
      have h1 := hanti htI ⟨ht₁.1.le, ht₁.2⟩ ht.2
      exact le_antisymm (hcb t htI).1 (hQt₁ ▸ h1)
    have hQd := hasDerivAt_logQ hD hL hG (x := x) (η := η) hx hηa
      ((hη a ha).differentiableAt (by norm_num))
    have hder : 2 * (S.metric e he).g (η a) (deriv η a)
        (fderiv ℝ (S.expRead e x) (Φ x (η a)) (Φ x (η a))) = 0 := by
      have h1 := hQd.hasDerivWithinAt (s := Icc a t₁)

      have h2 : HasDerivWithinAt Q 0 (Icc a t₁) a :=
        (hasDerivWithinAt_const a (Icc a t₁) (0 : ℝ)).congr (fun t ht => hQ0 t ht)
          (hQ0 a ⟨le_rfl, ht₁.1.le⟩)
      exact (uniqueDiffOn_Icc ht₁.1 a ⟨le_rfl, ht₁.1.le⟩).eq_deriv _ h1 h2
    obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx hηa hwc
    set P := fderiv ℝ (S.expRead e x) (Φ x (η a)) (Φ x (η a)) with hP_def
    have hηT : η a ∈ e.target := hD.1 (ball_r_sub hL hηa)
    have hb := isLorentzian_target (S := S) (e := e) (he := he) hηT
    have hgv : (S.metric e he).g (η a) (deriv η a) P = 0 := by
      have h2 : 2 * (S.metric e he).g (η a) (deriv η a) P = 0 := hder
      linarith
    obtain ⟨-, -, c, hc, hceq⟩ :=
      SG27Cone.parallel_of_inner_zero hb (timeField_neg_target (S := S) hηT) hP.2.1 hP.1
        (coneC_time_neg (S := S) hηT hP) hvC.2.1 hvC.1 (coneC_time_neg (S := S) hηT hvC)
        (by rw [hb.symm]; exact hgv)
    exact ⟨c, hc, hceq⟩
  · -- `Q < 0` on `(a, b]`
    push Not at hz
    have hT : ∀ t ∈ Ioc a b, S.coneT e he x (Φ x (η t)) := fun t ht =>
      coneT_of_c0 (hD.1 (ball_r_sub hL hx)) (hcb t (Ioc_subset_Icc_self ht))
        (lt_of_le_of_ne (hcb t (Ioc_subset_Icc_self ht)).1 (hz t ht))
    have hdisc := discQ_zero_of_eq hD hκ hL hR hG hx hab hη hW hcone hT heq
    have hda : discQ (S := S) (e := e) (he := he) (Φ := Φ) x η a = 0 := by
      have hc := continuousAt_discQ (S := S) (e := e) (he := he) (Φ := Φ) hD hL hx hηa
        (hη a ha)
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact (hdisc t ht).symm
    exact parallel_of_discQ hD hκ hL hR hG hx hηa hwc hvC hda

end LorentzSpacetimeC2

end SingularityLab.Geometry

