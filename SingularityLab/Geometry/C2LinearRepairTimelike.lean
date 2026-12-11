import SingularityLab.Geometry.C2NonlinearJunctionRepair
import SingularityLab.Geometry.C2ChartRepairEnergy

/-!
# Actual local nonlinear repair produces future timelike pieces

Actual local nonlinear junction repair. The phase error is DERIVED from the actual vector
mismatch o(s²), then the production compact-image energy theorem and production kinematics
give actual TLPiece slices and exact endpoints. No phase-error/connection provider is added.
The SG40 application still must supply these explicit raw-family, source and margin facts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap Asymptotics SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

/-- The actual two phase functions differ by the explicit repair vector. A scalar o(s²)
estimate at the junction gives a UNIFORM phase estimate on the whole closed time piece. -/
theorem c2LinearRepair_phase_uniform_small
    {e : OpenPartialHomeomorph X E} {R : ℝ → ℝ → X} {v : ℝ → ℝ → E}
    {Δ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hΔ : Δ =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ‖(e (R s t), v s t) -
        (c2LinearRepairRead e R Δ a b s t, v s t - (b - a)⁻¹ • Δ s)‖ ≤ ε * s ^ 2 := by
  let B : ℝ := 1 + |(b - a)⁻¹|
  have hB : 0 < B := by dsimp [B]; positivity
  intro ε hε
  have he : 0 < ε / B := div_pos hε hB
  filter_upwards [(isLittleO_iff.mp hΔ) he] with s hs
  intro t ht
  have hdiff : (e (R s t), v s t) -
      (c2LinearRepairRead e R Δ a b s t, v s t - (b - a)⁻¹ • Δ s) =
        -c2RepairPhaseError Δ a b s t := by
    ext <;> simp only [c2LinearRepairRead, c2RepairPhaseError,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    · abel
    · simp only [neg_smul]
      abel
  have hs' : ‖Δ s‖ ≤ ε / B * s ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] using hs
  rw [hdiff, norm_neg]
  calc
    _ ≤ B * ‖Δ s‖ := c2RepairPhaseError_norm_le hab ht
    _ ≤ B * (ε / B * s ^ 2) := mul_le_mul_of_nonneg_left hs' hB.le
    _ = ε * s ^ 2 := by field_simp [hB.ne']

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Two separate actual branch extensions and two profile extensions give the checked
little-o mismatch once their VALUES match at the junction. No shared global C¹ is required. -/
theorem c2JunctionMismatch_chartCorr_isLittleO_of_join
    {eL eR : OpenPartialHomeomorph X E} (heL : eL ∈ atlas E X) (heR : eR ∈ atlas E X)
    {FL FR : ℝ → ℝ → X} {νL νR : ℝ → ℝ} {VL VR : ℝ → E} {x : X} {a : ℝ}
    (hxL : x ∈ eL.source) (hxR : x ∈ eR.source)
    (hread : ContinuousAt (fun s => eL (FL s a)) 0) (hbase0 : FL 0 a = x)
    (hjoin : ∀ᶠ s in 𝓝 (0 : ℝ), FL s a = FR s a)
    (hν : νL a = νR a) (hvec : VR a = trD eL eR x (VL a))
    (hbase : ∀ᶠ s in 𝓝 (0 : ℝ), FL s a ∈ eL.source)
    (hTarget : ∀ᶠ s in 𝓝 (0 : ℝ), eR (FR s a) + (s ^ 2 * νR a) • VR a ∈ eR.target) :
    c2JunctionMismatch eR (SG40Spec.chartCorr eL FL νL VL)
      (SG40Spec.chartCorr eR FR νR VR) a =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2) := by
  have hlo := c2ChartSpliceError_isLittleO heL heR hxL hxR hread (congrArg eL hbase0)
    (νL a) (VL a)
  have heq : c2ChartSpliceError eL eR x (fun s => eL (FL s a)) (νL a) (VL a) =ᶠ[𝓝 (0 : ℝ)]
      c2JunctionMismatch eR (SG40Spec.chartCorr eL FL νL VL)
        (SG40Spec.chartCorr eR FR νR VR) a := by
    filter_upwards [hjoin, hbase, hTarget] with s hs hb ht
    exact (c2JunctionMismatch_chartCorr_eq_of_join hs hν hb ht hvec).symm
  exact hlo.congr' heq (Eventually.of_forall fun _ => rfl)

/-- Actual sufficiently small NONZERO repair slices are future timelike, with the same
junction and canonical right endpoint. All premises refer to the displayed actual families,
actual chart source, actual metric density or ordinary analytic regularity.

`hread0` and `hvel0` are the central ambient continuity facts delivered by an actual open SG40
box; closed-strip continuity alone does not imply these ambient endpoint facts. -/
theorem c2LinearRepair_tlPiece_eventually (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {L R : ℝ → ℝ → X} {v : ℝ → ℝ → E} {Δ : ℝ → E} {a b ρ η : ℝ}
    (hab : a < b) (hρ : 0 < ρ) (hη : 0 < η)
    (hΔeq : Δ = c2JunctionMismatch e L R a) (hjoin0 : L 0 a = R 0 a)
    (hLcont : ContinuousAt (fun s => L s a) 0)
    (hsrc : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b, R s t ∈ e.source)
    (hread : ContinuousOn (fun p : ℝ × ℝ => e (R p.1 p.2)) (Icc (-ρ) ρ ×ˢ Icc a b))
    (hvel : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc (-ρ) ρ ×ˢ Icc a b))
    (hread0 : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × ℝ => e (R p.1 p.2)) (0, t))
    (hvel0 : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × ℝ => v p.1 p.2) (0, t))
    (hΔcont : ContinuousOn Δ (Icc (-ρ) ρ))
    (hΔsmall : Δ =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2))
    (hderiv : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b,
      HasDerivAt (fun r => e (R s r)) (v s t) t)
    (hc1 : ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun r => e (R s r)) t)
    (hnegative : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      (S.metric e he).g (e (R s t)) (v s t) (v s t) ≤ -η * s ^ 2)
    (hfuture0 : (S.metric e he).g (e (R 0 a)) (S.timeField e he (e (R 0 a))) (v 0 a) < 0) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.TLPiece (c2LinearRepair e R Δ a b s) a b ∧
      c2LinearRepair e R Δ a b s a = L s a ∧ c2LinearRepair e R Δ a b s b = R s b ∧
      ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t ≤ -(η / 2) * s ^ 2 := by
  let M := S.metric e he
  let Box : Set (ℝ × ℝ) := Icc (-ρ) ρ ×ˢ Icc a b
  let P : ℝ × ℝ → E × E := fun p => (e (R p.1 p.2), v p.1 p.2)
  let Q : ℝ × ℝ → E × E := fun p =>
    (c2LinearRepairRead e R Δ a b p.1 p.2, v p.1 p.2 - (b - a)⁻¹ • Δ p.1)
  have hΔ0 : Δ 0 = 0 := by rw [hΔeq]; exact c2JunctionMismatch_zero hjoin0
  have hΔat : ContinuousAt Δ 0 := hΔcont.continuousAt (Icc_mem_nhds (by linarith) hρ)
  have hD : ContinuousOn (fun p : ℝ × ℝ => Δ p.1) Box :=
    hΔcont.comp continuousOn_fst (fun p hp => hp.1)
  have hβ : ContinuousOn (fun p : ℝ × ℝ => c2RepairBeta a b p.2) Box :=
    (contDiff_c2RepairBeta a b).continuous.comp_continuousOn continuousOn_snd
  have hP : ContinuousOn P Box := hread.prodMk hvel
  have hQ : ContinuousOn Q Box :=
    (hread.add (hβ.smul hD)).prodMk (hvel.sub (continuousOn_const.smul hD))
  have hP0 : ∀ t ∈ Icc a b, ContinuousAt P (0, t) := fun t ht =>
    (hread0 t ht).prodMk (hvel0 t ht)
  have hQ0 : ∀ t ∈ Icc a b, ContinuousAt Q (0, t) := by
    intro t ht
    have hd : ContinuousAt (fun p : ℝ × ℝ => Δ p.1) (0, t) :=
      hΔat.comp_of_eq continuousAt_fst rfl
    have hb' : ContinuousAt (fun p : ℝ × ℝ => c2RepairBeta a b p.2) (0, t) :=
      (contDiff_c2RepairBeta a b).continuous.continuousAt.comp continuousAt_snd
    exact ((hread0 t ht).add (hb'.smul hd)).prodMk
      ((hvel0 t ht).sub (continuousAt_const.smul hd))
  have hsrc0 : ∀ t ∈ Icc a b, R 0 t ∈ e.source :=
    hsrc 0 (by simpa only [abs_zero] using hρ)
  have hMP : ∀ t ∈ Icc a b, (P (0, t)).1 ∈ M.U := by
    intro t ht
    rw [S.domain]
    exact e.map_source (hsrc0 t ht)
  have hMQ : ∀ t ∈ Icc a b, (Q (0, t)).1 ∈ M.U := by
    intro t ht
    simpa only [Q, c2LinearRepairRead, hΔ0, smul_zero, add_zero] using hMP t ht
  have hPQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ‖P (s, t) - Q (s, t)‖ ≤ ε * s ^ 2 := c2LinearRepair_phase_uniform_small hab hΔsmall
  have hneg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 ∧
        (s ≠ 0 → M.chartPhaseEnergy (Q (s, t)) < 0) :=
    M.chartPhaseEnergy_negative_after_small_shift isCompact_Icc hρ hη
      hP hQ hP0 hQ0 hMP hMQ hPQ hnegative
  obtain ⟨δT, hδT, hT⟩ := c2LinearRepair_uniform_target hread0 hΔat hΔ0 hsrc0
  have htarget : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      c2LinearRepairRead e R Δ a b s t ∈ e.target := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδT] with s hs
    exact hT s (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hreadA : ContinuousAt (fun s : ℝ => e (R s a)) 0 :=
    (hread0 a ha).comp_of_eq
      (show ContinuousAt (fun s : ℝ => (s, a)) 0 from
        continuousAt_id.prodMk continuousAt_const) rfl
  have hvelA : ContinuousAt (fun s : ℝ => v s a) 0 :=
    (hvel0 a ha).comp_of_eq
      (show ContinuousAt (fun s : ℝ => (s, a)) 0 from
        continuousAt_id.prodMk continuousAt_const) rfl
  have hstart := c2LinearRepair_start_future_pair_eventually S he
    (R := R) (v := fun s => v s a) (Δ := Δ) (a := a) (b := b)
    hreadA hvelA hΔat hΔ0 (hsrc0 a ha) hfuture0
  have hL0 : L 0 a ∈ e.source := by rw [hjoin0]; exact hsrc0 a ha
  have hLsource : ∀ᶠ s in 𝓝 (0 : ℝ), L s a ∈ e.source :=
    hLcont.preimage_mem_nhds (e.open_source.mem_nhds hL0)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
      S.TLPiece (c2LinearRepair e R Δ a b s) a b ∧
      c2LinearRepair e R Δ a b s a = L s a ∧ c2LinearRepair e R Δ a b s b = R s b ∧
      ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t ≤ -(η / 2) * s ^ 2 := by
    filter_upwards [hneg, htarget, hstart, hLsource, hsmall] with s hn ht hf hl hs
    intro hs0
    have hC1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) (c2LinearRepair e R Δ a b s) t :=
      fun t htime => c2LinearRepair_c1CurveAt he (hc1 s hs t htime) (ht t htime)
    have hnegative' : ∀ t ∈ Icc a b,
        S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
          (vel (c2LinearRepair e R Δ a b s)) t < 0 := by
      intro t htime
      rw [c2LinearRepair_density S he (hderiv s hs t htime) (ht t htime)]
      exact (hn t htime).2 hs0
    have hfuture := c2LinearRepair_future_of_chart_pair S he (hderiv s hs a ha)
      (ht a ha) ((hn a ha).2 hs0) hf.2
    refine ⟨c2_tlPiece_of_c1_density_start S hab hC1 hnegative' hfuture, ?_,
      c2LinearRepair_right (hsrc s hs b hb), ?_⟩
    · rw [hΔeq]
      exact c2LinearRepair_left hab hl
    · intro t htime
      rw [c2LinearRepair_density S he (hderiv s hs t htime) (ht t htime)]
      exact (hn t htime).1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hall
  refine ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun s hs0 hs => ?_⟩
  exact hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      lt_of_lt_of_le hs (min_le_left δ ρ)) hs0

end SingularityLab.Geometry
