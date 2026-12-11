import SingularityLab.Geometry.C2NonlinearChartSplice
import SingularityLab.Geometry.SG40Conn

/-!
# Actual nonlinear junction repair, endpoint equality and metric phase
An actual chart repair with a linear cutoff: no affine-transition hypothesis, no requirement
that derivatives match at a finite PW junction, and no assumed timelike-connection provider.
Negative-density preservation is the separate compact phase-energy estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap Asymptotics SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

noncomputable def c2RepairBeta (a b t : ℝ) : ℝ := (b - t) / (b - a)

theorem c2RepairBeta_left {a b : ℝ} (hab : a < b) : c2RepairBeta a b a = 1 := by
  unfold c2RepairBeta
  exact div_self (sub_pos.mpr hab).ne'

theorem c2RepairBeta_right (a b : ℝ) : c2RepairBeta a b b = 0 := by
  simp [c2RepairBeta]

theorem hasDerivAt_c2RepairBeta (a b t : ℝ) :
    HasDerivAt (c2RepairBeta a b) (-(b - a)⁻¹) t := by
  have h := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)
  convert h using 1 <;> first | rfl | (simp only [zero_sub, one_div, neg_div])

theorem contDiff_c2RepairBeta (a b : ℝ) : ContDiff ℝ 1 (c2RepairBeta a b) :=
  (contDiff_const.sub contDiff_id).div_const _

theorem c2RepairBeta_bounds {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    0 ≤ c2RepairBeta a b t ∧ c2RepairBeta a b t ≤ 1 := by
  have hspan := sub_pos.mpr hab
  constructor
  · exact div_nonneg (by linarith [ht.2]) hspan.le
  · exact (div_le_iff₀ hspan).2 (by linarith [ht.1])

noncomputable def c2JunctionMismatch (e : OpenPartialHomeomorph X E)
    (L R : ℝ → ℝ → X) (a s : ℝ) : E := e (L s a) - e (R s a)

noncomputable def c2LinearRepairRead (e : OpenPartialHomeomorph X E)
    (R : ℝ → ℝ → X) (Δ : ℝ → E) (a b s t : ℝ) : E :=
  e (R s t) + c2RepairBeta a b t • Δ s

noncomputable def c2LinearRepair (e : OpenPartialHomeomorph X E)
    (R : ℝ → ℝ → X) (Δ : ℝ → E) (a b s t : ℝ) : X :=
  e.symm (c2LinearRepairRead e R Δ a b s t)

/-- The actual perturbation of chart position and chart velocity. -/
noncomputable def c2RepairPhaseError (Δ : ℝ → E) (a b s t : ℝ) : E × E :=
  (c2RepairBeta a b t • Δ s, (-(b - a)⁻¹) • Δ s)

/-- All intermediate phases used to construct the actual compact phase image. -/
noncomputable def c2LinearRepairPhaseBetween (e : OpenPartialHomeomorph X E)
    (R : ℝ → ℝ → X) (v : ℝ → ℝ → E) (Δ : ℝ → E) (a b : ℝ)
    (p : ℝ × (ℝ × ℝ)) : E × E :=
  (e (R p.1 p.2.1), v p.1 p.2.1) + p.2.2 • c2RepairPhaseError Δ a b p.1 p.2.1

theorem c2LinearRepairPhaseBetween_zero {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {v : ℝ → ℝ → E} {Δ : ℝ → E} {a b t r : ℝ} (hΔ : Δ 0 = 0) :
    c2LinearRepairPhaseBetween e R v Δ a b (0, (t, r)) = (e (R 0 t), v 0 t) := by
  simp [c2LinearRepairPhaseBetween, c2RepairPhaseError, hΔ]

theorem c2RepairPhaseError_norm_le {Δ : ℝ → E} {a b s t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) :
    ‖c2RepairPhaseError Δ a b s t‖ ≤ (1 + |(b - a)⁻¹|) * ‖Δ s‖ := by
  obtain ⟨hβ0, hβ1⟩ := c2RepairBeta_bounds hab ht
  rw [c2RepairPhaseError, Prod.norm_def]
  apply max_le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
    have hβ := mul_le_mul_of_nonneg_right hβ1 (norm_nonneg (Δ s))
    nlinarith [mul_nonneg (abs_nonneg (b - a)⁻¹) (norm_nonneg (Δ s))]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    nlinarith [norm_nonneg (Δ s)]

/-- Full-strip continuity is supplied by the actual SG40 read/velocity boxes. It is stronger
than continuity only at s=0, and is what compactness of the phase IMAGE actually requires. -/
theorem continuousOn_c2LinearRepairPhaseBetween {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {v : ℝ → ℝ → E} {Δ : ℝ → E} {a b η : ℝ}
    (hread : ContinuousOn (fun p : ℝ × ℝ => e (R p.1 p.2)) (Icc (-η) η ×ˢ Icc a b))
    (hvel : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc (-η) η ×ˢ Icc a b))
    (hΔ : ContinuousOn Δ (Icc (-η) η)) :
    ContinuousOn (c2LinearRepairPhaseBetween e R v Δ a b)
      (Icc (-η) η ×ˢ (Icc a b ×ˢ Icc (0 : ℝ) 1)) := by
  let Ω : Set (ℝ × (ℝ × ℝ)) := Icc (-η) η ×ˢ (Icc a b ×ˢ Icc (0 : ℝ) 1)
  have hx : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => e (R p.1 p.2.1)) Ω :=
    hread.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hv : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => v p.1 p.2.1) Ω :=
    hvel.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hd : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Δ p.1) Ω :=
    hΔ.comp continuousOn_fst (fun p hp => hp.1)
  have hb' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => c2RepairBeta a b p.2.1) Ω :=
    (contDiff_c2RepairBeta a b).continuous.comp_continuousOn continuousOn_snd.fst
  have he : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => c2RepairPhaseError Δ a b p.1 p.2.1) Ω :=
    (hb'.smul hd).prodMk (continuousOn_const.smul hd)
  exact (hx.prodMk hv).add (continuousOn_snd.snd.smul he)

theorem c2JunctionMismatch_zero {e : OpenPartialHomeomorph X E}
    {L R : ℝ → ℝ → X} {a : ℝ} (h : L 0 a = R 0 a) : c2JunctionMismatch e L R a 0 = 0 := by
  simp only [c2JunctionMismatch, h, sub_self]

theorem continuousAt_c2JunctionMismatch {e : OpenPartialHomeomorph X E}
    {L R : ℝ → ℝ → X} {a : ℝ}
    (hL : ContinuousAt (fun s => e (L s a)) 0)
    (hR : ContinuousAt (fun s => e (R s a)) 0) :
    ContinuousAt (c2JunctionMismatch e L R a) 0 := hL.sub hR

/-- Actual uniform chart-target membership from continuity at the compact central segment.
No source membership of an undefined inverse-chart expression is assumed. -/
theorem c2LinearRepair_uniform_target {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b : ℝ}
    (hread : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × ℝ => e (R p.1 p.2)) (0, t))
    (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0)
    (hsrc0 : ∀ t ∈ Icc a b, R 0 t ∈ e.source) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b,
      c2LinearRepairRead e R Δ a b s t ∈ e.target := by
  have hevent : ∀ t ∈ Icc a b, ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t),
      c2LinearRepairRead e R Δ a b p.1 p.2 ∈ e.target := by
    intro t ht
    have hbeta : ContinuousAt (fun p : ℝ × ℝ => c2RepairBeta a b p.2) (0, t) :=
      (contDiff_c2RepairBeta a b).continuous.continuousAt.comp continuousAt_snd
    have hdelta : ContinuousAt (fun p : ℝ × ℝ => Δ p.1) (0, t) :=
      hΔ.comp_of_eq continuousAt_fst rfl
    have hcont := (hread t ht).add (hbeta.smul hdelta)
    have hmem : c2LinearRepairRead e R Δ a b 0 t ∈ e.target := by
      simpa only [c2LinearRepairRead, hΔ0, smul_zero, add_zero] using e.map_source (hsrc0 t ht)
    exact hcont.eventually (e.open_target.mem_nhds hmem)
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      c2LinearRepairRead e R Δ a b s t ∈ e.target :=
    isCompact_Icc.eventually_forall_of_forall_eventually hevent
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hall
  exact ⟨δ, hδ, fun s hs => hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)⟩

theorem c2LinearRepair_mem_source {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ}
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    c2LinearRepair e R Δ a b s t ∈ e.source := e.map_target hmem

theorem c2LinearRepair_read {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ}
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    e (c2LinearRepair e R Δ a b s t) = c2LinearRepairRead e R Δ a b s t := e.right_inv hmem

/-- Exact junction equality. Only the actual left point's membership in the right chart is
needed; the matching is an equality in X, not an equality of preferred-chart approximations. -/
theorem c2LinearRepair_left {e : OpenPartialHomeomorph X E}
    {L R : ℝ → ℝ → X} {a b s : ℝ} (hab : a < b) (hL : L s a ∈ e.source) :
    c2LinearRepair e R (c2JunctionMismatch e L R a) a b s a = L s a := by
  unfold c2LinearRepair c2LinearRepairRead
  rw [c2RepairBeta_left hab, one_smul]
  have hread : e (R s a) + c2JunctionMismatch e L R a s = e (L s a) := by
    unfold c2JunctionMismatch
    abel
  rw [hread]
  exact e.left_inv hL

/-- Linear β already keeps the next endpoint canonical. A neighbourhood-zero cutoff is
unnecessary because derivative jumps are permitted by the original finite PW class. -/
theorem c2LinearRepair_right {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s : ℝ} (hR : R s b ∈ e.source) :
    c2LinearRepair e R Δ a b s b = R s b := by
  unfold c2LinearRepair c2LinearRepairRead
  rw [c2RepairBeta_right, zero_smul, add_zero]
  exact e.left_inv hR

theorem c2LinearRepair_zero {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b t : ℝ} (hΔ0 : Δ 0 = 0) (hR : R 0 t ∈ e.source) :
    c2LinearRepair e R Δ a b 0 t = R 0 t := by
  unfold c2LinearRepair c2LinearRepairRead
  rw [hΔ0, smul_zero, add_zero]
  exact e.left_inv hR

/-- The derivative is an actual derivative in the real curve parameter. -/
theorem hasDerivAt_c2LinearRepairRead {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t) :
    HasDerivAt (c2LinearRepairRead e R Δ a b s) (v - (b - a)⁻¹ • Δ s) t := by
  have h := hR.add ((hasDerivAt_c2RepairBeta a b t).smul_const (Δ s))
  refine h.congr_deriv ?_
  simp only [neg_smul, sub_eq_add_neg]

/-- The inverse-chart identity is differentiated on an ACTUAL open target neighbourhood. -/
theorem c2LinearRepair_chart_hasDerivAt {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    HasDerivAt (fun r => e (c2LinearRepair e R Δ a b s r)) (v - (b - a)⁻¹ • Δ s) t := by
  have hd := hasDerivAt_c2LinearRepairRead (Δ := Δ) (a := a) (b := b) hR
  have heq : (fun r => e (c2LinearRepair e R Δ a b s r)) =ᶠ[𝓝 t]
      c2LinearRepairRead e R Δ a b s := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with r hr
    exact e.right_inv hr
  exact hd.congr_of_eventuallyEq heq

theorem c2LinearRepair_continuousAt {e : OpenPartialHomeomorph X E}
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    ContinuousAt (c2LinearRepair e R Δ a b s) t :=
  (e.continuousAt_symm hmem).comp (hasDerivAt_c2LinearRepairRead (Δ := Δ) (a := a) (b := b) hR).continuousAt

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem c2LinearRepair_c1CurveAt {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ}
    (hR : ContDiffAt ℝ 1 (fun r => e (R s r)) t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    C1CurveAt (E := E) (c2LinearRepair e R Δ a b s) t := by
  have hread : ContDiffAt ℝ 1 (c2LinearRepairRead e R Δ a b s) t :=
    hR.add ((contDiff_c2RepairBeta a b).contDiffAt.smul contDiffAt_const)
  have hc : ContinuousAt (c2LinearRepair e R Δ a b s) t :=
    (e.continuousAt_symm hmem).comp hread.continuousAt
  have heq : (fun r => e (c2LinearRepair e R Δ a b s r)) =ᶠ[𝓝 t]
      c2LinearRepairRead e R Δ a b s := by
    filter_upwards [hread.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with r hr
    exact e.right_inv hr
  exact SG40Spec.c1CurveAt_of_chart he hc (e.map_target hmem) (hread.congr_of_eventuallyEq heq)

theorem c2LinearRepair_density (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target) :
    S.gA (c2LinearRepair e R Δ a b s) (vel (c2LinearRepair e R Δ a b s))
      (vel (c2LinearRepair e R Δ a b s)) t =
      (S.metric e he).g (c2LinearRepairRead e R Δ a b s t)
        (v - (b - a)⁻¹ • Δ s) (v - (b - a)⁻¹ • Δ s) := by
  have hc := c2LinearRepair_continuousAt hR hmem
  have hd := c2LinearRepair_chart_hasDerivAt hR hmem
  have hsrc := e.map_target hmem
  have hcd := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
  rw [S.gA_vel_chart hcd he hsrc, hd.deriv, c2LinearRepair_read hmem]

/-- Actual C² metric continuity and its actual continuous time field preserve the start
orientation for small s. No continuity of a changing preferred chart is assumed. -/
theorem c2LinearRepair_start_future_pair_eventually (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {v Δ : ℝ → E} {a b : ℝ}
    (hread : ContinuousAt (fun s => e (R s a)) 0) (hv : ContinuousAt v 0)
    (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0) (hsrc0 : R 0 a ∈ e.source)
    (hfut0 : (S.metric e he).g (e (R 0 a)) (S.timeField e he (e (R 0 a))) (v 0) < 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), c2LinearRepairRead e R Δ a b s a ∈ e.target ∧
      (S.metric e he).g (c2LinearRepairRead e R Δ a b s a)
        (S.timeField e he (c2LinearRepairRead e R Δ a b s a))
        (v s - (b - a)⁻¹ • Δ s) < 0 := by
  let x : ℝ → E := fun s => c2LinearRepairRead e R Δ a b s a
  let w : ℝ → E := fun s => v s - (b - a)⁻¹ • Δ s
  have hx : ContinuousAt x 0 := hread.add (continuousAt_const.smul hΔ)
  have hw : ContinuousAt w 0 := hv.sub (continuousAt_const.smul hΔ)
  have hx0 : x 0 = e (R 0 a) := by simp [x, c2LinearRepairRead, hΔ0]
  have hw0 : w 0 = v 0 := by simp [w, hΔ0]
  have ht : x 0 ∈ e.target := by rw [hx0]; exact e.map_source hsrc0
  have hU : x 0 ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg := ((S.metric e he).contDiffAt_g hU).continuousAt
  have hT := (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds ht)
  have hP : ContinuousAt (fun s => (S.metric e he).g (x s) (S.timeField e he (x s)) (w s)) 0 :=
    ((hg.comp hx).clm_apply (hT.comp hx)).clm_apply hw
  have hP0 : (S.metric e he).g (x 0) (S.timeField e he (x 0)) (w 0) < 0 := by
    rw [hx0, hw0]
    exact hfut0
  have hsource : ∀ᶠ s in 𝓝 (0 : ℝ), x s ∈ e.target :=
    hx.preimage_mem_nhds (e.open_target.mem_nhds ht)
  exact hsource.and (hP.eventually (gt_mem_nhds hP0))

theorem c2LinearRepair_future_of_chart_pair (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {R : ℝ → ℝ → X} {Δ : ℝ → E} {a b s t : ℝ} {v : E}
    (hR : HasDerivAt (fun r => e (R s r)) v t)
    (hmem : c2LinearRepairRead e R Δ a b s t ∈ e.target)
    (hneg : (S.metric e he).g (c2LinearRepairRead e R Δ a b s t)
      (v - (b - a)⁻¹ • Δ s) (v - (b - a)⁻¹ • Δ s) < 0)
    (hfut : (S.metric e he).g (c2LinearRepairRead e R Δ a b s t)
      (S.timeField e he (c2LinearRepairRead e R Δ a b s t))
      (v - (b - a)⁻¹ • Δ s) < 0) :
    S.IsFutureVecC2 (c2LinearRepair e R Δ a b s t) (vel (c2LinearRepair e R Δ a b s) t) := by
  let c := c2LinearRepair e R Δ a b s
  have hc := c2LinearRepair_continuousAt hR hmem
  have hd := c2LinearRepair_chart_hasDerivAt hR hmem
  have hsrc := e.map_target hmem
  have hcd := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
  have hn : S.gA c (vel c) (vel c) t < 0 := by
    rw [c2LinearRepair_density S he hR hmem]
    exact hneg
  have hv0 : vel (E := E) c t ≠ 0 := by
    intro hz
    simp [LorentzSpacetimeC2.gA, hz] at hn
  apply (S.isFutureVecC2_iff_chart hn.le hv0 he hsrc).2
  have htr : trD (chartAt E (c t)) e (c t) (vel c t) = v - (b - a)⁻¹ • Δ s := by
    rw [← hd.deriv, deriv_chart hcd he hsrc]
    rfl
  rw [htr, c2LinearRepair_read hmem]
  exact hfut

/-- Exact relation to the CHECKED nonlinear mismatch for two actual chart corrections.
The correction vectors correspond by the actual tangent transition at the physical junction.
The displayed equality is obtained before taking any derivatives or little-o estimates. -/
theorem c2JunctionMismatch_chartCorr_eq {eL eR : OpenPartialHomeomorph X E}
    {F : ℝ → ℝ → X} {ν : ℝ → ℝ} {VL VR : ℝ → E} {x : X} {a s : ℝ}
    (hbase : F s a ∈ eL.source)
    (hRightTarget : eR (F s a) + (s ^ 2 * ν a) • VR a ∈ eR.target)
    (hvec : VR a = trD eL eR x (VL a)) :
    c2JunctionMismatch eR (SG40Spec.chartCorr eL F ν VL) (SG40Spec.chartCorr eR F ν VR) a s =
      c2ChartSpliceError eL eR x (fun r => eL (F r a)) (ν a) (VL a) s := by
  have htrans : transition eL eR (eL (F s a)) = eR (F s a) := by
    change eR (eL.symm (eL (F s a))) = eR (F s a)
    rw [eL.left_inv hbase]
  unfold c2JunctionMismatch SG40Spec.chartCorr c2ChartSpliceError
  rw [eR.right_inv hRightTarget, htrans, hvec]
  change eR (eL.symm (eL (F s a) + (s ^ 2 * ν a) • VL a)) -
      (eR (F s a) + (s ^ 2 * ν a) • trD eL eR x (VL a)) =
    eR (eL.symm (eL (F s a) + (s ^ 2 * ν a) • VL a)) - eR (F s a) -
      (s ^ 2 * ν a) • trD eL eR x (VL a)
  abel

/-- Separate actual C¹ branch extensions may have derivative jumps at the join. Equality
is needed only at this junction and this s, including equality of the profile VALUE there. -/
theorem c2JunctionMismatch_chartCorr_eq_of_join {eL eR : OpenPartialHomeomorph X E}
    {FL FR : ℝ → ℝ → X} {νL νR : ℝ → ℝ} {VL VR : ℝ → E} {x : X} {a s : ℝ}
    (hjoin : FL s a = FR s a) (hν : νL a = νR a)
    (hbase : FL s a ∈ eL.source)
    (hRightTarget : eR (FR s a) + (s ^ 2 * νR a) • VR a ∈ eR.target)
    (hvec : VR a = trD eL eR x (VL a)) :
    c2JunctionMismatch eR (SG40Spec.chartCorr eL FL νL VL)
      (SG40Spec.chartCorr eR FR νR VR) a s =
      c2ChartSpliceError eL eR x (fun r => eL (FL r a)) (νL a) (VL a) s := by
  have htrans : transition eL eR (eL (FL s a)) = eR (FL s a) := by
    change eR (eL.symm (eL (FL s a))) = eR (FL s a)
    rw [eL.left_inv hbase]
  unfold c2JunctionMismatch SG40Spec.chartCorr c2ChartSpliceError
  rw [eR.right_inv hRightTarget, ← hjoin, ← hν, htrans, hvec]
  change eR (eL.symm (eL (FL s a) + (s ^ 2 * νL a) • VL a)) -
      (eR (FL s a) + (s ^ 2 * νL a) • trD eL eR x (VL a)) =
    eR (eL.symm (eL (FL s a) + (s ^ 2 * νL a) • VL a)) - eR (FL s a) -
      (s ^ 2 * νL a) • trD eL eR x (VL a)
  abel

/-- Lowest existing generic future-direction result, shifted to an arbitrary interval.
No joint C² family/density or single straight-baseline hypothesis is required. -/
theorem c2_tlPiece_of_c1_density_start (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {a b : ℝ}
    (hab : a < b) (hc1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) c t)
    (hneg : ∀ t ∈ Icc a b, S.gA c (vel c) (vel c) t < 0)
    (hfut : S.IsFutureVecC2 (c a) (vel c a)) : S.TLPiece c a b := by
  have hshift : S.IsFutureTimelikeC1On (fun r => c (a + r)) 0 (b - a) := by
    apply SG37Spec.chordTimelikeOfDensity S (fun r => c (a + r)) (b - a) (sub_pos.mpr hab)
      (fun r hr => SG40Spec.c1_shift (hc1 (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    · intro r hr
      have h := hneg (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      change (S.met (c (a + r))).g _ (vel (fun r => c (a + r)) r) (vel (fun r => c (a + r)) r) < 0
      rw [SG40Spec.vel_shift]
      exact h
    · simpa only [SG40Spec.vel_shift, add_zero] using hfut
  exact ⟨hab, SG40Spec.ftl_shift S hshift⟩

end SingularityLab.Geometry
