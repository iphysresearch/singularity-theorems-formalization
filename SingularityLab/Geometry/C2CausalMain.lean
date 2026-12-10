import SingularityLab.Geometry.C2CausalPW
import SingularityLab.Geometry.C2ExpRadial

/-!
# SG-27 M1e: the same internal local data, radial attainment, local connections, main root

For an arbitrary actual `C²` space-time `S`, atlas chart `e` and `p ∈ e.source`, the SG-26 main
root `uniformLocalExp` gives one actual `Exp` with `ρ, κ, r, Φ`.  Internally:

* `exists_T0_ball`: `T₀ = timeField_e(x₀)` is actual future timelike on a ball (continuity of the
  `C²` metric and of the time field); the outer radius `ro ≤ r` is shrunk into that ball and
  `ExpLogProps` is restricted to `ro` (`expLogProps_mono`);
* `exists_inner`: by joint continuity of `(x,y,s) ↦ expRead x (s Φ(x,y))` at `(x₀,x₀,s)` and
  compactness of `[0,1]`, an inner radius `ri` such that the same actual radial curve between
  points of `U` stays in `R` (no convexity is claimed);
* `radial_basic`, `radial_properTime`, `radial_ccPiece`, `radial_tlPiece`, `radial_zero_log`:
  the actual radial curve is an actual `C¹` piece with the actual proper time `rho_x(y)`;
* `localComparisonAt_exists` and the roots `localCausalData`, `localPieceComparison`,
  `pwProperTime`, `localPWComparison`, `localCausalComparison`.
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

theorem expLogProps_mono (hL : ExpLogProps S e x₀ ρ r Φ) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) :
    ExpLogProps S e x₀ ρ r' Φ := by
  obtain ⟨-, hrρ, hinj, hval, hcd, hself, huniq, hder⟩ := hL
  have hsub : Metric.ball x₀ r' ⊆ Metric.ball x₀ r := Metric.ball_subset_ball hr
  exact ⟨h0, hr.trans hrρ, hinj, fun x hx y hy => hval x (hsub hx) y (hsub hy),
    hcd.mono (prod_mono hsub hsub), fun x hx => hself x (hsub hx),
    fun x hx v hv hev => huniq x (hsub hx) v hv (hsub hev), fun x hx => hder x (hsub hx)⟩

theorem exists_T0_ball (hD : ExpDomainProps S e x₀ ρ κ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, S.coneT e he y (S.timeField e he x₀) := by
  have hx₀ : x₀ ∈ e.target := hD.1 (Metric.mem_ball_self hρ)
  have hU : x₀ ∈ (S.metric e he).U := by rw [S.domain]; exact hx₀
  have hg : ContinuousAt (S.metric e he).g x₀ := ((S.metric e he).contDiffAt_g hU).continuousAt
  have hT : ContinuousAt (S.timeField e he) x₀ :=
    (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hx₀)
  have hTT := timeField_neg_target (S := S) (he := he) hx₀
  have h1 : ∀ᶠ y in 𝓝 x₀,
      (S.metric e he).g y (S.timeField e he x₀) (S.timeField e he x₀) < 0 :=
    ((hg.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually
      (gt_mem_nhds hTT)
  have h2 : ∀ᶠ y in 𝓝 x₀,
      (S.metric e he).g y (S.timeField e he y) (S.timeField e he x₀) < 0 :=
    ((hg.clm_apply hT).clm_apply continuousAt_const).eventually (gt_mem_nhds hTT)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  exact ⟨δ, hδ, fun y hy => hb hy⟩

theorem exists_inner (hD : ExpDomainProps S e x₀ ρ κ) (hZ : ExpZeroProps S e x₀ ρ)
    (hL : ExpLogProps S e x₀ ρ r Φ) :
    ∃ ri > 0, ri ≤ r ∧ ∀ x ∈ Metric.ball x₀ ri, ∀ y ∈ Metric.ball x₀ ri, ∀ s ∈ Icc (0 : ℝ) 1,
      S.expRead e x (s • Φ x y) ∈ Metric.ball x₀ r := by
  have hr : 0 < r := hL.1
  have hρ : 0 < ρ := hr.trans_le hL.2.1
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hΦc : ContinuousAt (fun q : E × E => Φ q.1 q.2) (x₀, x₀) :=
    (contDiffAt_log hL hx₀ hx₀).continuousAt
  have hΦ0 : Φ x₀ x₀ = 0 := log_self hL hx₀
  have hEc : ContinuousAt (fun z : E × E => S.expRead e z.1 z.2) (x₀, 0) :=
    hD.2.2.2.2.continuousOn.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩)
  have hE0 : S.expRead e x₀ 0 = x₀ := expRead_zero hZ (Metric.mem_ball_self hρ)
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : (E × E) × ℝ in 𝓝 ((x₀, x₀), s),
      S.expRead e z.1.1 (z.2 • Φ z.1.1 z.1.2) ∈ Metric.ball x₀ r := by
    intro s _
    have hinner : ContinuousAt (fun z : (E × E) × ℝ => (z.1.1, z.2 • Φ z.1.1 z.1.2))
        ((x₀, x₀), s) :=
      continuousAt_fst.fst.prodMk (continuousAt_snd.smul
        (ContinuousAt.comp (g := fun q : E × E => Φ q.1 q.2)
          (f := fun z : (E × E) × ℝ => z.1) hΦc continuousAt_fst))
    have hval : (fun z : (E × E) × ℝ => (z.1.1, z.2 • Φ z.1.1 z.1.2)) ((x₀, x₀), s) =
        (x₀, 0) := by simp [hΦ0]
    have hcomp := ContinuousAt.comp_of_eq hEc hinner hval
    have hx : (fun z : (E × E) × ℝ => S.expRead e z.1.1 (z.2 • Φ z.1.1 z.1.2)) ((x₀, x₀), s) =
        x₀ := by simp [hΦ0, hE0]
    exact hcomp.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
      show (fun z : (E × E) × ℝ => S.expRead e z.1.1 (z.2 • Φ z.1.1 z.1.2)) ((x₀, x₀), s) ∈ _
      rw [hx]; exact hx₀))
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (q : E × E) (s : ℝ) => S.expRead e q.1 (s • Φ q.1 q.2) ∈ Metric.ball x₀ r) hP
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r δ, lt_min hr hδ, min_le_left _ _, fun x hx y hy s hs => hball (y := (x, y)) ?_ s hs⟩
  rw [Prod.dist_eq]
  exact max_lt (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _))

/-! ### The actual radial curve between points of `R` -/

theorem radial_basic (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    S.radialC e Φ x y s ∈ e.source ∧ ContinuousAt (S.radialC e Φ x y) s ∧
      ContDiffAt ℝ 1 (fun r => e (S.radialC e Φ x y r)) s ∧
      e (S.radialC e Φ x y s) = S.expRead e (e x) (s • logVec e Φ x y) ∧
      s ∈ S.domC e 0 (e x, logVec e Φ x y) := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  have hJ : s ∈ Ioo (-κ) (1 + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdom := (hD.2.1 (e x) hxρ _ hw).1 s hJ
  have hcont : ContinuousOn (fun r : ℝ => S.expCurve e (e x) (logVec e Φ x y) r)
      (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.2.1.comp (continuousOn_id.prodMk (continuousOn_const
      (c := (e x, logVec e Φ x y)))) (fun r hr => ⟨hr, hxρ, hw⟩)
    simpa [Function.comp_def] using this
  have hc : ContDiffOn ℝ 1 (fun r : ℝ => (e (S.expCurve e (e x) (logVec e Φ x y) r),
      deriv (fun τ => e (S.expCurve e (e x) (logVec e Φ x y) τ)) r)) (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.1.comp (contDiffOn_id.prodMk (contDiffOn_const
      (c := (e x, logVec e Φ x y)))) (fun r hr => ⟨hr, hxρ, hw⟩)
    simpa [Function.comp_def] using this
  exact ⟨hdom.2, hcont.continuousAt (isOpen_Ioo.mem_nhds hJ),
    hc.fst.contDiffAt (isOpen_Ioo.mem_nhds hJ), (radial_read hR hxρ hw hs).2, hdom.1⟩

/-- The actual metric velocity norm of the radial curve is `Q_x(y)` on `[0,1]`. -/
theorem radial_gA (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    S.gA (S.radialC e Φ x y) (vel (S.radialC e Φ x y)) (vel (S.radialC e Φ x y)) s =
      S.logQ e he Φ x y := by
  obtain ⟨hsrc, hcont, hcd, -, -⟩ := radial_basic hD hκ hL hR hx hy hs
  rw [S.gA_vel_chart (curveDiffAt_of_c1 he hsrc hcont hcd) he hsrc]
  exact radial_norm hD hL hR hG (ball_r_sub hL hx.2) (log_mem hL hx.2 hy.2) hs

theorem radial_properTime (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) :
    S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y := by
  unfold properTimeC2
  rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (-(S.logQ e he Φ x y)))
    (fun s hs => ?_)]
  · simp [logRho]
  · rw [uIcc_of_le zero_le_one] at hs
    simp only
    rw [radial_gA hD hκ hL hR hG hx hy hs]

theorem radial_ends (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) :
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  refine ⟨?_, ?_⟩
  · show S.expCurve e (e x) (logVec e Φ x y) 0 = x
    rw [(hD.2.1 (e x) hxρ _ hw).2.2.1, e.left_inv hx.1]
  · show S.expPoint e (e x) (Φ (e x) (e y)) = y
    rw [(hL.2.2.2.1 (e x) hx.2 (e y) hy.2).2.2, e.left_inv hy.1]

theorem radial_piece_aux (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hc : S.coneC e he (e x) (logVec e Φ x y)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (S.radialC e Φ x y) s ∧
      ContDiffAt ℝ 1 (fun r => chartAt E (S.radialC e Φ x y s) (S.radialC e Φ x y r)) s ∧
      vel (E := E) (S.radialC e Φ x y) s ≠ 0 ∧
      S.IsFutureVecC2 (S.radialC e Φ x y s) (vel (S.radialC e Φ x y) s) := by
  obtain ⟨hsrc, hcont, hcd, -, -⟩ := radial_basic hD hκ hL hR hx hy hs
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  have hdiff := curveDiffAt_of_c1 he hsrc hcont hcd
  have hder := deriv_chart hdiff he hsrc
  have hcone := radial_cone_all hD hκ hL hR hG hxρ hw hc s hs
  have hv0 : vel (E := E) (S.radialC e Φ x y) s ≠ 0 := by
    intro h0
    apply hcone.1
    show deriv (fun r => e (S.radialC e Φ x y r)) s = 0
    rw [hder]; simp [rep, h0]
  refine ⟨hcont, contDiffAt_pref_of_chart hcont he hsrc hcd, hv0, ?_⟩
  have hgA : S.gA (S.radialC e Φ x y) (vel (S.radialC e Φ x y))
      (vel (S.radialC e Φ x y)) s ≤ 0 := by
    rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hc.2.1
  refine (S.isFutureVecC2_iff_chart hgA hv0 he hsrc).2 ?_
  have ht := coneC_time_neg (radial_target hD hκ hxρ hw hs) hcone
  have : deriv (fun r => e (S.radialC e Φ x y r)) s = rep e (S.radialC e Φ x y)
      (vel (S.radialC e Φ x y)) s := hder
  change (S.metric e he).g (e (S.radialC e Φ x y s))
    (S.timeField e he (e (S.radialC e Φ x y s)))
    (deriv (fun r => e (S.radialC e Φ x y r)) s) < 0 at ht
  rw [this] at ht
  exact ht

theorem radial_ccPiece (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hc : S.coneC e he (e x) (logVec e Φ x y)) : S.CCPiece (S.radialC e Φ x y) 0 1 := by
  refine ⟨zero_lt_one, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := radial_piece_aux hD hκ hL hR hG hx hy hc hs
  refine ⟨h1, h2, h3, ?_, h4⟩
  rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hc.2.1

theorem radial_tlPiece (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hT : S.coneT e he (e x) (logVec e Φ x y)) : S.TLPiece (S.radialC e Φ x y) 0 1 := by
  refine ⟨zero_lt_one, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := radial_piece_aux hD hκ hL hR hG hx hy hT.coneC hs
  refine ⟨h1, h2, ?_, h4⟩
  rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hT.1

theorem radial_zero_log (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hw0 : logVec e Φ x y = 0) :
    x = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s = x := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hexy : e x = e y := by
    have := log_exp hL hx.2 hy.2
    rw [show Φ (e x) (e y) = 0 from hw0, expRead_zero hZ hxρ] at this
    exact this
  refine ⟨e.injOn hx.1 hy.1 hexy, fun s hs => ?_⟩
  obtain ⟨hsrc, -, -, hread, -⟩ := radial_basic hD hκ hL hR hx hy hs
  rw [hw0, smul_zero, expRead_zero hZ hxρ] at hread
  exact e.injOn hsrc hx.1 hread

theorem logRel0_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRel0 e he Φ x x := by
  show S.coneC0 e he (e x) (Φ (e x) (e x))
  rw [log_self hL hx.2]; exact coneC0_zero _

theorem logRho_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRho e he Φ x x = 0 := by
  simp only [logRho, logQ, logVec_apply, log_self hL hx.2, map_zero, neg_zero, Real.sqrt_zero]

/-! ### All blocks on the same data -/

theorem localComparisonAt_exists (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source) :
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ := by
  obtain ⟨ρ, κ, r, Φ, hρ, hκ, hD, hZ, hL, hR, hG⟩ := uniformLocalExp S e he p hp
  obtain ⟨δ, hδ, hT0⟩ := exists_T0_ball (he := he) hD hρ
  have hr : 0 < r := hL.1
  set ro := min r δ with hro_def
  have hro : 0 < ro := lt_min hr hδ
  have hLo : ExpLogProps S e (e p) ρ ro Φ := expLogProps_mono hL hro (min_le_left _ _)
  have hT₀ : ∀ y ∈ Metric.ball (e p) ro, S.coneT e he y (S.timeField e he (e p)) :=
    fun y hy => hT0 y (Metric.ball_subset_ball (min_le_right _ _) hy)
  obtain ⟨ri, hri, hriro, hin⟩ := exists_inner hD hZ hLo
  have hUR : chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro := fun z hz =>
    ⟨hz.1, Metric.ball_subset_ball hriro hz.2⟩
  have hradR : ∀ x ∈ chartBallSet e (e p) ri, ∀ y ∈ chartBallSet e (e p) ri,
      ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s ∈ chartBallSet e (e p) ro := by
    intro x hx y hy s hs
    obtain ⟨hsrc, -, -, hread, -⟩ := radial_basic hD hκ hLo hR (hUR hx) (hUR hy) hs
    refine ⟨hsrc, ?_⟩
    show e (S.radialC e Φ x y s) ∈ Metric.ball (e p) ro
    rw [hread]; exact hin _ hx.2 _ hy.2 s hs
  have hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ := by
    refine ⟨hρ, hκ, hri, hriro, hLo.2.1, hD, hZ, hLo, hR, hG,
      e.isOpen_inter_preimage Metric.isOpen_ball, e.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨hp, Metric.mem_ball_self hri⟩, hUR, hT₀, fun x hx y hy => ?_⟩
    obtain ⟨h0, h1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    exact ⟨log_mem hLo (hUR hx).2 (hUR hy).2, h0, h1, fun s hs =>
      ⟨(radial_basic hD hκ hLo hR (hUR hx) (hUR hy) hs).2.2.2.2, hradR x hx y hy s hs⟩⟩
  have hsc : SinglePieceCausalProps S e he (e p) ro Φ := by
    intro x hx η a b hab hη h0
    have hηt : ∀ t ∈ Icc a b, e (e.symm (η t)) = η t := fun t ht =>
      e.right_inv (hD.1 (ball_r_sub hLo (hη t ht).1))
    obtain ⟨h1, h2, h3⟩ := piece_causal hD hκ hZ hLo hR hG hT₀ hx.2 hab
      (fun t ht => (hη t ht).2.1) (fun t ht => (hη t ht).1) (fun t ht => (hη t ht).2.2) h0
    refine ⟨h1, h2, ?_⟩
    simp only [logRho, logQ, logVec_apply, hηt b ⟨hab, le_rfl⟩, hηt a ⟨le_rfl, hab⟩]
    exact h3
  have hst : SinglePieceTimelikeProps S e he (e p) ro Φ := by
    intro x hx η a b hab hη h0
    have hηt : ∀ t ∈ Icc a b, e (e.symm (η t)) = η t := fun t ht =>
      e.right_inv (hD.1 (ball_r_sub hLo (hη t ht).1))
    obtain ⟨h1, h3⟩ := piece_timelike_log hD hκ hZ hLo hR hG hx.2 hab
      (fun t ht => (hη t ht).2.1) (fun t ht => (hη t ht).1) (fun t ht => (hη t ht).2.2) h0
    refine ⟨h1, ?_⟩
    simp only [logRho, logQ, logVec_apply, hηt b ⟨hab.le, le_rfl⟩, hηt a ⟨le_rfl, hab.le⟩]
    exact h3
  have hpc : PWCausalCompareProps S e he (e p) ro Φ := by
    intro x hx c a b hc hcR h0
    obtain ⟨h1, h2, h3⟩ := pw_compare hD hκ hZ hLo hR hG hT₀ hx hc hcR h0
    have hab : a ≤ b := (hc.lt (fun _ _ _ hσ => hσ.1)).le
    refine ⟨h1, h2, h3, fun hT => ?_⟩
    have hle : S.logQ e he Φ x (c b) ≤ S.logQ e he Φ x (c a) :=
      h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    exact coneT_of_c0 (hD.1 (ball_r_sub hLo hx.2)) (h1 b ⟨hab, le_rfl⟩)
      (lt_of_le_of_lt hle hT.1)
  have hpt : PWTimelikeCompareProps S e he (e p) ro Φ := by
    intro x hx c a b hc hcR h0
    exact ⟨pw_compare_timelike hD hκ hZ hLo hR hG hx hc hcR h0,
      (pw_compare hD hκ hZ hLo hR hG hT₀ hx (pw_timelike_causal hc) hcR h0).2.2⟩
  have hconn : LocalConnectProps S e he (e p) ro ri Φ := by
    intro x hx y hy
    obtain ⟨hend0, hend1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    refine ⟨⟨fun hT => ?_, fun hC => ?_⟩, ⟨fun h0 => ?_, fun hC => ?_⟩⟩
    · exact ⟨S.radialC e Φ x y, 0, 1,
        PWC2.piece _ (radial_tlPiece hD hκ hLo hR hG (hUR hx) (hUR hy) hT) (fun _ _ => rfl),
        hend0, hend1, hradR x hx y hy⟩
    · obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := hC
      have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
      have h0 : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
      have := pw_compare_timelike hD hκ hZ hLo hR hG (hUR hx) hc hcR h0 b ⟨hab, le_rfl⟩
      rwa [hcb] at this
    · by_cases hw0 : logVec e Φ x y = 0
      · exact Or.inl (radial_zero_log hD hκ hZ hLo hR (hUR hx) (hUR hy) hw0).1
      · exact Or.inr ⟨S.radialC e Φ x y, 0, 1,
          PWC2.piece _ (radial_ccPiece hD hκ hLo hR hG (hUR hx) (hUR hy) ⟨hw0, h0⟩)
            (fun _ _ => rfl), hend0, hend1, hradR x hx y hy⟩
    · rcases hC with hxy | ⟨c, a, b, hc, hca, hcb, hcR⟩
      · subst hxy; exact logRel0_self hLo (hUR hx)
      · have hab : a ≤ b := (hc.lt (fun _ _ _ hσ => hσ.1)).le
        have h0 : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
        have := (pw_compare hD hκ hZ hLo hR hG hT₀ (hUR hx) hc hcR h0).1 b ⟨hab, le_rfl⟩
        rwa [hcb] at this
  have hrmax : RadialMaxProps S e he (e p) ro ri Φ := by
    intro x hx y hy h0
    obtain ⟨hend0, hend1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    refine ⟨hend0, hend1, hradR x hx y hy,
      radial_properTime hD hκ hLo hR hG (hUR hx) (hUR hy),
      fun hw0 => radial_ccPiece hD hκ hLo hR hG (hUR hx) (hUR hy) ⟨hw0, h0⟩,
      fun hT => radial_tlPiece hD hκ hLo hR hG (hUR hx) (hUR hy) hT, fun hw0 => ?_, ?_⟩
    · obtain ⟨hxy, hconst⟩ := radial_zero_log hD hκ hZ hLo hR (hUR hx) (hUR hy) hw0
      refine ⟨hxy, hconst, ?_⟩
      rw [radial_properTime hD hκ hLo hR hG (hUR hx) (hUR hy)]
      simp only [logRho, logQ, hw0, map_zero, neg_zero, Real.sqrt_zero]
    · intro c a b hc hcR hca hcb
      have h0' : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
      have := (pw_compare hD hκ hZ hLo hR hG hT₀ (hUR hx) hc hcR h0').2.2
      rw [hca, hcb, logRho_self hLo (hUR hx), sub_zero] at this
      exact this
  exact ⟨ρ, κ, ro, ri, Φ, hdata, radialVelocityProps hD hκ hL hR hG, qDerivProps hD hLo hG,
    hsc, hst, hpc, hpt, hconn, hrmax⟩

/-- §4 root. -/
theorem localCausalData (S : LorentzSpacetimeC2 E X) : LocalCausalData S := by
  intro e he p hp
  obtain ⟨ρ, κ, ro, ri, Φ, h⟩ := localComparisonAt_exists S e he hp
  exact ⟨ρ, κ, ro, ri, Φ, h.1⟩

/-- §5 root. -/
theorem localPieceComparison (S : LorentzSpacetimeC2 E X) : LocalPieceComparison S := by
  intro e he p hp
  obtain ⟨ρ, κ, ro, ri, Φ, h⟩ := localComparisonAt_exists S e he hp
  exact ⟨ρ, κ, ro, ri, Φ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- §3 root. -/
theorem pwProperTime (S : LorentzSpacetimeC2 E X) : PWProperTime S := pwProperTimeProps S

/-- §6 root. -/
theorem localPWComparison (S : LorentzSpacetimeC2 E X) : LocalPWComparison S := by
  intro e he p hp
  obtain ⟨ρ, κ, ro, ri, Φ, h⟩ := localComparisonAt_exists S e he hp
  exact ⟨ρ, κ, ro, ri, Φ, h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **Main root** (§4–§6). -/
theorem localCausalComparison (S : LorentzSpacetimeC2 E X) : LocalCausalComparison S :=
  fun e he _ hp => localComparisonAt_exists S e he hp

end LorentzSpacetimeC2

end SingularityLab.Geometry
