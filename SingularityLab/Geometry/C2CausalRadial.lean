import SingularityLab.Geometry.C2CausalCone

/-!
# SG-27 M1b: the actual radial velocity and `Q′ = 2 g(η′, P)` from the SG-26 blocks

All statements take the SG-26 blocks of one actual `Exp` (`ExpDomainProps`, `ExpZeroProps`,
`ExpLogProps`, `ExpRadialProps`, `ExpGaussProps`) as hypotheses; no smooth normal data is used.

* `log_exp`, `log_mem`, `log_self`, `hasDerivAt_log`: the same `C¹` log reads back the actual
  endpoint, and `η′ = D_v expRead(x, w) w′` for `w(t) = Φ(x, η t)`.
* `hasDerivAt_logQ`: `Q′ = 2 g(η′, P)` with `P = D_v expRead(x,w) w` (Gauss of the same `Exp`).
* `radial_hasDerivAt`, `radial_norm`, `radial_ne_zero`, `radial_cone_all`: along the same actual
  geodesic `expCurve e x w`, the actual `e`-velocity on `[0,1]` is `D_v expRead(x, s w) w`
  (`w` at `0`), keeps the norm `g_x(w,w)` (Gauss), is nonzero for `w ≠ 0` (invertible `D_v`), and
  keeps the future time orientation (continuity on `[0,1]` + intermediate values).
* `radialVelocityProps`: the SG-27 block `RadialVelocityProps`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

theorem log_exp (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : S.expRead e x (Φ x y) = y :=
  (hL.2.2.2.1 x hx y hy).2.1

theorem log_mem (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : Φ x y ∈ Metric.ball (0 : E) ρ :=
  (hL.2.2.2.1 x hx y hy).1

theorem log_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r) :
    Φ x x = 0 :=
  hL.2.2.2.2.2.1 x hx

theorem ball_r_sub (hL : ExpLogProps S e x₀ ρ r Φ) : Metric.ball x₀ r ⊆ Metric.ball x₀ ρ :=
  Metric.ball_subset_ball hL.2.1

theorem hasFDerivAt_expRead (hL : ExpLogProps S e x₀ ρ r Φ) {x v : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hv : v ∈ Metric.ball (0 : E) ρ) :
    HasFDerivAt (S.expRead e x) (fderiv ℝ (S.expRead e x) v) v :=
  ((hL.2.2.1 x hx).2 v hv).1

theorem fderiv_expRead_injective (hL : ExpLogProps S e x₀ ρ r Φ) {x v : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hv : v ∈ Metric.ball (0 : E) ρ) :
    Function.Injective (fderiv ℝ (S.expRead e x) v) := by
  obtain ⟨L, hL'⟩ := ((hL.2.2.1 x hx).2 v hv).2
  rw [← hL']; exact L.injective

theorem contDiffAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x, y) :=
  hL.2.2.2.2.1.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hx, hy⟩)

/-- `η′ = D_v expRead(x, w) w′` for `w(t) = Φ(x, η t)`. -/
theorem hasDerivAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    ∃ w' : E, HasDerivAt (fun s => Φ x (η s)) w' t ∧
      deriv η t = fderiv ℝ (S.expRead e x) (Φ x (η t)) w' := by
  have hΦ := (contDiffAt_log hL hx hηt).differentiableAt (by norm_num)
  have hw := hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd.hasDerivAt)
  refine ⟨_, hw, ?_⟩
  have hc := (hasFDerivAt_expRead hL (ball_r_sub hL hx) (log_mem hL hx hηt)).comp_hasDerivAt t hw
  have hev : (fun s => S.expRead e x (Φ x (η s))) =ᶠ[𝓝 t] η := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hηt)] with s hs
    exact log_exp hL hx hs
  exact (hc.congr_of_eventuallyEq hev.symm).deriv

/-- The Gauss identity of the same actual `Exp`. -/
theorem gauss_of (hG : ExpGaussProps S e he x₀ ρ κ) {x v : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hv : v ∈ Metric.ball (0 : E) ρ) (u : E) :
    (S.metric e he).g (S.expRead e x v) (fderiv ℝ (S.expRead e x) v u)
      (fderiv ℝ (S.expRead e x) v v) = (S.metric e he).g x u v :=
  (hG x hx v hv u).2.2.2.2.2.2.2

/-- **`Q′ = 2 g(η′, P)`** (same `C¹` log and Gauss). -/
theorem hasDerivAt_logQ (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s)))
      (2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t := by
  obtain ⟨w', hw, hdη⟩ := hasDerivAt_log hL hx hηt hd
  have hQ := ((hasDerivAt_const t ((S.metric e he).g x)).clm_apply hw).clm_apply hw
  simp only [zero_apply, zero_add] at hQ
  have hxt : x ∈ e.target := hD.1 (ball_r_sub hL hx)
  have hg := gauss_of hG (ball_r_sub hL hx) (log_mem hL hx hηt) w'
  rw [log_exp hL hx hηt, ← hdη] at hg
  rw [hg]
  exact hQ.congr_deriv (by rw [(isLorentzian_target (S := S) (he := he) hxt).symm w' (Φ x (η t))]; ring)

/-- The SG-27 block `QDerivProps`. -/
theorem qDerivProps (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hG : ExpGaussProps S e he x₀ ρ κ) : QDerivProps S e he x₀ r Φ :=
  fun _ hx _ _ hηt hd => hasDerivAt_logQ hD hL hG hx hηt hd

/-! ### The actual radial velocity -/

/-- The actual `e`-velocity of the radial geodesic at `s ∈ (0,1]`. -/
theorem radial_hasDerivAt (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    {x w : E} (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun r => e (S.expCurve e x w r)) (fderiv ℝ (S.expRead e x) (s • w) w) s := by
  obtain ⟨hIcc, -, -, h1⟩ := hR x hx w hw
  rcases eq_or_lt_of_le hs.2 with h | h
  · subst h; simpa using h1
  have hsw : s • w ∈ Metric.ball (0 : E) ρ := (hIcc s ⟨hs.1.le, h.le⟩).1
  have hf : HasDerivAt (fun r : ℝ => S.expRead e x (r • w)) (fderiv ℝ (S.expRead e x) (s • w) w) s := by
    have := (hasFDerivAt_expRead hL hx hsw).comp_hasDerivAt s ((hasDerivAt_id s).smul_const w)
    simpa [Function.comp_def] using this
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 h] with r hr
  exact (hIcc r ⟨hr.1.le, hr.2.le⟩).2.2

/-- The actual `e`-reading and velocity of the radial geodesic at `0`. -/
theorem radial_zero (hD : ExpDomainProps S e x₀ ρ κ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) :
    e (S.expCurve e x w 0) = x ∧ deriv (fun r => e (S.expCurve e x w r)) 0 = w :=
  ⟨(hD.2.1 x hx w hw).2.2.2.1, (hD.2.1 x hx w hw).2.2.2.2.1⟩

theorem radial_read (hR : ExpRadialProps S e x₀ ρ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • w ∈ Metric.ball (0 : E) ρ ∧ e (S.expCurve e x w s) = S.expRead e x (s • w) :=
  ⟨(hR x hx w hw).1 s hs |>.1, (hR x hx w hw).1 s hs |>.2.2⟩

/-- **Norm conservation** along the same actual radial geodesic on `[0,1]` (Gauss). -/
theorem radial_norm (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.metric e he).g (e (S.expCurve e x w s)) (deriv (fun r => e (S.expCurve e x w r)) s)
      (deriv (fun r => e (S.expCurve e x w r)) s) = (S.metric e he).g x w w := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; rw [(radial_zero hD hx hw).1, (radial_zero hD hx hw).2]
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨h, hs.2⟩
  rw [(radial_hasDerivAt hL hR hx hw hs').deriv, (radial_read hR hx hw hs).2]
  have hsw := (radial_read hR hx hw hs).1
  have hg := gauss_of hG hx hsw w
  simp only [map_smul, smul_eq_mul] at hg
  exact mul_left_cancel₀ h.ne' hg

theorem radial_ne_zero (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) (hw0 : w ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (fun r => e (S.expCurve e x w r)) s ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; rw [(radial_zero hD hx hw).2]; exact hw0
  rw [(radial_hasDerivAt hL hR hx hw ⟨h, hs.2⟩).deriv]
  intro h0
  exact hw0 (fderiv_expRead_injective hL hx (radial_read hR hx hw hs).1
    (h0.trans (map_zero _).symm))

/-- Continuity of the actual radial reading and velocity on `[0,1]`. -/
theorem radial_continuous (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun r => e (S.expCurve e x w r)) s ∧
      ContinuousAt (deriv (fun r => e (S.expCurve e x w r))) s := by
  have hJ : s ∈ Ioo (-κ) (1 + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContDiffOn ℝ 1 (fun r : ℝ => (e (S.expCurve e x w r),
      deriv (fun τ => e (S.expCurve e x w τ)) r)) (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.1.comp (contDiffOn_id.prodMk (contDiffOn_const (c := (x, w))))
      (fun r hr => ⟨hr, hx, hw⟩)
    simpa [Function.comp_def] using this
  have hca := (hc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hJ))
  exact ⟨hca.fst, hca.snd⟩

theorem radial_target (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : e (S.expCurve e x w s) ∈ e.target :=
  e.map_source ((hD.2.1 x hx w hw).1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

/-- **Future orientation along the radial geodesic**: a nonzero future causal initial velocity
stays nonzero future causal on `[0,1]`. -/
theorem radial_cone_all (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) (hc : S.coneC e he x w) :
    ∀ s ∈ Icc (0 : ℝ) 1, S.coneC e he (e (S.expCurve e x w s))
      (deriv (fun r => e (S.expCurve e x w r)) s) := by
  set c : ℝ → E := fun r => e (S.expCurve e x w r) with hc_def
  set φ : ℝ → ℝ := fun s => (S.metric e he).g (c s) (S.timeField e he (c s)) (deriv c s)
  have hxt : x ∈ e.target := hD.1 hx
  have hφc : ContinuousOn φ (Icc 0 1) := fun s hs => by
    obtain ⟨h1, h2⟩ := radial_continuous hD hκ hx hw hs
    have hcU : c s ∈ (S.metric e he).U := by rw [S.domain]; exact radial_target hD hκ hx hw hs
    have hg : ContinuousAt (fun s => (S.metric e he).g (c s)) s :=
      ContinuousAt.comp (g := (S.metric e he).g) (f := c)
        (((S.metric e he).c2.continuousOn.continuousAt
          ((S.metric e he).isOpen_U.mem_nhds hcU))) h1
    have hT : ContinuousAt (fun s => S.timeField e he (c s)) s :=
      ContinuousAt.comp (g := S.timeField e he) (f := c)
        ((S.timeField_cont e he).continuousAt
          (e.open_target.mem_nhds (radial_target hD hκ hx hw hs))) h1
    exact ((hg.clm_apply hT).clm_apply h2).continuousWithinAt
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, (S.metric e he).g (c s) (deriv c s) (deriv c s) ≤ 0 :=
    fun s hs => by rw [radial_norm hD hL hR hG hx hw hs]; exact hc.2.1
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0 := fun s hs =>
    radial_ne_zero hD hL hR hx hw hc.1 hs
  have hφne : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≠ 0 := fun s hs =>
    SG27Cone.T_ne_of_causal (isLorentzian_target (radial_target hD hκ hx hw hs))
      (timeField_neg_target (radial_target hD hκ hx hw hs)) (hnorm s hs) (hne s hs)
  have hφ0 : φ 0 < 0 := by
    simp only [φ, hc_def, (radial_zero hD hx hw).1, (radial_zero hD hx hw).2]
    exact coneC_time_neg hxt hc
  intro s hs
  refine ⟨hne s hs, hnorm s hs, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s', hs', hφs'⟩ := intermediate_value_Icc hs.1 (hφc.mono (Icc_subset_Icc le_rfl hs.2))
    ⟨hφ0.le, hcon.le⟩
  exact hφne s' ⟨hs'.1, hs'.2.trans hs.2⟩ hφs'

/-- The SG-27 block `RadialVelocityProps`. -/
theorem radialVelocityProps (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) : RadialVelocityProps S e he x₀ ρ := by
  intro x hx w hw
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hder := (hR x hx w hw).2.2.2
  have hP : deriv (fun r => e (S.expCurve e x w r)) 1 = fderiv ℝ (S.expRead e x) w w := hder.deriv
  have hread : e (S.expCurve e x w 1) = S.expRead e x w := rfl
  refine ⟨hder, fun s hs => ⟨radial_norm hD hL hR hG hx hw hs,
    fun hw0 => radial_ne_zero hD hL hR hx hw hw0 hs⟩, ?_, ?_, ?_, ?_⟩
  · have := radial_norm hD hL hR hG hx hw h1; rwa [hP, hread] at this
  · intro hc0
    by_cases hw0 : w = 0
    · subst hw0; simp [coneC0]
    have := radial_cone_all hD hκ hL hR hG hx hw ⟨hw0, hc0⟩ 1 h1
    rw [hP, hread] at this; exact this.2
  · intro hc
    have := radial_cone_all hD hκ hL hR hG hx hw hc 1 h1
    rwa [hP, hread] at this
  · intro hT
    have := radial_cone_all hD hκ hL hR hG hx hw hT.coneC 1 h1
    rw [hP, hread] at this
    have hn := radial_norm hD hL hR hG hx hw h1
    rw [hP, hread] at hn
    have hyt : S.expRead e x w ∈ e.target := by
      have := radial_target hD hκ hx hw h1; rwa [hread] at this
    exact coneT_of_c0 hyt this.2 (by rw [hn]; exact hT.1)

end LorentzSpacetimeC2

end SingularityLab.Geometry
