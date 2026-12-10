import SingularityLab.Geometry.LocalNormal

/-!
# SG-03 A5: local causal comparison in a uniform normal neighbourhood

Lorentzian cone algebra (`IsLorentzian`): products of future causal vectors, sums, the parallel
case of a vanishing product, reverse Cauchy–Schwarz.

In a chart `e` with uniform normal data `D` at `x₀` (`W = B(x₀, r)`), for a base point `x ∈ W`
and a curve `η` in `W`, write `w(t) = Φ(x, η t)` and `Q(t) = g_x(w, w)`:

* `radial_future`: the radial velocity `P = D exp_x(w) w` at `exp_x w` has the causal type and time
  orientation of `w`, and `g(P,P) = g_x(w,w)`;
* `hasDerivAt_Q`: `Q' = 2 g(η', P)` (Gauss lemma);
* `local_timelike_piece`: along a future timelike `C¹` piece starting with `w` in the closed future
  cone, `w(t)` is future timelike for `t > a`, and `√(-Q)` grows at least by the proper time.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Cone algebra -/

namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT

theorem T_ne_of_causal {v : E} (hv : b v v ≤ 0) (hv0 : v ≠ 0) : b T v ≠ 0 := fun h => by
  have := hb.pos_of_perp_timelike hT h hv0; linarith

theorem inner_neg_of_timelike {u v : E} (hu : b u u < 0) (hTu : b T u < 0) (hv : b v v ≤ 0)
    (hv0 : v ≠ 0) (hTv : b T v < 0) : b u v < 0 :=
  cone_same hb hT hu hTu hv hv0 hTv

theorem inner_nonpos_of_causal {u v : E} (hu : b u u ≤ 0) (hTu : b T u ≤ 0) (hv : b v v ≤ 0)
    (hTv : b T v ≤ 0) : b u v ≤ 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hTv' : b T v < 0 := lt_of_le_of_ne hTv (hb.T_ne_of_causal hT hv hv0)
  -- `u + ε T` is future timelike for `ε > 0`
  have hlim : ∀ ε : ℝ, 0 < ε → b (u + ε • T) v < 0 := by
    intro ε hε
    have hsym : b T u = b u T := hb.symm T u
    have h1 : b (u + ε • T) (u + ε • T) < 0 := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [← hsym]; nlinarith [mul_pos hε hε]
    have h2 : b T (u + ε • T) < 0 := by
      simp only [map_add, map_smul, smul_eq_mul]; nlinarith
    exact hb.inner_neg_of_timelike hT h1 h2 hv hv0 hTv'
  by_contra hcon
  push Not at hcon
  have hc : Continuous fun ε : ℝ => b (u + ε • T) v := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < b (u + ε • T) v := by
    exact (hc.continuousAt (x := 0)).eventually (lt_mem_nhds (by simpa using hcon))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have := hball (y := δ / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
  linarith [hlim (δ / 2) (by linarith)]

theorem parallel_of_inner_zero {u v : E} (hu : b u u ≤ 0) (hu0 : u ≠ 0) (hTu : b T u < 0)
    (hv : b v v ≤ 0) (hv0 : v ≠ 0) (hTv : b T v < 0) (h : b u v = 0) :
    b u u = 0 ∧ b v v = 0 ∧ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hu' : b u u = 0 := by
    by_contra hne
    have := hb.inner_neg_of_timelike hT (lt_of_le_of_ne hu hne) hTu hv hv0 hTv; linarith
  have hv' : b v v = 0 := by
    by_contra hne
    have := hb.inner_neg_of_timelike hT (lt_of_le_of_ne hv hne) hTv hu hu0 hTu
    rw [hb.symm] at this; linarith
  obtain ⟨c, hc⟩ := hb.eq_smul_of_perp_null hu' hu0 h hv'
  refine ⟨hu', hv', c, ?_, hc⟩
  rcases lt_trichotomy c 0 with h' | h' | h'
  · have : b T v = c * b T u := by rw [hc, map_smul, smul_eq_mul]
    nlinarith
  · rw [h', zero_smul] at hc; exact absurd hc hv0
  · exact h'

/-- **Reverse Cauchy–Schwarz** for a timelike vector. -/
theorem reverse_cs {P v : E} (hP : b P P < 0) : b P P * b v v ≤ b P v ^ 2 := by
  have hP0 : b P P ≠ 0 := hP.ne
  set a := b P v / b P P
  set n := v - a • P
  have hPn : b P n = 0 := by
    simp only [n, map_sub, map_smul, smul_eq_mul, a]; field_simp; ring
  have hnn : 0 ≤ b n n := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact (hb.pos_of_perp_timelike hP hPn hn0).le
  have hv : v = a • P + n := by simp [n]
  have hvv : b v v = a ^ 2 * b P P + b n n := by
    rw [hv]
    have hnP : b n P = 0 := by rw [hb.symm]; exact hPn
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPn, hnP]; ring
  have hPv : b P v = a * b P P := by simp only [a]; field_simp
  rw [hvv, hPv]
  nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hP.le, hnn⟩)]

theorem reverse_cs_strict {P v : E} (hP : b P P < 0) (hnp : ∀ c : ℝ, v ≠ c • P) :
    b P P * b v v < b P v ^ 2 := by
  have hP0 : b P P ≠ 0 := hP.ne
  set a := b P v / b P P
  set n := v - a • P
  have hPn : b P n = 0 := by
    simp only [n, map_sub, map_smul, smul_eq_mul, a]; field_simp; ring
  have hn0 : n ≠ 0 := fun h => hnp a (by simpa [n, sub_eq_zero] using h)
  have hnn : 0 < b n n := hb.pos_of_perp_timelike hP hPn hn0
  have hv : v = a • P + n := by simp [n]
  have hvv : b v v = a ^ 2 * b P P + b n n := by
    rw [hv]
    have hnP : b n P = 0 := by rw [hb.symm]; exact hPn
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPn, hnP]; ring
  have hPv : b P v = a * b P P := by simp only [a]; field_simp
  rw [hvv, hPv]
  nlinarith [mul_neg_of_neg_of_pos hP hnn]

end IsLorentzian

/-! ### Derivatives along curves in a uniform normal neighbourhood -/

namespace LorentzMetric

variable {M : LorentzMetric E} {x₀ : E}

theorem UNData.ball_r_sub (D : M.UNData x₀) : Metric.ball x₀ D.r ⊆ Metric.ball x₀ D.ρ :=
  Metric.ball_subset_ball D.r_le

theorem UNData.flowDom_Φ (D : M.UNData x₀) {x y : E} (hx : x ∈ Metric.ball x₀ D.r)
    (hy : y ∈ Metric.ball x₀ D.r) : ((1 : ℝ), (x, D.Φ x y)) ∈ M.flowDom :=
  D.dom x (D.ball_r_sub hx) _ (D.Φ_mem x hx y hy)

theorem UNData.mem_U (D : M.UNData x₀) {x : E} (hx : x ∈ Metric.ball x₀ D.ρ) : x ∈ M.U :=
  (D.dom x hx 0 (Metric.mem_ball_self D.ρ_pos)).1

/-- `Φ x (expC x w) = w` on the uniform ball. -/
theorem UNData.Φ_exp (D : M.UNData x₀) {x w : E} (hx : x ∈ Metric.ball x₀ D.r)
    (hw : w ∈ Metric.ball (0 : E) D.ρ) (hy : M.expC x w ∈ Metric.ball x₀ D.r) :
    D.Φ x (M.expC x w) = w :=
  D.inj x (D.ball_r_sub hx) (D.Φ_mem x hx _ hy) hw (D.exp_Φ x hx _ hy)

theorem UNData.Φ_self (D : M.UNData x₀) {x : E} (hx : x ∈ Metric.ball x₀ D.r) : D.Φ x x = 0 := by
  have := D.Φ_exp hx (Metric.mem_ball_self D.ρ_pos) (by rwa [expC_zero (D.mem_U (D.ball_r_sub hx))])
  rwa [expC_zero (D.mem_U (D.ball_r_sub hx))] at this

theorem UNData.contDiffAt_Φ (D : M.UNData x₀) {x y : E} (hx : x ∈ Metric.ball x₀ D.r)
    (hy : y ∈ Metric.ball x₀ D.r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E × E => D.Φ q.1 q.2) (x, y) :=
  D.smooth.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hx, hy⟩)

/-- Derivative of `w(t) = Φ(x, η t)`, and `η' = D exp_x(w) w'`. -/
theorem UNData.hasDerivAt_Φ (D : M.UNData x₀) {x : E} (hx : x ∈ Metric.ball x₀ D.r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ D.r) (hd : DifferentiableAt ℝ η t) :
    ∃ w' : E, HasDerivAt (fun s => D.Φ x (η s)) w' t ∧
      deriv η t = fderiv ℝ (M.expC x) (D.Φ x (η t)) w' := by
  have hΦ := (D.contDiffAt_Φ hx hηt).differentiableAt (by simp)
  have hw := hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd.hasDerivAt)
  refine ⟨_, hw, ?_⟩
  have hfl := D.flowDom_Φ hx hηt
  have hc := (differentiableAt_expC_right hfl).hasFDerivAt.comp_hasDerivAt t hw
  have hev : (fun s => M.expC x (D.Φ x (η s))) =ᶠ[𝓝 t] η := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hηt)] with s hs
    exact D.exp_Φ x hx _ hs
  exact (hc.congr_of_eventuallyEq hev.symm).deriv

/-- **Derivative of the radial quadratic** `Q(t) = g_x(w,w)`: `Q' = 2 g(η', P)`. -/
theorem UNData.hasDerivAt_Q (D : M.UNData x₀) {x : E} (hx : x ∈ Metric.ball x₀ D.r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ D.r) (hd : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s => M.g x (D.Φ x (η s)) (D.Φ x (η s)))
      (2 * M.g (η t) (deriv η t) (fderiv ℝ (M.expC x) (D.Φ x (η t)) (D.Φ x (η t)))) t := by
  obtain ⟨w', hw, hdη⟩ := D.hasDerivAt_Φ hx hηt hd
  have hQ := ((hasDerivAt_const t (M.g x)).clm_apply hw).clm_apply hw
  simp only [zero_apply, zero_add] at hQ
  have hxU : x ∈ M.U := D.mem_U (D.ball_r_sub hx)
  have hg := gauss (D.flowDom_Φ hx hηt) w'
  rw [D.exp_Φ x hx _ hηt, ← hdη] at hg
  rw [hg]
  exact hQ.congr_deriv (by rw [M.symm hxU w' (D.Φ x (η t))]; ring)

end LorentzMetric

/-! ### Chart cones along curves -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- Closed future cone (including `0`) of the chart `e` at `y`. -/
def ChartCb (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u : E) : Prop :=
  (S.metric e he).g y u u ≤ 0 ∧ (S.metric e he).g y (S.timeField e he y) u ≤ 0

variable {S} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

theorem lorentz_target {y : E} (hy : y ∈ e.target) : IsLorentzian ((S.metric e he).g y) :=
  (S.metric e he).lorentz y (by rw [S.domain]; exact hy)

theorem timeField_neg {y : E} (hy : y ∈ e.target) :
    (S.metric e he).g y (S.timeField e he y) (S.timeField e he y) < 0 :=
  S.timeField_timelike e he y hy

theorem ChartT.cb {y u : E} (h : S.ChartT e he y u) : S.ChartCb e he y u := ⟨h.1.le, h.2.le⟩

theorem ChartC.cb {y u : E} (h : S.ChartC e he y u) : S.ChartCb e he y u := ⟨h.2.1, h.2.2.le⟩

theorem ChartT.chartC {y u : E} (h : S.ChartT e he y u) : S.ChartC e he y u :=
  ⟨by rintro rfl; simp [ChartT] at h, h.1.le, h.2⟩

theorem chartC_of_cb {y u : E} (hy : y ∈ e.target) (h : S.ChartCb e he y u) (hu : u ≠ 0) :
    S.ChartC e he y u :=
  ⟨hu, h.1, lt_of_le_of_ne h.2 ((lorentz_target hy).T_ne_of_causal (timeField_neg hy) h.1 hu)⟩

theorem chartT_of_cb {y u : E} (hy : y ∈ e.target) (h : S.ChartCb e he y u)
    (hlt : (S.metric e he).g y u u < 0) : S.ChartT e he y u := by
  have hu : u ≠ 0 := by rintro rfl; simp at hlt
  exact ⟨hlt, (chartC_of_cb hy h hu).2.2⟩

theorem chartT_smul {y u : E} {l : ℝ} (hl : 0 < l) (h : S.ChartT e he y u) :
    S.ChartT e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_pos hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hl h.2

theorem isClosed_chartCb (y : E) : IsClosed {u : E | S.ChartCb e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem isOpen_chartT_slice (y : E) : IsOpen {u : E | S.ChartT e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- **Radial velocity.**  The velocity `P = D exp_x(w) w` of the radial geodesic at `exp_x w` has
the causal type and time orientation of `w`, and `g(P,P) = g_x(w,w)`. -/
theorem radial_future {x w : E} (hfl : ((1 : ℝ), (x, w)) ∈ (S.metric e he).flowDom)
    (hc : S.ChartC e he x w) :
    S.ChartC e he ((S.metric e he).expC x w) (fderiv ℝ ((S.metric e he).expC x) w w) ∧
      (S.metric e he).g ((S.metric e he).expC x w) (fderiv ℝ ((S.metric e he).expC x) w w)
        (fderiv ℝ ((S.metric e he).expC x) w w) = (S.metric e he).g x w w := by
  set M := S.metric e he
  have hx : x ∈ M.U := hfl.1
  obtain ⟨h0, -, -, -, -⟩ := M.maxG_spec (z := (x, w)) hx
  have h1 : (1 : ℝ) ∈ (M.maxG (x, w)).2 := hfl.2
  set σ : ℝ → E := fun s => M.expC x (s • w)
  have hσ : M.IsGeodesic σ (M.maxG (x, w)).2 := LorentzMetric.radial_isGeodesic hx
  have hd : ∀ s ∈ (M.maxG (x, w)).2, deriv σ s = fderiv ℝ (M.expC x) (s • w) w := fun s hs =>
    (LorentzMetric.hasDerivAt_radial (LorentzMetric.expC_smul_of_mem hx hs).1).deriv
  have hd0 : deriv σ 0 = w := by rw [hd 0 h0, zero_smul, LorentzMetric.fderiv_expC_zero hx]
  have hd1 : deriv σ 1 = fderiv ℝ (M.expC x) w w := by rw [hd 1 h1, one_smul]
  have hσ1 : σ 1 = M.expC x w := by simp [σ]
  have hσ0 : σ 0 = x := by simp [σ, LorentzMetric.expC_zero hx]
  have hconst : ∀ s ∈ (M.maxG (x, w)).2, M.g (σ s) (deriv σ s) (deriv σ s) = M.g x w w :=
    fun s hs => by rw [hσ.g_velocity_const hs h0, hσ0, hd0]
  have hne : ∀ s ∈ (M.maxG (x, w)).2, deriv σ s ≠ 0 := fun s hs =>
    hσ.deriv_ne_zero h0 hs (by rw [hd0]; exact hc.1)
  have hUσ : ∀ s ∈ (M.maxG (x, w)).2, σ s ∈ e.target := fun s hs => by
    have := hσ.mem_U s hs; rwa [S.domain] at this
  -- time orientation along the radial geodesic
  set φ : ℝ → ℝ := fun s => M.g (σ s) (S.timeField e he (σ s)) (deriv σ s)
  have hsub : Icc (0 : ℝ) 1 ⊆ (M.maxG (x, w)).2 := hσ.isPreconnected.Icc_subset h0 h1
  have hφc : ContinuousOn φ (Icc 0 1) := fun s hs => by
    have hs' := hsub hs
    have hσc : ContinuousAt σ s := (hσ.hasDerivAt s hs').continuousAt
    have hg : ContinuousAt (fun s => M.g (σ s)) s :=
      ContinuousAt.comp (g := M.g) (f := σ) ((M.contDiffAt_g (hσ.mem_U s hs')).continuousAt) hσc
    have hT : ContinuousAt (fun s => S.timeField e he (σ s)) s :=
      ContinuousAt.comp (g := S.timeField e he) (f := σ)
        ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hUσ s hs'))) hσc
    have hD : ContinuousAt (deriv σ) s := (hσ.hasDerivAt_deriv s hs').continuousAt
    exact ((hg.clm_apply hT).clm_apply hD).continuousWithinAt
  have hφne : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≠ 0 := fun s hs =>
    (lorentz_target (hUσ s (hsub hs))).T_ne_of_causal (timeField_neg (hUσ s (hsub hs)))
      (by rw [hconst s (hsub hs)]; exact hc.2.1) (hne s (hsub hs))
  have hφ0 : φ 0 < 0 := by simp only [φ, hσ0, hd0]; exact hc.2.2
  have hφ1 : φ 1 < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (zero_le_one) hφc ⟨hφ0.le, hcon⟩
    exact hφne s hs hφs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hd1]; exact hne 1 h1
  · rw [← hσ1, ← hd1, hconst 1 h1]; exact hc.2.1
  · have : φ 1 = M.g (M.expC x w) (S.timeField e he (M.expC x w)) (fderiv ℝ (M.expC x) w w) := by
      simp only [φ, hσ1, hd1]
    rw [← this]; exact hφ1
  · rw [← hσ1, ← hd1, hconst 1 h1]

theorem radial_future_timelike {x w : E} (hfl : ((1 : ℝ), (x, w)) ∈ (S.metric e he).flowDom)
    (hc : S.ChartT e he x w) :
    S.ChartT e he ((S.metric e he).expC x w) (fderiv ℝ ((S.metric e he).expC x) w w) := by
  obtain ⟨h1, h2⟩ := radial_future hfl hc.chartC
  exact ⟨by rw [h2]; exact hc.1, h1.2.2⟩

/-! ### Timelike pieces from a base point -/

section piece

variable {x₀ : E} (D : (S.metric e he).UNData x₀)

/-- Proper-time integrand of a chart curve. -/
noncomputable def chartSpeed (η : ℝ → E) (t : ℝ) : ℝ :=
  Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t)))

/-- `ρ_x(y) = √(-g_x(Φ x y, Φ x y))`, the radial proper time. -/
noncomputable def radRho (x y : E) : ℝ :=
  Real.sqrt (-((S.metric e he).g x (D.Φ x y) (D.Φ x y)))

theorem continuousAt_chartSpeed {η : ℝ → E} {t : ℝ} (hη : ContDiffAt ℝ 1 η t)
    (ht : η t ∈ e.target) : ContinuousAt (chartSpeed (S := S) (he := he) η) t := by
  have hU : η t ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      ((S.metric e he).contDiffAt_g hU).continuousAt hη.continuousAt
  have hd := contDiffAt_one_continuousAt_deriv hη
  exact ((hg.clm_apply hd).clm_apply hd).neg.sqrt

theorem target_of_W {y : E} (hy : y ∈ Metric.ball x₀ D.r) : y ∈ e.target := by
  have := D.mem_U (D.ball_r_sub hy); rwa [S.domain] at this

/-- **Timelike piece from a base point.**  Let `x ∈ W` and let `η` be a future timelike `C¹` chart
curve in `W` on `[a,b]` whose radial vector `w(a) = Φ(x, η a)` is in the closed future cone.  Then
`w(t)` is future timelike for `t ∈ (a,b]`, and the radial proper time grows at least by the proper
time of `η`. -/
theorem local_timelike_piece {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {a b : ℝ}
    (hab : a < b) (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc a b, S.ChartT e he (η t) (deriv η t))
    (h0 : S.ChartCb e he x (D.Φ x (η a))) :
    (∀ t ∈ Ioc a b, S.ChartT e he x (D.Φ x (η t))) ∧
      ∫ t in a..b, chartSpeed (S := S) (he := he) η t ≤ radRho D x (η b) - radRho D x (η a) := by
  classical
  set w : ℝ → E := fun t => D.Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ ((S.metric e he).expC x) (w t) (w t)
  have hxt : x ∈ e.target := target_of_W D hx
  have hxU : x ∈ (S.metric e he).U := D.mem_U (D.ball_r_sub hx)
  have hbx : IsLorentzian ((S.metric e he).g x) := lorentz_target hxt
  have hTx : (S.metric e he).g x (S.timeField e he x) (S.timeField e he x) < 0 := timeField_neg hxt
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hwd : ∀ t ∈ Icc a b, ∃ w', HasDerivAt w w' t ∧
      deriv η t = fderiv ℝ ((S.metric e he).expC x) (w t) w' := fun t ht =>
    D.hasDerivAt_Φ hx (hW t ht) (hd t ht)
  have hwc : ∀ t ∈ Icc a b, ContinuousAt w t := fun t ht => by
    obtain ⟨w', h, -⟩ := hwd t ht; exact h.continuousAt
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t := fun t ht =>
    D.hasDerivAt_Q hx (hW t ht) (hd t ht)
  have hexp : ∀ t ∈ Icc a b, (S.metric e he).expC x (w t) = η t := fun t ht => D.exp_Φ x hx _ (hW t ht)
  have hfl : ∀ t ∈ Icc a b, ((1 : ℝ), (x, w t)) ∈ (S.metric e he).flowDom := fun t ht =>
    D.flowDom_Φ hx (hW t ht)
  -- `Q' < 0` wherever `w` is causal nonzero
  have hQneg : ∀ t ∈ Icc a b, S.ChartC e he x (w t) → 2 * (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by
    intro t ht hc
    obtain ⟨hP, -⟩ := radial_future (hfl t ht) hc
    rw [hexp t ht] at hP
    have hηt : η t ∈ e.target := target_of_W D (hW t ht)
    have := (lorentz_target hηt).inner_neg_of_timelike (timeField_neg hηt) (hcone t ht).1
      (hcone t ht).2 hP.2.1 hP.1 hP.2.2
    linarith
  -- Step 1: future timelike just after `a`
  have hstart : ∀ᶠ t in 𝓝[>] a, S.ChartT e he x (w t) := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    by_cases hw0 : w a = 0
    · obtain ⟨w', hw', hdη⟩ := hwd a ha
      rw [hw0, LorentzMetric.fderiv_expC_zero hxU] at hdη
      have hηa : η a = x := by rw [← hexp a ha, hw0, LorentzMetric.expC_zero hxU]
      have hw'T : S.ChartT e he x w' := by rw [← hdη, ← hηa]; exact hcone a ha
      have hsl := hw'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      filter_upwards [hsl.eventually ((isOpen_chartT_slice x).mem_nhds hw'T),
        self_mem_nhdsWithin] with t ht hta
      have hta' : 0 < t - a := sub_pos.2 hta
      have : w t = (t - a) • slope w a t := by
        rw [slope_def_module, smul_smul, mul_inv_cancel₀ hta'.ne', one_smul, hw0, sub_zero]
      rw [this]; exact chartT_smul hta' ht
    · have hca : S.ChartC e he x (w a) := chartC_of_cb hxt h0 hw0
      have hsl := (hQd a ha).tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      have hQa := hQneg a ha hca
      have hT : ∀ᶠ t in 𝓝 a, (S.metric e he).g x (S.timeField e he x) (w t) < 0 :=
        ((continuous_const.clm_apply continuous_id).continuousAt.comp (hwc a ha)).eventually
          (gt_mem_nhds hca.2.2)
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
  have hall : ∀ t ∈ Ioc a b, S.ChartT e he x (w t) := by
    by_contra hcon
    push Not at hcon
    set Bad := {t | t ∈ Ioc a b ∧ ¬ S.ChartT e he x (w t)}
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
    have hgood : ∀ t ∈ Ioo a ts, S.ChartT e he x (w t) := by
      intro t ht
      by_contra hnt
      exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans htsb⟩, hnt⟩) (not_le.2 ht.2)
    -- `Q` is antitone on `[t₁, ts]`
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
        exact (hQneg t htI (hgood t ⟨ht₁.1.trans ht.1, ht.2⟩).chartC).le
    have hQts : Q ts < 0 :=
      lt_of_le_of_lt (hanti ⟨le_rfl, ht₁.2.le⟩ ⟨ht₁.2.le, le_rfl⟩ ht₁.2.le) (hgood t₁ ht₁).1
    have hTts : (S.metric e he).g x (S.timeField e he x) (w ts) < 0 := by
      have hle : (S.metric e he).g x (S.timeField e he x) (w ts) ≤ 0 := by
        have hc : ContinuousAt (fun t => (S.metric e he).g x (S.timeField e he x) (w t)) ts :=
          (continuous_const.clm_apply continuous_id).continuousAt.comp (hwc ts htsI)
        refine le_of_tendsto (x := 𝓝[<] ts) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hats] with t ht
        exact (hgood t ht).2.le
      exact lt_of_le_of_ne hle (hbx.T_ne_of_causal hTx hQts.le (by
        rintro h; simp [Q, h] at hQts))
    have htsT : S.ChartT e he x (w ts) := ⟨hQts, hTts⟩
    -- openness at `ts`
    have hev : ∀ᶠ t in 𝓝 ts, S.ChartT e he x (w t) :=
      (hwc ts htsI).eventually ((isOpen_chartT_slice x).mem_nhds htsT)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
    have : ts + δ ≤ ts := by
      refine le_csInf hne fun t ht => ?_
      by_contra hlt; push Not at hlt
      have hts_t : ts ≤ t := csInf_le hbdd ht
      exact ht.2 (hδb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  refine ⟨hall, ?_⟩
  -- Step 3: length
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in a..t, chartSpeed (S := S) (he := he) η s
  have hsc : ContinuousOn (chartSpeed (S := S) (he := he) η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeed (hη t ht) (target_of_W D (hW t ht))).continuousWithinAt
  have hint : ∀ t ∈ Icc a b, IntervalIntegrable (chartSpeed (S := S) (he := he) η) volume a t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFc : ContinuousOn F (Icc a b) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := chartSpeed (S := S) (he := he) η) (a := a) (b := b)
      (by rw [uIcc_of_le hab.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hab.le] at this
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) / (2 * Real.sqrt (-Q t)) -
        chartSpeed (S := S) (he := he) η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hQt : Q t < 0 := (hall t ⟨ht.1, ht.2.le⟩).1
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeed (hη t htI) (target_of_W D (hW t htI)))
    exact h1.sub h2
  have hFnn : ∀ t ∈ Ioo a b, 0 ≤ (-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) / (2 * Real.sqrt (-Q t)) -
      chartSpeed (S := S) (he := he) η t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hct := hall t ⟨ht.1, ht.2.le⟩
    obtain ⟨hP, hPP⟩ := radial_future (hfl t htI) hct.chartC
    rw [hexp t htI] at hP hPP
    have hηt : η t ∈ e.target := target_of_W D (hW t htI)
    have hb : IsLorentzian ((S.metric e he).g (η t)) := lorentz_target hηt
    have hPt : (S.metric e he).g (η t) (P t) (P t) < 0 := by rw [hPP]; exact hct.1
    have hcs := IsLorentzian.reverse_cs hb (timeField_neg hηt) (P := P t) (v := deriv η t) hPt
    have hneg : (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by linarith [hQneg t htI hct.chartC]
    have hsym : (S.metric e he).g (η t) (P t) (deriv η t) = (S.metric e he).g (η t) (deriv η t) (P t) := hb.symm _ _
    rw [hsym, hPP] at hcs
    set q := -Q t
    have hq : 0 < q := by simp only [q]; linarith [hct.1]
    set G := -(S.metric e he).g (η t) (deriv η t) (deriv η t)
    have hG : 0 < G := by simp only [G]; linarith [(hcone t htI).1]
    have hsq : Real.sqrt q * chartSpeed (S := S) (he := he) η t ≤ -(S.metric e he).g (η t) (deriv η t) (P t) := by
      rw [show chartSpeed (S := S) (he := he) η t = Real.sqrt G from rfl, ← Real.sqrt_mul hq.le]
      rw [show -(S.metric e he).g (η t) (deriv η t) (P t) = Real.sqrt (((S.metric e he).g (η t) (deriv η t) (P t)) ^ 2) by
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
  simp only [radRho]
  linarith

/-! ### Timelike approximation of short causal pieces -/

theorem chartCb_smul {y u : E} {l : ℝ} (hl : 0 ≤ l) (h : S.ChartCb e he y u) :
    S.ChartCb e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_nonneg hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hl h.2

/-- Constants for the perturbation estimate on a compact set `K ⊆ O ⊆ target`. -/
theorem perturb_constants {K : Set E} (hK : IsCompact K) {O : Set E} (hO : IsOpen O)
    (hOt : O ⊆ e.target) (hKO : K ⊆ O) {T₀ : E} (hT₀ : ∀ y ∈ O, S.ChartT e he y T₀) :
    ∃ ε₁ > 0, ∃ L ≥ 0, ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O) ∧
      (∀ y ∈ K, ∀ y' ∈ Metric.closedBall y ε₁,
        ‖(S.metric e he).g y' - (S.metric e he).g y‖ ≤ L * ‖y' - y‖) ∧
      (∀ y ∈ K, ∀ v, S.ChartCb e he y v → (S.metric e he).g y T₀ v ≤ -c₁ * ‖v‖) ∧
      (∀ y ∈ K, (S.metric e he).g y T₀ T₀ ≤ -c₂) := by
  classical
  set M := S.metric e he with hMdef
  have hOU : O ⊆ M.U := by rw [S.domain]; exact hOt
  obtain ⟨ε₁, hε₁, hth⟩ := hK.exists_cthickening_subset_open hO hKO
  have hball : ∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O := fun y hy z hz =>
    hth (Metric.mem_cthickening_of_dist_le z y ε₁ K hy (Metric.mem_closedBall.1 hz))
  -- Lipschitz bound for `g`
  have hKth : IsCompact (Metric.cthickening ε₁ K) := hK.cthickening
  have hfc := (M.smooth.continuousOn_fderiv_of_isOpen M.isOpen_U (by simp)).mono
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
  -- `c₁`
  set Cset := {p : E × E | p.1 ∈ K ∧ ‖p.2‖ = 1 ∧ S.ChartCb e he p.1 p.2}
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
        mem_sphere_iff_norm, sub_zero, ChartCb]
      tauto
    · rintro p ⟨h1, h2, -⟩; exact ⟨h1, by simpa using h2⟩
  have hneg : ∀ p ∈ Cset, M.g p.1 T₀ p.2 < 0 := by
    rintro ⟨y, v⟩ ⟨hy, hv1, hcb⟩
    have hyt := hOt (hKO hy)
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    have hc := chartC_of_cb hyt hcb hv0
    exact (lorentz_target hyt).inner_neg_of_timelike (timeField_neg hyt) (hT₀ y (hKO hy)).1
      (hT₀ y (hKO hy)).2 hc.2.1 hc.1 hc.2.2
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
  -- `c₂`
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
      chartCb_smul (inv_nonneg.2 hn.le) hv⟩
  have := hc₁b _ hmem
  simp only [map_smul, smul_eq_mul] at this
  have h2 : M.g y T₀ v = ‖v‖ * (‖v‖⁻¹ * M.g y T₀ v) := by field_simp
  rw [h2]; nlinarith

/-- **Short causal pieces are limits of timelike pieces with the same start.**  There are `h > 0`
and `δ₀ > 0` such that for every start `a' ∈ [a,b]` and `δ ∈ (0, δ₀]`, the curve
`t ↦ η t + δ (t - a') T₀` is in `O` and future timelike on `[a', a' + h] ∩ [a,b]`. -/
theorem timelike_perturbation {η : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) {O : Set E} (hO : IsOpen O) (hOt : O ⊆ e.target)
    (hηO : ∀ t ∈ Icc a b, η t ∈ O) (hcone : ∀ t ∈ Icc a b, S.ChartCb e he (η t) (deriv η t))
    {T₀ : E} (hT₀ : ∀ y ∈ O, S.ChartT e he y T₀) :
    ∃ h > 0, ∃ δ₀ > 0, ∀ a' ∈ Icc a b, ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b, a' ≤ t → t ≤ a' + h →
      η t + (δ * (t - a')) • T₀ ∈ O ∧
      S.ChartT e he (η t + (δ * (t - a')) • T₀) (deriv η t + δ • T₀) := by
  set M := S.metric e he with hMdef
  have hηc : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hK : IsCompact (η '' Icc a b) := isCompact_Icc.image_of_continuousOn hηc
  have hKO : η '' Icc a b ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact hηO t ht
  obtain ⟨ε₁, hε₁, L, hL, c₁, hc₁, c₂, hc₂, hball, hlip, hc₁b, hc₂b⟩ :=
    perturb_constants hK hO hOt hKO hT₀
  have hdc : ContinuousOn (deriv η) (Icc a b) := fun t ht =>
    (contDiffAt_one_continuousAt_deriv (hη t ht)).continuousWithinAt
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
  have hsym : M.g y v T₀ = M.g y T₀ v := (lorentz_target hyt).symm _ _
  have hvT : M.g y T₀ v ≤ -c₁ * ‖v‖ := hc₁b y hy v (hcone t ht)
  have hTT : M.g y T₀ T₀ ≤ -c₂ := hc₂b y hy
  have hvv : M.g y v v ≤ 0 := (hcone t ht).1
  -- the basic bound `L h τ (‖v‖ + δ τ) A ≤ m (‖v‖ + δ)`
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
  -- (i) timelike
  have hi : M.g (y + Δ) u u < 0 := by
    have e1 : M.g (y + Δ) u u = M.g y u u + (M.g (y + Δ) - M.g y) u u := by
      simp [sub_apply]
    have e2 : M.g y u u = M.g y v v + 2 * δ * M.g y T₀ v + δ ^ 2 * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]; ring
    have e3 : (M.g (y + Δ) - M.g y) u u ≤ L * (δ * h * τ) * ‖u‖ ^ 2 := by
      calc (M.g (y + Δ) - M.g y) u u ≤ ‖(M.g (y + Δ) - M.g y) u u‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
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
  -- (ii) future
  have hii : M.g (y + Δ) T₀ u < 0 := by
    have e1 : M.g (y + Δ) T₀ u = M.g y T₀ u + (M.g (y + Δ) - M.g y) T₀ u := by
      simp [sub_apply]
    have e2 : M.g y T₀ u = M.g y T₀ v + δ * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, smul_eq_mul]
    have e3 : (M.g (y + Δ) - M.g y) T₀ u ≤ L * (δ * h * τ) * τ * ‖u‖ := by
      calc (M.g (y + Δ) - M.g y) T₀ u ≤ ‖(M.g (y + Δ) - M.g y) T₀ u‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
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
  have hyΔt : y + Δ ∈ e.target := hOt hyO
  have hT' := hT₀ _ hyO
  refine ⟨hi, ?_⟩
  have hu0 : u ≠ 0 := by rintro h0; rw [h0] at hi; simp at hi
  have hb : IsLorentzian (M.g (y + Δ)) := lorentz_target hyΔt
  have := cone_same hb hT'.1 (timeField_neg hyΔt) (by rw [hb.symm]; exact hT'.2) hi.le hu0 hii
  exact this

/-! ### Causal pieces -/

/-- At a parameter where the curve passes through the base point with timelike velocity, the
radial vector is future timelike just afterwards. -/
theorem eventually_chartT_of_zero {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ D.r) (hd : DifferentiableAt ℝ η t) (hw0 : D.Φ x (η t) = 0)
    (hT : S.ChartT e he (η t) (deriv η t)) :
    ∀ᶠ s in 𝓝[>] t, S.ChartT e he x (D.Φ x (η s)) := by
  have hxU : x ∈ (S.metric e he).U := D.mem_U (D.ball_r_sub hx)
  obtain ⟨w', hw', hdη⟩ := D.hasDerivAt_Φ hx hηt hd
  rw [hw0, LorentzMetric.fderiv_expC_zero hxU] at hdη
  have hηx : η t = x := by
    rw [← D.exp_Φ x hx _ hηt, hw0, LorentzMetric.expC_zero hxU]
  have hw'T : S.ChartT e he x w' := by rw [← hdη, ← hηx]; exact hT
  have hsl := hw'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [hsl.eventually ((isOpen_chartT_slice x).mem_nhds hw'T),
    self_mem_nhdsWithin] with s hs hts
  have hts' : 0 < s - t := sub_pos.2 hts
  have : D.Φ x (η s) = (s - t) • slope (fun s => D.Φ x (η s)) t s := by
    rw [slope_def_module, smul_smul, mul_inv_cancel₀ hts'.ne', one_smul, hw0, sub_zero]
  rw [this]; exact chartT_smul hts' hs

/-- Lower bound for the derivative of `√(-Q)` against the speed, for a causal velocity. -/
theorem rho_deriv_nonneg {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ D.r)
    (hct : S.ChartT e he x (D.Φ x (η t))) (hv : S.ChartCb e he (η t) (deriv η t)) :
    0 ≤ (-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))))) /
        (2 * Real.sqrt (-((S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))))) -
      chartSpeed (S := S) (he := he) η t := by
  set P := fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))
  set Q := (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))
  obtain ⟨hP, hPP⟩ := radial_future (D.flowDom_Φ hx hηt) hct.chartC
  rw [D.exp_Φ x hx _ hηt] at hP hPP
  have hηT : η t ∈ e.target := target_of_W D hηt
  have hb : IsLorentzian ((S.metric e he).g (η t)) := lorentz_target hηT
  have hPt : (S.metric e he).g (η t) P P < 0 := by rw [hPP]; exact hct.1
  have hcs := IsLorentzian.reverse_cs hb (timeField_neg hηT) (P := P) (v := deriv η t) hPt
  have hnp : (S.metric e he).g (η t) (deriv η t) P ≤ 0 :=
    hb.inner_nonpos_of_causal (timeField_neg hηT) hv.1 hv.2 hP.2.1 hP.2.2.le
  have hsym : (S.metric e he).g (η t) P (deriv η t) = (S.metric e he).g (η t) (deriv η t) P :=
    hb.symm _ _
  rw [hsym, hPP] at hcs
  have hq : 0 < -Q := by simp only [Q]; linarith [hct.1]
  have hG : 0 ≤ -(S.metric e he).g (η t) (deriv η t) (deriv η t) := by linarith [hv.1]
  have hsq : Real.sqrt (-Q) * chartSpeed (S := S) (he := he) η t ≤
      -(S.metric e he).g (η t) (deriv η t) P := by
    rw [show chartSpeed (S := S) (he := he) η t =
      Real.sqrt (-(S.metric e he).g (η t) (deriv η t) (deriv η t)) from rfl,
      ← Real.sqrt_mul hq.le]
    rw [show -(S.metric e he).g (η t) (deriv η t) P =
        Real.sqrt (((S.metric e he).g (η t) (deriv η t) P) ^ 2) by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hnp]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqpos : 0 < Real.sqrt (-Q) := Real.sqrt_pos.2 hq
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  nlinarith

/-- **Causal piece from a base point.**  Along a future causal `C¹` chart curve in `W` whose
radial vector starts in the closed future cone: the radial vector stays in the closed future cone,
`Q = g_x(w,w)` is antitone, and the radial proper time grows at least by the proper time. -/
theorem local_causal_piece {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc a b, S.ChartCb e he (η t) (deriv η t))
    (h0 : S.ChartCb e he x (D.Φ x (η a))) :
    (∀ t ∈ Icc a b, S.ChartCb e he x (D.Φ x (η t))) ∧
      AntitoneOn (fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))) (Icc a b) ∧
      ∫ t in a..b, chartSpeed (S := S) (he := he) η t ≤ radRho D x (η b) - radRho D x (η a) := by
  classical
  set w : ℝ → E := fun t => D.Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ ((S.metric e he).expC x) (w t) (w t)
  have hxt : x ∈ e.target := target_of_W D hx
  have hxU : x ∈ (S.metric e he).U := D.mem_U (D.ball_r_sub hx)
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t :=
    fun t ht => D.hasDerivAt_Q hx (hW t ht) (hd t ht)
  have hWt : Metric.ball x₀ D.r ⊆ e.target := fun y hy => target_of_W D hy
  -- (1) cone membership, by timelike approximation on short subintervals
  obtain ⟨h, hh, δ₀, hδ₀, hpert⟩ := timelike_perturbation hab hη Metric.isOpen_ball hWt hW hcone
    hT₀
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc a b, t ≤ a + n * h → S.ChartCb e he x (w t) := by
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
      -- the perturbed curves
      have hlim : Tendsto (fun δ => D.Φ x (η t + (δ * (t - a')) • T₀)) (𝓝[>] 0) (𝓝 (w t)) := by
        have hc : ContinuousAt (fun q : E × E => D.Φ q.1 q.2) (x, η t) :=
          (D.contDiffAt_Φ hx (hW t ht)).continuousAt
        have hc2 : Continuous fun δ : ℝ => (x, η t + (δ * (t - a')) • T₀) := by fun_prop
        have := (ContinuousAt.comp_of_eq (g := fun q : E × E => D.Φ q.1 q.2) hc
          (hc2.continuousAt (x := (0 : ℝ))) (by simp)).tendsto
        simp only [Function.comp_def, zero_mul, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (isClosed_chartCb x).mem_of_tendsto hlim ?_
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
      have hpiece := local_timelike_piece D hx hle hηδ
        (fun s hs => (hpert a' ha' δ hδ s (hsub s hs) hs.1 (hs.2.trans hth)).1)
        (fun s hs => by rw [hderiv s hs]; exact (hpert a' ha' δ hδ s (hsub s hs) hs.1
          (hs.2.trans hth)).2)
        (by simpa [ηδ] using hwa')
      exact (hpiece.1 t ⟨hle, le_rfl⟩).cb
  have hcb : ∀ t ∈ Icc a b, S.ChartCb e he x (w t) := by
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
    obtain ⟨hP, -⟩ := radial_future (D.flowDom_Φ hx (hW t ht)) (chartC_of_cb hxt (hcb t ht) hw0)
    rw [D.exp_Φ x hx _ (hW t ht)] at hP
    have hηT := hWt (hW t ht)
    have := (lorentz_target hηT).inner_nonpos_of_causal (timeField_neg hηT) (hcone t ht).1
      (hcone t ht).2 hP.2.1 hP.2.2.le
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
  have hsc : ContinuousOn (chartSpeed (S := S) (he := he) η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeed (hη t ht) (hWt (hW t ht))).continuousWithinAt
  -- monotonicity of `F = ρ - ∫ speed` on an interval where `Q < 0`
  have hmonoF : ∀ c ∈ Icc a b, (∀ t ∈ Ioc c b, Q t < 0) →
      ∫ t in c..b, chartSpeed (S := S) (he := he) η t ≤ radRho D x (η b) - radRho D x (η c) := by
    intro c hc hQc
    rcases eq_or_lt_of_le hc.2 with hcb' | hcb'
    · subst hcb'; simp
    set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, chartSpeed (S := S) (he := he) η s
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    have hint : ∀ t ∈ Icc c b, IntervalIntegrable (chartSpeed (S := S) (he := he) η) volume c t :=
      fun t ht => ((hsc.mono hsub).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hFc : ContinuousOn F (Icc c b) := by
      refine ContinuousOn.sub (fun t ht =>
        ((hQd t (hsub ht)).continuousAt.neg.sqrt).continuousWithinAt) ?_
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (f := chartSpeed (S := S) (he := he) η) (a := c) (b := b)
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
          (continuousAt_chartSpeed (hη t htI) (hWt (hW t htI)))
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have htI : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
        have hQt := hQc t ⟨ht.1, ht.2.le⟩
        have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
        have h2 := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hsc.mono hsub).mono Ioo_subset_Icc_self) t ht)
          (continuousAt_chartSpeed (hη t htI) (hWt (hW t htI)))
        rw [HasDerivAt.deriv (f := F) (h1.sub h2)]
        exact rho_deriv_nonneg D hx (hW t htI) (chartT_of_cb hxt (hcb t htI) hQt) (hcone t htI)
    have := hmono ⟨le_rfl, hc.2⟩ ⟨hc.2, le_rfl⟩ hc.2
    simp only [F, intervalIntegral.integral_same, sub_zero] at this
    simp only [radRho]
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
  have hsp0 : ∀ t ∈ Ioo a t₀, chartSpeed (S := S) (he := he) η t = 0 := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans ht₀Z.1.2⟩
    have hQev : Q =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs =>
        hZall s ⟨hs.1.le, hs.2.le⟩
    have hQ0 : 2 * (S.metric e he).g (η t) (deriv η t) (P t) = 0 :=
      (hQd t htI).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hQev)
    have hηT := hWt (hW t htI)
    have hb : IsLorentzian ((S.metric e he).g (η t)) := lorentz_target hηT
    suffices hnull : (S.metric e he).g (η t) (deriv η t) (deriv η t) = 0 by
      simp [chartSpeed, hnull]
    by_cases hv0 : deriv η t = 0
    · simp [hv0]
    by_cases hw0 : w t = 0
    · -- through the base point: the velocity cannot be timelike
      by_contra hne
      have hT : S.ChartT e he (η t) (deriv η t) :=
        chartT_of_cb hηT (hcone t htI) (lt_of_le_of_ne (hcone t htI).1 hne)
      have hev := eventually_chartT_of_zero D hx (hW t htI) (hd t htI) hw0 hT
      obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
      exact absurd (hZall s ⟨ht.1.le.trans hs2.1.le, hs2.2.le⟩) hs1.1.ne
    · obtain ⟨hP, -⟩ := radial_future (D.flowDom_Φ hx (hW t htI)) (chartC_of_cb hxt (hcb t htI) hw0)
      rw [D.exp_Φ x hx _ (hW t htI)] at hP
      exact (hb.parallel_of_inner_zero (timeField_neg hηT) (hcone t htI).1 hv0
        (chartC_of_cb hηT (hcone t htI) hv0).2.2 hP.2.1 hP.1 hP.2.2 (by linarith)).1
  have hI0 : ∫ t in a..t₀, chartSpeed (S := S) (he := he) η t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      ((ae_restrict_iff' measurableSet_uIoc).1
        (aeEq_restrict_uIoc_of_eqOn_Ioo ht₀Z.1.1 hsp0))]
    simp
  have hρa : radRho D x (η a) = 0 := by simp only [radRho]; rw [show (S.metric e he).g x
    (D.Φ x (η a)) (D.Φ x (η a)) = Q a from rfl, hQa']; simp
  have hρt₀ : radRho D x (η t₀) = 0 := by simp only [radRho]; rw [show (S.metric e he).g x
    (D.Φ x (η t₀)) (D.Φ x (η t₀)) = Q t₀ from rfl, ht₀Z.2]; simp
  have hrest := hmonoF t₀ ht₀Z.1 hneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hsc.mono (Icc_subset_Icc le_rfl ht₀Z.1.2)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.1)
    ((hsc.mono (Icc_subset_Icc ht₀Z.1.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.2)
  rw [← hsplit, hI0, hρa]; rw [hρt₀] at hrest; linarith

/-- **Corner lemma.**  If the radial vector at the start of a causal `C¹` piece is null and nonzero
and the initial velocity is not a positive multiple of the radial velocity there, the radial vector
at the end is future timelike. -/
theorem local_corner {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc a b, S.ChartCb e he (η t) (deriv η t))
    (h0 : S.ChartC e he x (D.Φ x (η a)))
    (hnull : (S.metric e he).g x (D.Φ x (η a)) (D.Φ x (η a)) = 0)
    (hv0 : deriv η a ≠ 0)
    (hnot : ∀ c : ℝ, 0 < c → deriv η a ≠
      c • fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a)) (D.Φ x (η a))) :
    S.ChartT e he x (D.Φ x (η b)) := by
  obtain ⟨hcb, hanti, -⟩ := local_causal_piece D hT₀ hx hab.le hη hW hcone h0.cb
  have hxt : x ∈ e.target := target_of_W D hx
  refine chartT_of_cb hxt (hcb b ⟨hab.le, le_rfl⟩) ?_
  by_contra hge
  push Not at hge
  have hQb : (S.metric e he).g x (D.Φ x (η b)) (D.Φ x (η b)) = 0 :=
    le_antisymm (hcb b ⟨hab.le, le_rfl⟩).1 hge
  -- `Q ≡ 0` on `[a,b]`, so its derivative at `a` vanishes
  have hQ0 : ∀ t ∈ Icc a b, (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t)) = 0 := fun t ht => by
    have h1 := hanti ⟨le_rfl, hab.le⟩ ht ht.1
    have h2 := hanti ht ⟨hab.le, le_rfl⟩ ht.2
    simp only at h1 h2
    linarith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hd := D.hasDerivAt_Q hx (hW a ha) ((hη a ha).differentiableAt (by norm_num))
  have hderiv : 2 * (S.metric e he).g (η a) (deriv η a)
      (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a)) (D.Φ x (η a))) = 0 := by
    have h1 := hd.hasDerivWithinAt (s := Icc a b)
    have h2 : HasDerivWithinAt (fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))) 0
        (Icc a b) a := (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr (fun t ht => hQ0 t ht)
        (hQ0 a ha)
    exact (uniqueDiffOn_Icc hab a ha).eq_deriv _ h1 h2
  obtain ⟨hP, -⟩ := radial_future (D.flowDom_Φ hx (hW a ha)) h0
  rw [D.exp_Φ x hx _ (hW a ha)] at hP
  have hηT : η a ∈ e.target := target_of_W D (hW a ha)
  have hb : IsLorentzian ((S.metric e he).g (η a)) := lorentz_target hηT
  have hvC := chartC_of_cb hηT (hcone a ha) hv0
  obtain ⟨-, -, c, hc, hceq⟩ := hb.parallel_of_inner_zero (timeField_neg hηT) hP.2.1 hP.1
    hP.2.2 hvC.2.1 hvC.1 hvC.2.2 (by rw [hb.symm]; linarith)
  exact hnot c hc hceq

/-! ### Equality in the length bound -/

/-- Discriminant of the reverse Cauchy–Schwarz inequality between the radial velocity and `η'`. -/
noncomputable def radDisc (x : E) (η : ℝ → E) (t : ℝ) : ℝ :=
  (S.metric e he).g (η t) (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t)))
      (deriv η t) ^ 2 -
    (S.metric e he).g (η t) (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t)))
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))) *
      (S.metric e he).g (η t) (deriv η t) (deriv η t)

theorem continuousAt_radDisc {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {t : ℝ}
    (hη : ContDiffAt ℝ 1 η t) (hηt : η t ∈ Metric.ball x₀ D.r) :
    ContinuousAt (radDisc D x η) t := by
  have hw : ContinuousAt (fun s => D.Φ x (η s)) t :=
    (D.contDiffAt_Φ hx hηt).continuousAt.comp (f := fun s => (x, η s))
      (continuousAt_const.prodMk hη.continuousAt)
  have hfl := D.flowDom_Φ hx hηt
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) ((S.metric e he).expC x) (D.Φ x (η t)) :=
    (LorentzMetric.contDiffAt_expC hfl).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hD : ContinuousAt (fun s => fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η s))) t :=
    (hexp.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun s => D.Φ x (η s)) hw
  have hP : ContinuousAt (fun s => fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η s)) (D.Φ x (η s))) t :=
    hD.clm_apply hw
  have hηU : η t ∈ (S.metric e he).U := D.mem_U (D.ball_r_sub hηt)
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) ((S.metric e he).contDiffAt_g hηU).continuousAt hη.continuousAt
  have hd := contDiffAt_one_continuousAt_deriv hη
  exact (((hg.clm_apply hP).clm_apply hd).pow 2).sub
    (((hg.clm_apply hP).clm_apply hP).mul ((hg.clm_apply hd).clm_apply hd))

/-- Zero derivative of `√(-Q) - ∫ speed` forces equality in reverse Cauchy–Schwarz. -/
theorem radDisc_eq_zero {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ D.r)
    (hct : S.ChartT e he x (D.Φ x (η t))) (hv : S.ChartCb e he (η t) (deriv η t))
    (h0 : (-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))))) /
        (2 * Real.sqrt (-((S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))))) -
      chartSpeed (S := S) (he := he) η t = 0) :
    radDisc D x η t = 0 := by
  set P := fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))
  set Q := (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))
  obtain ⟨-, hPP⟩ := radial_future (D.flowDom_Φ hx hηt) hct.chartC
  rw [D.exp_Φ x hx _ hηt] at hPP
  have hηT : η t ∈ e.target := target_of_W D hηt
  have hb : IsLorentzian ((S.metric e he).g (η t)) := lorentz_target hηT
  have hq : 0 < -Q := by simp only [Q]; linarith [hct.1]
  have hρ : 0 < Real.sqrt (-Q) := Real.sqrt_pos.2 hq
  have hG : 0 ≤ -(S.metric e he).g (η t) (deriv η t) (deriv η t) := by linarith [hv.1]
  have hA : -(S.metric e he).g (η t) (deriv η t) P =
      Real.sqrt (-Q) * chartSpeed (S := S) (he := he) η t := by
    have h1 : (-(2 * (S.metric e he).g (η t) (deriv η t) P)) / (2 * Real.sqrt (-Q)) =
        chartSpeed (S := S) (he := he) η t := by linarith
    rw [div_eq_iff (by positivity)] at h1
    linarith
  have hsq : ((S.metric e he).g (η t) (deriv η t) P) ^ 2 =
      (-Q) * (-(S.metric e he).g (η t) (deriv η t) (deriv η t)) := by
    have : ((S.metric e he).g (η t) (deriv η t) P) ^ 2 =
        (Real.sqrt (-Q) * chartSpeed (S := S) (he := he) η t) ^ 2 := by rw [← hA]; ring
    rw [this, mul_pow, Real.sq_sqrt hq.le]
    simp only [chartSpeed]; rw [Real.sq_sqrt hG]
  simp only [radDisc]
  rw [hb.symm P (deriv η t), hsq, hPP]
  ring

/-- If `√(-Q) - ∫ speed` is constant on `[c,d]` where `Q < 0` on `(c,d]`, the discriminant
vanishes on `(c,d)`. -/
theorem radDisc_zero_of_eq {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {c d : ℝ}
    (hcd : c < d) (hη : ∀ t ∈ Icc c d, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc c d, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc c d, S.ChartCb e he (η t) (deriv η t))
    (hT : ∀ t ∈ Ioc c d, S.ChartT e he x (D.Φ x (η t)))
    (heq : ∫ t in c..d, chartSpeed (S := S) (he := he) η t = radRho D x (η d) - radRho D x (η c)) :
    ∀ t ∈ Ioo c d, radDisc D x η t = 0 := by
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))
  have hWt : Metric.ball x₀ D.r ⊆ e.target := fun y hy => target_of_W D hy
  have hd : ∀ t ∈ Icc c d, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hQd : ∀ t ∈ Icc c d, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t)
      (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t)))) t :=
    fun t ht => D.hasDerivAt_Q hx (hW t ht) (hd t ht)
  have hsc : ContinuousOn (chartSpeed (S := S) (he := he) η) (Icc c d) := fun t ht =>
    (continuousAt_chartSpeed (hη t ht) (hWt (hW t ht))).continuousWithinAt
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, chartSpeed (S := S) (he := he) η s
  have hint : ∀ t ∈ Icc c d, IntervalIntegrable (chartSpeed (S := S) (he := he) η) volume c t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFd : ∀ t ∈ Ioo c d, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))))) /
        (2 * Real.sqrt (-Q t)) - chartSpeed (S := S) (he := he) η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 (hT t ⟨ht.1, ht.2.le⟩).1).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeed (hη t htI) (hWt (hW t htI)))
    exact h1.sub h2
  have hFc : ContinuousOn F (Icc c d) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := chartSpeed (S := S) (he := he) η) (a := c) (b := d)
      (by rw [uIcc_of_le hcd.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hcd.le] at this
  have hmono : MonotoneOn F (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [HasDerivAt.deriv (f := F) (hFd t ht)]
      exact rho_deriv_nonneg D hx (hW t (Ioo_subset_Icc_self ht)) (hT t ⟨ht.1, ht.2.le⟩)
        (hcone t (Ioo_subset_Icc_self ht))
  have hFcd : F c = F d := by
    simp only [F, intervalIntegral.integral_same, sub_zero]
    rw [heq]; simp only [radRho, Q]; ring
  have hconst : ∀ t ∈ Icc c d, F t = F c := fun t ht =>
    le_antisymm (hFcd ▸ hmono ht ⟨hcd.le, le_rfl⟩ ht.2) (hmono ⟨le_rfl, hcd.le⟩ ht ht.1)
  intro t ht
  have hev : F =ᶠ[𝓝 t] fun _ => F c :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hconst s (Ioo_subset_Icc_self hs)
  have h0 := (hFd t ht).unique ((hasDerivAt_const t (F c)).congr_of_eventuallyEq hev)
  exact radDisc_eq_zero D hx (hW t (Ioo_subset_Icc_self ht)) (hT t ⟨ht.1, ht.2.le⟩)
    (hcone t (Ioo_subset_Icc_self ht)) h0

/-- From a vanishing discriminant to proportional future vectors. -/
theorem parallel_of_radDisc {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {t : ℝ}
    (hηt : η t ∈ Metric.ball x₀ D.r) (hwc : S.ChartC e he x (D.Φ x (η t)))
    (hv : S.ChartC e he (η t) (deriv η t)) (h : radDisc D x η t = 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η t =
      c • fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t)) := by
  set P := fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t)) (D.Φ x (η t))
  obtain ⟨hP, hPP⟩ := radial_future (D.flowDom_Φ hx hηt) hwc
  rw [D.exp_Φ x hx _ hηt] at hP hPP
  have hηT : η t ∈ e.target := target_of_W D hηt
  have hb : IsLorentzian ((S.metric e he).g (η t)) := lorentz_target hηT
  rcases lt_or_eq_of_le hwc.2.1 with hlt | hzero
  · -- `P` timelike: equality in reverse Cauchy–Schwarz
    have hPt : (S.metric e he).g (η t) P P < 0 := by rw [hPP]; exact hlt
    by_contra hnot
    have hnp : ∀ c : ℝ, deriv η t ≠ c • P := by
      intro c hc
      rcases lt_trichotomy c 0 with h' | h' | h'
      · have : (S.metric e he).g (η t) (S.timeField e he (η t)) (deriv η t) =
            c * (S.metric e he).g (η t) (S.timeField e he (η t)) P := by
          rw [hc, map_smul, smul_eq_mul]
        nlinarith [hv.2.2, hP.2.2]
      · rw [h', zero_smul] at hc; exact hv.1 hc
      · exact hnot ⟨c, h', hc⟩
    have := IsLorentzian.reverse_cs_strict hb (timeField_neg hηT) hPt hnp
    simp only [radDisc] at h
    linarith
  · -- `P` null: the product vanishes
    have hPn : (S.metric e he).g (η t) P P = 0 := by rw [hPP]; exact hzero
    have hg0 : (S.metric e he).g (η t) P (deriv η t) = 0 := by
      simp only [radDisc] at h; rw [hPn, zero_mul, sub_zero] at h
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    obtain ⟨-, -, c, hc, hceq⟩ := hb.parallel_of_inner_zero (timeField_neg hηT) hP.2.1 hP.1
      hP.2.2 hv.2.1 hv.1 hv.2.2 hg0
    exact ⟨c, hc, hceq⟩

/-- **Equality case at the end point.** -/
theorem eq_end_parallel {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc a b, S.ChartCb e he (η t) (deriv η t))
    (h0 : S.ChartCb e he x (D.Φ x (η a)))
    (heq : ∫ t in a..b, chartSpeed (S := S) (he := he) η t = radRho D x (η b) - radRho D x (η a))
    (hwb : D.Φ x (η b) ≠ 0) (hvb : deriv η b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η b =
      c • fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η b)) (D.Φ x (η b)) := by
  have hxt : x ∈ e.target := target_of_W D hx
  have hWt : Metric.ball x₀ D.r ⊆ e.target := fun y hy => target_of_W D hy
  obtain ⟨hcb, hanti, -⟩ := local_causal_piece D hT₀ hx hab.le hη hW hcone h0
  have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hwc : S.ChartC e he x (D.Φ x (η b)) := chartC_of_cb hxt (hcb b hb') hwb
  have hvC : S.ChartC e he (η b) (deriv η b) := chartC_of_cb (hWt (hW b hb')) (hcone b hb') hvb
  rcases lt_or_eq_of_le (hcb b hb').1 with hlt | hzero
  · -- `Q < 0` near `b`
    have hQc : ContinuousAt (fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))) b :=
      (D.hasDerivAt_Q hx (hW b hb') ((hη b hb').differentiableAt (by norm_num))).continuousAt
    obtain ⟨t₁, ht₁, ht₁b⟩ : ∃ t₁ ∈ Ioo a b, ∀ t ∈ Icc t₁ b,
        (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t)) < 0 := by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hQc.eventually (gt_mem_nhds hlt))
      refine ⟨max ((a + b) / 2) (b - δ / 2), ⟨lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith)⟩, fun t ht => hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_max_right ((a + b) / 2) (b - δ / 2)]
    have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc ht₁.1.le le_rfl
    -- equality on `[t₁, b]`
    have heq' : ∫ t in t₁..b, chartSpeed (S := S) (he := he) η t =
        radRho D x (η b) - radRho D x (η t₁) := by
      obtain ⟨-, -, hL1⟩ := local_causal_piece D hT₀ hx ht₁.1.le
        (fun t ht => hη t ⟨ht.1, ht.2.trans ht₁.2.le⟩) (fun t ht => hW t ⟨ht.1, ht.2.trans ht₁.2.le⟩)
        (fun t ht => hcone t ⟨ht.1, ht.2.trans ht₁.2.le⟩) h0
      obtain ⟨-, -, hL2⟩ := local_causal_piece D hT₀ hx ht₁.2.le (fun t ht => hη t (hsub ht))
        (fun t ht => hW t (hsub ht)) (fun t ht => hcone t (hsub ht)) (hcb t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
      have hsc : ContinuousOn (chartSpeed (S := S) (he := he) η) (Icc a b) := fun t ht =>
        (continuousAt_chartSpeed (hη t ht) (hWt (hW t ht))).continuousWithinAt
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hsc.mono (Icc_subset_Icc le_rfl ht₁.2.le)).intervalIntegrable_of_Icc (μ := volume)
          ht₁.1.le)
        ((hsc.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht₁.2.le)
      linarith
    have hdisc := radDisc_zero_of_eq D hx ht₁.2 (fun t ht => hη t (hsub ht))
      (fun t ht => hW t (hsub ht)) (fun t ht => hcone t (hsub ht))
      (fun t ht => chartT_of_cb hxt (hcb t (hsub (Ioc_subset_Icc_self ht)))
        (ht₁b t (Ioc_subset_Icc_self ht))) heq'
    -- continuity of the discriminant at `b`
    have hdb : radDisc D x η b = 0 := by
      have hc := continuousAt_radDisc D hx (hη b hb') (hW b hb')
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
      exact (hdisc t ht).symm
    exact parallel_of_radDisc D hx (hW b hb') hwc hvC hdb
  · -- `Q(b) = 0`: `Q ≡ 0` on `[a,b]`
    have hQ0 : ∀ t ∈ Icc a b, (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t)) = 0 := by
      intro t ht
      have h1 := hanti ht hb' ht.2
      simp only at h1
      exact le_antisymm (hcb t ht).1 (hzero ▸ h1)
    have hd := D.hasDerivAt_Q hx (hW b hb') ((hη b hb').differentiableAt (by norm_num))
    have hder : 2 * (S.metric e he).g (η b) (deriv η b)
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η b)) (D.Φ x (η b))) = 0 := by
      have h1 := hd.hasDerivWithinAt (s := Icc a b)
      have h2 : HasDerivWithinAt (fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))) 0
          (Icc a b) b :=
        (hasDerivWithinAt_const b (Icc a b) (0 : ℝ)).congr (fun t ht => hQ0 t ht) (hQ0 b hb')
      exact (uniqueDiffOn_Icc hab b hb').eq_deriv _ h1 h2
    obtain ⟨hP, -⟩ := radial_future (D.flowDom_Φ hx (hW b hb')) hwc
    rw [D.exp_Φ x hx _ (hW b hb')] at hP
    have hηT := hWt (hW b hb')
    have hb : IsLorentzian ((S.metric e he).g (η b)) := lorentz_target hηT
    obtain ⟨-, -, c, hc, hceq⟩ := hb.parallel_of_inner_zero (timeField_neg hηT) hP.2.1 hP.1
      hP.2.2 hvC.2.1 hvC.1 hvC.2.2 (by rw [hb.symm]; linarith)
    exact ⟨c, hc, hceq⟩

/-- **Equality case at the start point.** -/
theorem eq_start_parallel {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ D.r)
    (hcone : ∀ t ∈ Icc a b, S.ChartCb e he (η t) (deriv η t))
    (h0 : S.ChartCb e he x (D.Φ x (η a)))
    (heq : ∫ t in a..b, chartSpeed (S := S) (he := he) η t = radRho D x (η b) - radRho D x (η a))
    (hwa : D.Φ x (η a) ≠ 0) (hva : deriv η a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ deriv η a =
      c • fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a)) (D.Φ x (η a)) := by
  have hxt : x ∈ e.target := target_of_W D hx
  have hWt : Metric.ball x₀ D.r ⊆ e.target := fun y hy => target_of_W D hy
  obtain ⟨hcb, hanti, -⟩ := local_causal_piece D hT₀ hx hab.le hη hW hcone h0
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hwc : S.ChartC e he x (D.Φ x (η a)) := chartC_of_cb hxt h0 hwa
  have hvC : S.ChartC e he (η a) (deriv η a) := chartC_of_cb (hWt (hW a ha)) (hcone a ha) hva
  have hηT := hWt (hW a ha)
  have hb : IsLorentzian ((S.metric e he).g (η a)) := lorentz_target hηT
  by_cases hz : ∃ t₁ ∈ Ioc a b, (S.metric e he).g x (D.Φ x (η t₁)) (D.Φ x (η t₁)) = 0
  · obtain ⟨t₁, ht₁, hQt₁⟩ := hz
    have hQ0 : ∀ t ∈ Icc a t₁, (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t)) = 0 := by
      intro t ht
      have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans ht₁.2⟩
      have h1 := hanti htI ⟨ht₁.1.le, ht₁.2⟩ ht.2
      simp only at h1
      exact le_antisymm (hcb t htI).1 (hQt₁ ▸ h1)
    have hd := D.hasDerivAt_Q hx (hW a ha) ((hη a ha).differentiableAt (by norm_num))
    have hder : 2 * (S.metric e he).g (η a) (deriv η a)
        (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a)) (D.Φ x (η a))) = 0 := by
      have h1 := hd.hasDerivWithinAt (s := Icc a t₁)
      have h2 : HasDerivWithinAt (fun t => (S.metric e he).g x (D.Φ x (η t)) (D.Φ x (η t))) 0
          (Icc a t₁) a :=
        (hasDerivWithinAt_const a (Icc a t₁) (0 : ℝ)).congr (fun t ht => hQ0 t ht)
          (hQ0 a ⟨le_rfl, ht₁.1.le⟩)
      exact (uniqueDiffOn_Icc ht₁.1 a ⟨le_rfl, ht₁.1.le⟩).eq_deriv _ h1 h2
    obtain ⟨hP, -⟩ := radial_future (D.flowDom_Φ hx (hW a ha)) hwc
    rw [D.exp_Φ x hx _ (hW a ha)] at hP
    obtain ⟨-, -, c, hc, hceq⟩ := hb.parallel_of_inner_zero (timeField_neg hηT) hP.2.1 hP.1
      hP.2.2 hvC.2.1 hvC.1 hvC.2.2 (by rw [hb.symm]; linarith)
    exact ⟨c, hc, hceq⟩
  · push Not at hz
    have hT : ∀ t ∈ Ioc a b, S.ChartT e he x (D.Φ x (η t)) := fun t ht =>
      chartT_of_cb hxt (hcb t (Ioc_subset_Icc_self ht))
        (lt_of_le_of_ne (hcb t (Ioc_subset_Icc_self ht)).1 (hz t ht))
    have hdisc := radDisc_zero_of_eq D hx hab hη hW hcone hT heq
    have hda : radDisc D x η a = 0 := by
      have hc := continuousAt_radDisc D hx (hη a ha) (hW a ha)
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact (hdisc t ht).symm
    exact parallel_of_radDisc D hx (hW a ha) hwc hvC hda

/-- **Strict corner inequality.**  A causal path from the base point made of two causal `C¹`
pieces meeting at `z ≠ x` with non-proportional velocities at `z` is strictly shorter than the radial
proper time to its end point. -/
theorem local_corner_strict {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ D.r) {η₁ η₂ : ℝ → E} {a m b : ℝ} (ham : a < m)
    (hmb : m < b)
    (hη₁ : ∀ t ∈ Icc a m, ContDiffAt ℝ 1 η₁ t) (hW₁ : ∀ t ∈ Icc a m, η₁ t ∈ Metric.ball x₀ D.r)
    (hc₁ : ∀ t ∈ Icc a m, S.ChartCb e he (η₁ t) (deriv η₁ t))
    (hη₂ : ∀ t ∈ Icc m b, ContDiffAt ℝ 1 η₂ t) (hW₂ : ∀ t ∈ Icc m b, η₂ t ∈ Metric.ball x₀ D.r)
    (hc₂ : ∀ t ∈ Icc m b, S.ChartCb e he (η₂ t) (deriv η₂ t))
    (hstart : η₁ a = x) (hjoin : η₁ m = η₂ m) (hz : D.Φ x (η₁ m) ≠ 0)
    (hv₁ : deriv η₁ m ≠ 0) (hv₂ : deriv η₂ m ≠ 0)
    (hnot : ∀ c : ℝ, 0 < c → deriv η₂ m ≠ c • deriv η₁ m) :
    S.ChartCb e he x (D.Φ x (η₂ b)) ∧
      (∫ t in a..m, chartSpeed (S := S) (he := he) η₁ t) +
        ∫ t in m..b, chartSpeed (S := S) (he := he) η₂ t < radRho D x (η₂ b) := by
  have hx0 : S.ChartCb e he x (D.Φ x (η₁ a)) := by
    rw [hstart, D.Φ_self hx]; simp [ChartCb]
  have hρa : radRho D x (η₁ a) = 0 := by simp [radRho, hstart, D.Φ_self hx]
  obtain ⟨hcb₁, -, hL₁⟩ := local_causal_piece D hT₀ hx ham.le hη₁ hW₁ hc₁ hx0
  have hm1 : S.ChartCb e he x (D.Φ x (η₂ m)) := hjoin ▸ hcb₁ m ⟨ham.le, le_rfl⟩
  obtain ⟨hcb₂, -, hL₂⟩ := local_causal_piece D hT₀ hx hmb.le hη₂ hW₂ hc₂ hm1
  refine ⟨hcb₂ b ⟨hmb.le, le_rfl⟩, ?_⟩
  by_contra hge
  push Not at hge
  rw [hρa, sub_zero] at hL₁
  rw [← hjoin] at hL₂
  have heq₁ : ∫ t in a..m, chartSpeed (S := S) (he := he) η₁ t =
      radRho D x (η₁ m) - radRho D x (η₁ a) := by
    rw [hρa, sub_zero]; exact le_antisymm hL₁ (by linarith)
  have heq₂ : ∫ t in m..b, chartSpeed (S := S) (he := he) η₂ t =
      radRho D x (η₂ b) - radRho D x (η₂ m) := by
    rw [← hjoin]; exact le_antisymm hL₂ (by linarith)
  obtain ⟨c₁, hc₁0, hc₁eq⟩ := eq_end_parallel D hT₀ hx ham hη₁ hW₁ hc₁ hx0 heq₁ hz hv₁
  obtain ⟨c₂, hc₂0, hc₂eq⟩ := eq_start_parallel D hT₀ hx hmb hη₂ hW₂ hc₂ hm1 heq₂
    (by rw [← hjoin]; exact hz) hv₂
  rw [← hjoin] at hc₂eq
  apply hnot (c₂ / c₁) (div_pos hc₂0 hc₁0)
  rw [hc₂eq, hc₁eq, smul_smul, div_mul_cancel₀ _ hc₁0.ne']

end piece

end LorentzSpacetime

end SingularityLab.Geometry
