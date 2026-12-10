import SingularityLab.Geometry.ChartVariation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# SG-04 B: null geodesics beyond a focal point of a surface enter its chronological future

**Key bridge with the initial end point on the surface.**  Let `γ` be a future null geodesic,
`β` a `C³` chart curve with `β(0) = γ(0)` (later: a curve of the trapped surface), and let `V₀`
on `[0,b]`, `V₁` on `[b,T]` be smooth fields with `D_tV ⊥ γ'`, `V₀(b) = V₁(b)`, `V₁(T) = 0`,
`V₀(0) = β'(0)`, and with negative **surface index**
`I(V₀) + I(V₁) − g(β''(0) + Γ(β'(0),β'(0)), γ'(0)) < 0` (the last term is the
second-fundamental-form boundary term `II_{γ'(0)}(β'(0),β'(0))` for a surface curve).
Then for all small `s > 0` the point `β(s)` is joined to `γ(T)` by a future timelike curve
(`chron_from_curve`).

Construction: the longitudinal correction `Z = −h L + (1 − t/T) A` (`L` the null partner, `A` the
parallel transport of the acceleration of `β`) makes `∂_s²E = 2c₀ < 0` pointwise
(`energy_neg_of_chartVar`); on `[0,η]` the variation is `surfVar` (initial curve exactly `β`,
`ChartVariation`), on `[η,b]` and `[b,T]` the exponential variations; the three timelike pieces
are chained.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Smooth cut-off: `1` on `(-∞, η/2]`, `0` on `[η, ∞)`. -/
noncomputable def cutoff (η t : ℝ) : ℝ := Real.smoothTransition ((η - t) / (η / 2))

theorem contDiff_cutoff (η : ℝ) : ContDiff ℝ 3 (cutoff η) := by
  unfold cutoff
  exact (Real.smoothTransition.contDiff (n := 3)).comp
    ((contDiff_const.sub contDiff_id).div_const _)

theorem cutoff_zero {η : ℝ} (hη : 0 < η) : cutoff η 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [sub_zero, le_div_iff₀ (by linarith)]; linarith)

theorem cutoff_eq_zero {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : cutoff η t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

theorem chron_of_piece {σ : ℝ → X} {a b : ℝ} (h : IsPiece S.TCone σ a b) : S.Chron (σ a) (σ b) :=
  ⟨σ, a, b, PW.piece _ h fun _ _ => rfl, rfl, rfl⟩

/-- **Null geodesic beyond a negative surface index: the points of the initial curve are in the
chronological past of the end point.** -/
theorem chron_from_curve {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {b T : ℝ}
    (hb0 : 0 < b) (hbT : b < T) (hsub : Icc 0 T ⊆ I)
    (hnull : ∀ t ∈ Icc 0 T, S.gA γ (vel γ) (vel γ) t = 0)
    (hne : ∀ t ∈ Icc 0 T, vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc 0 T, S.IsFutureVec (γ t) (vel γ t))
    {L : ℝ → E} (hL : S.IsParallelAlong γ L I) (hLk : ∀ t ∈ I, S.gA γ (vel γ) L t = -1)
    {A : ℝ → E} (hA : S.IsParallelAlong γ A I)
    {V₀ V₁ : ℝ → E} (hV₀ : SmoothAlong γ V₀ I) (hV₁ : SmoothAlong γ V₁ I)
    (hp₀ : ∀ t ∈ Icc 0 b, S.gA γ (S.covDA γ V₀) (vel γ) t = 0)
    (hp₁ : ∀ t ∈ Icc b T, S.gA γ (S.covDA γ V₁) (vel γ) t = 0)
    (hjunc : V₀ b = V₁ b) (hend : V₁ T = 0)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ 0 ∈ e.source)
    {β : ℝ → E} (hβ : ContDiffAt ℝ 3 β 0) (hβ0 : β 0 = e (γ 0))
    (hv : rep e γ V₀ 0 = deriv β 0)
    (hz : rep e γ A 0 = deriv (deriv β) 0 + (S.metric e he).Γ (e (γ 0)) (deriv β 0) (deriv β 0))
    (hneg : S.indexA γ V₀ 0 b + S.indexA γ V₁ b T - S.gA γ A (vel γ) 0 < 0) :
    ∃ δ > 0, ∀ s ∈ Ioo 0 δ, S.Chron (e.symm (β s)) (γ T) := by
  classical
  have hT0 : 0 < T := hb0.trans hbT
  have h0I : (0 : ℝ) ∈ I := hsub ⟨le_rfl, hT0.le⟩
  have hvp := hγ.parallel_vel S
  set a := S.gA γ A (vel γ) 0
  have hconstA : ∀ t ∈ I, S.gA γ A (vel γ) t = a := fun t ht =>
    IsParallelAlong.gA_const S hγ hA hvp ht h0I
  set I₀ := S.indexA γ V₀ 0 b
  set I₁ := S.indexA γ V₁ b T
  set c₀ : ℝ := (I₀ + I₁ - a) / T
  have hc₀ : c₀ < 0 := div_neg_of_neg_of_pos hneg hT0
  set c' : ℝ := c₀ + a / T
  set q₀ := S.indexIntegrandA γ V₀
  set q₁ := S.indexIntegrandA γ V₁
  have hq₀c : ∀ t ∈ I, ContinuousAt q₀ t := fun t ht => S.continuousAt_indexIntegrandA hγ hV₀ ht
  have hq₁c : ∀ t ∈ I, ContinuousAt q₁ t := fun t ht => S.continuousAt_indexIntegrandA hγ hV₁ ht
  have hIord : I.OrdConnected := isPreconnected_iff_ordConnected.1 hγ.2.1
  have hint : ∀ q : ℝ → ℝ, (∀ t ∈ I, ContinuousAt q t) → ∀ x ∈ I, ∀ y ∈ I,
      IntervalIntegrable (fun r => c' - q r) volume x y :=
    fun q hq x hx y hy => ContinuousOn.intervalIntegrable fun r hr =>
      (continuousAt_const.sub (hq r (hIord.uIcc_subset hx hy hr))).continuousWithinAt
  have hderiv : ∀ q : ℝ → ℝ, (∀ t ∈ I, ContinuousAt q t) → ∀ x ∈ I, ∀ t ∈ I,
      HasDerivAt (fun t => ∫ r in x..t, (c' - q r)) (c' - q t) t := fun q hq x hx t ht =>
    integral_hasDerivAt_right (hint q hq x hx t ht)
      (ContinuousAt.stronglyMeasurableAtFilter (f := fun r => c' - q r) hγ.1 (fun r hr =>
        continuousAt_const.sub (hq r hr)) t ht) (continuousAt_const.sub (hq t ht))
  have hsmooth : ∀ (V : ℝ → E), SmoothAlong γ V I → ∀ (H x : ℝ), x ∈ I → ∀ t ∈ I,
      ContDiffAt ℝ 3 (fun t => H + ∫ r in x..t, (c' - S.indexIntegrandA γ V r)) t := by
    intro V hV H x hx t ht
    have hqc : ∀ t ∈ I, ContinuousAt (S.indexIntegrandA γ V) t := fun t ht =>
      S.continuousAt_indexIntegrandA hγ hV ht
    have hd := fun t (ht : t ∈ I) => (hderiv _ hqc x hx t ht).const_add H
    have hon : ContDiffOn ℝ 3 (fun t => H + ∫ r in x..t, (c' - S.indexIntegrandA γ V r)) I := by
      rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hγ.1]
      refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine (ContDiffOn.congr (f := fun r => c' - S.indexIntegrandA γ V r) ?_
        fun r hr => (hd r hr).deriv)
      exact fun r hr => (contDiffAt_const.sub
        (S.contDiffAt_indexIntegrandA hγ hV hr)).contDiffWithinAt
    exact hon.contDiffAt (hγ.1.mem_nhds ht)
  have hbI : b ∈ I := hsub ⟨hb0.le, hbT.le⟩
  have hTI : T ∈ I := hsub ⟨hT0.le, le_rfl⟩
  set H₁ : ℝ := ∫ r in (0 : ℝ)..b, (c' - q₀ r)
  set h₀ : ℝ → ℝ := fun t => 0 + ∫ r in (0 : ℝ)..t, (c' - q₀ r)
  set h₁ : ℝ → ℝ := fun t => H₁ + ∫ r in b..t, (c' - q₁ r)
  have hh₀d : ∀ t ∈ I, HasDerivAt h₀ (c' - q₀ t) t := fun t ht =>
    (hderiv q₀ hq₀c 0 h0I t ht).const_add 0
  have hh₁d : ∀ t ∈ I, HasDerivAt h₁ (c' - q₁ t) t := fun t ht =>
    (hderiv q₁ hq₁c b hbI t ht).const_add H₁
  have hh₀s : ∀ t ∈ I, ContDiffAt ℝ 3 h₀ t := hsmooth V₀ hV₀ 0 0 h0I
  have hh₁s : ∀ t ∈ I, ContDiffAt ℝ 3 h₁ t := hsmooth V₁ hV₁ H₁ b hbI
  have hh₀0 : h₀ 0 = 0 := by simp [h₀]
  have hh₀b : h₀ b = h₁ b := by simp [h₀, h₁, H₁]
  have hh₁T : h₁ T = 0 := by
    have e1 : ∫ r in (0 : ℝ)..b, (c' - q₀ r) = c' * b - I₀ := by
      rw [integral_sub intervalIntegrable_const (ContinuousOn.intervalIntegrable fun r hr =>
        (hq₀c r (hIord.uIcc_subset h0I hbI hr)).continuousWithinAt)]
      simp [I₀, indexA, q₀]; ring
    have e2 : ∫ r in b..T, (c' - q₁ r) = c' * (T - b) - I₁ := by
      rw [integral_sub intervalIntegrable_const (ContinuousOn.intervalIntegrable fun r hr =>
        (hq₁c r (hIord.uIcc_subset hbI hTI hr)).continuousWithinAt)]
      simp [I₁, indexA, q₁]; ring
    simp only [h₁, H₁, e1, e2, c', c₀]
    field_simp
    ring
  -- the longitudinal corrections
  set χ : ℝ → ℝ := fun t => 1 - t / T
  have hχ : ContDiff ℝ 3 χ := contDiff_const.sub (contDiff_id.div_const T)
  have hχd : ∀ t, HasDerivAt χ (-(1 / T)) t := fun t => by
    have := ((hasDerivAt_id t).div_const T).const_sub 1
    simpa [χ] using this
  have hLs := IsParallelAlong.smoothAlong S hγ hL
  have hAs := IsParallelAlong.smoothAlong S hγ hA
  have hZs : ∀ hk : ℝ → ℝ, (∀ t ∈ I, ContDiffAt ℝ 3 hk t) →
      SmoothAlong γ (fun t => (-hk t) • L t + χ t • A t) I := fun hk hks =>
    smoothAlong_add (smoothAlong_smul' hLs fun t ht => (hks t ht).neg) (smoothAlong_smul hAs hχ)
  have hZq : ∀ (hk q : ℝ → ℝ), (∀ t ∈ I, HasDerivAt hk (c' - q t) t) → ∀ t ∈ I,
      q t + S.gA γ (S.covDA γ (fun t => (-hk t) • L t + χ t • A t)) (vel γ) t = c₀ := by
    intro hk q hkd t ht
    have hLd := (hLs t ht).differentiableAt (by norm_num)
    have hAd := (hAs t ht).differentiableAt (by norm_num)
    have h1 : S.covDA γ (fun s => (-hk s) • L s) t = (-(c' - q t)) • L t := by
      rw [S.covDA_smul (φ := fun s => -hk s) (hkd t ht).differentiableAt.neg hLd, (hL t ht).2,
        smul_zero, add_zero, (hkd t ht).fun_neg.deriv]
    have h2 : S.covDA γ (fun s => χ s • A s) t = (-(1 / T)) • A t := by
      rw [S.covDA_smul (hχd t).differentiableAt hAd, (hA t ht).2, smul_zero, add_zero,
        (hχd t).deriv]
    have hd1 : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun s => (-hk s) • L s)) t := by
      have : rep (chartAt E (γ t)) γ (fun s => (-hk s) • L s) =
          fun s => (-hk s) • rep (chartAt E (γ t)) γ L s := funext fun s => by simp [rep]
      rw [this]; exact (hkd t ht).differentiableAt.neg.smul hLd
    have hd2 : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun s => χ s • A s)) t := by
      have : rep (chartAt E (γ t)) γ (fun s => χ s • A s) =
          fun s => χ s • rep (chartAt E (γ t)) γ A s := funext fun s => by simp [rep]
      rw [this]; exact (hχd t).differentiableAt.smul hAd
    have hsym := (S.met (γ t)).symm (S.met_mem_U (γ t))
    have hL1 := hLk t ht
    have hA1 := hconstA t ht
    simp only [gA] at hL1 hA1 ⊢
    rw [S.covDA_add hd1 hd2, h1, h2]
    rw [map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, hsym (L t), hL1, hA1]
    simp only [c']
    field_simp
    ring
  set Z₀ : ℝ → E := fun t => (-h₀ t) • L t + χ t • A t
  set Z₁ : ℝ → E := fun t => (-h₁ t) • L t + χ t • A t
  have hZ₀s : SmoothAlong γ Z₀ I := hZs h₀ hh₀s
  have hZ₁s : SmoothAlong γ Z₁ I := hZs h₁ hh₁s
  have hZ₀q : ∀ t ∈ I, q₀ t + S.gA γ (S.covDA γ Z₀) (vel γ) t = c₀ := hZq h₀ q₀ hh₀d
  have hZ₁q : ∀ t ∈ I, q₁ t + S.gA γ (S.covDA γ Z₁) (vel γ) t = c₀ := hZq h₁ q₁ hh₁d
  have hZ₀0 : Z₀ 0 = A 0 := by simp [Z₀, hh₀0, χ]
  have hZb : Z₀ b = Z₁ b := by simp only [Z₀, Z₁, hh₀b]
  have hZT : Z₁ T = 0 := by simp [Z₁, hh₁T, χ, hT0.ne']
  -- the surface piece on `[0, η]`
  obtain ⟨ε, hε, hsubε, hseε⟩ := exists_Ioo_chart hγ.1 h0I (hγ.continuousAt S h0I) hte
  set η : ℝ := min (ε / 2) (b / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hηb : η < b := (min_le_right _ _).trans_lt (by linarith)
  have hγe : ∀ t ∈ Icc 0 η, γ t ∈ e.source := fun t ht =>
    hseε t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx₀U : e (γ 0) ∈ (S.metric e he).U := by rw [S.domain]; exact e.map_source hte
  obtain ⟨D⟩ := LorentzMetric.exists_UNData hx₀U
  obtain ⟨hRs, hR0, hR1, hR2, -⟩ := D.correction hβ hβ0
  set cs := S.surfVar e he γ V₀ Z₀ (cutoff η) (D.corr β)
  have hIcc : ∀ {x y : ℝ}, 0 ≤ x → y ≤ T → Icc x y ⊆ I := fun hx hy t ht =>
    hsub ⟨hx.trans ht.1, ht.2.trans hy⟩
  have hcvS : ∀ t ∈ Icc 0 η, S.ChartVarAt cs γ V₀ Z₀ I t := fun t ht =>
    chartVarAt_surfVar he hγ hV₀ hZ₀s (contDiff_cutoff η) hRs hR0 hR1 hR2
      (hIcc le_rfl (by linarith) ht) (hγe t ht)
  have hcvE₀ : ∀ t ∈ Icc η b, S.ChartVarAt (S.expVar γ V₀ Z₀) γ V₀ Z₀ I t := fun t ht =>
    chartVarAt_expVar hγ hV₀ hZ₀s (hIcc hη.le hbT.le ht)
  have hcvE₁ : ∀ t ∈ Icc b T, S.ChartVarAt (S.expVar γ V₁ Z₁) γ V₁ Z₁ I t := fun t ht =>
    chartVarAt_expVar hγ hV₁ hZ₁s (hIcc hb0.le le_rfl ht)
  have hsub1 : Icc 0 η ⊆ Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : Icc η b ⊆ Icc 0 T := Icc_subset_Icc hη.le hbT.le
  have hsub3 : Icc b T ⊆ Icc 0 T := Icc_subset_Icc hb0.le le_rfl
  have hsub2' : Icc η b ⊆ Icc 0 b := Icc_subset_Icc hη.le le_rfl
  have hsub1' : Icc 0 η ⊆ Icc 0 b := Icc_subset_Icc le_rfl hηb.le
  obtain ⟨δ₁, hδ₁, hE₁⟩ := energy_neg_of_chartVar hγ (fun t ht => hnull t (hsub1 ht)) hcvS
    (fun t ht => hp₀ t (hsub1' ht)) hc₀ fun t ht => hZ₀q t (hIcc le_rfl (by linarith) ht)
  obtain ⟨δ₂, hδ₂, hE₂⟩ := energy_neg_of_chartVar hγ (fun t ht => hnull t (hsub2 ht)) hcvE₀
    (fun t ht => hp₀ t (hsub2' ht)) hc₀ fun t ht => hZ₀q t (hIcc hη.le hbT.le ht)
  obtain ⟨δ₃, hδ₃, hE₃⟩ := energy_neg_of_chartVar hγ (fun t ht => hnull t (hsub3 ht)) hcvE₁
    hp₁ hc₀ fun t ht => hZ₁q t (hIcc hb0.le le_rfl ht)
  obtain ⟨δ₄, hδ₄, hF₁⟩ := future_of_chartVar hγ (hIcc le_rfl (by linarith)) hcvS
    (fun t ht => (hnull t (hsub1 ht)).le) (fun t ht => hne t (hsub1 ht)) fun t ht => hfut t (hsub1 ht)
  obtain ⟨δ₅, hδ₅, hF₂⟩ := future_of_chartVar hγ (hIcc hη.le hbT.le) hcvE₀
    (fun t ht => (hnull t (hsub2 ht)).le) (fun t ht => hne t (hsub2 ht)) fun t ht => hfut t (hsub2 ht)
  obtain ⟨δ₆, hδ₆, hF₃⟩ := future_of_chartVar hγ (hIcc hb0.le le_rfl) hcvE₁
    (fun t ht => (hnull t (hsub3 ht)).le) (fun t ht => hne t (hsub3 ht)) fun t ht => hfut t (hsub3 ht)
  obtain ⟨δ₇, hδ₇, hC₁⟩ := c1_of_chartVar hcvS
  obtain ⟨δ₈, hδ₈, hC₂⟩ := c1_of_chartVar hcvE₀
  obtain ⟨δ₉, hδ₉, hC₃⟩ := c1_of_chartVar hcvE₁
  -- start and junction at `η`
  have hstart := surfVar_start he (cutoff_zero hη) hβ hβ0 D (V := V₀) (Z := Z₀) hv
    (by rw [show rep e γ Z₀ 0 = rep e γ A 0 by simp only [rep, hZ₀0], hz])
  have hjunη : ∀ᶠ s in 𝓝 (0 : ℝ), cs (s, η) = S.expVar γ V₀ Z₀ (s, η) := by
    have hxU : e (γ η) ∈ (S.metric e he).U := by
      rw [S.domain]; exact e.map_source (hγe η ⟨hη.le, le_rfl⟩)
    have hc : ContinuousAt (fun s : ℝ => ((1 : ℝ), (e (γ η),
        s • rep e γ V₀ η + (s ^ 2 / 2) • rep e γ Z₀ η))) 0 := by fun_prop
    have h0 : ((1 : ℝ), (e (γ η), (0 : ℝ) • rep e γ V₀ η + ((0 : ℝ) ^ 2 / 2) • rep e γ Z₀ η)) ∈
        (S.metric e he).flowDom := by
      simpa using (LorentzMetric.flowDom_one_zero hxU).1
    filter_upwards [hc.preimage_mem_nhds (LorentzMetric.isOpen_flowDom.mem_nhds h0)] with s hs
    exact surfVar_eq_expVar he (hγe η ⟨hη.le, le_rfl⟩) (cutoff_eq_zero hη le_rfl) hs
  obtain ⟨δ₀, hδ₀, hδ₀p⟩ := Metric.eventually_nhds_iff.1 (hstart.and hjunη)
  set δ : ℝ := min δ₀ (min (min δ₁ (min δ₂ δ₃)) (min (min δ₄ (min δ₅ δ₆)) (min δ₇ (min δ₈ δ₉))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := hs.1.ne'
  have hle : ∀ δ', δ ≤ δ' → s ∈ Icc (-δ') δ' := fun δ' h =>
    ⟨by linarith [hs.1], (hs.2.le.trans h)⟩
  have hδle : δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ ∧ δ ≤ δ₆ ∧ δ ≤ δ₇ ∧
      δ ≤ δ₈ ∧ δ ≤ δ₉ := by
    simp only [δ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hδle
  have hpiece : ∀ {c : ℝ × ℝ → X} {x y : ℝ}, x < y →
      (∀ t ∈ Icc x y, (s ≠ 0 → S.energyV c (s, t) < 0) ∧ CurveDiffAt (E := E) (fun t => c (s, t)) t) →
      (∀ t ∈ Icc x y, S.energyV c (s, t) ≤ 0 → vel (E := E) (fun t => c (s, t)) t ≠ 0 →
        S.IsFutureVec (c (s, t)) (vel (fun t => c (s, t)) t)) →
      (∀ t ∈ Icc x y, ContinuousAt (fun t => c (s, t)) t ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (c (s, t)) (c (s, t'))) t) →
      S.Chron (c (s, x)) (c (s, y)) := by
    intro c x y hxy hE hF hC
    refine chron_of_piece (σ := fun t => c (s, t)) (S.isPiece_of_futureTimelikeOn hxy
      (fun t ht => ?_) hC)
    have hE' := (hE t ht).1 hs0
    have hv : vel (E := E) (fun t => c (s, t)) t ≠ 0 := fun hz => by
      have : S.energyV c (s, t) = 0 := by simp [energyV, gA, hz]
      linarith
    exact ⟨(hE t ht).2, hE', hF t ht hE'.le hv⟩
  have c1 := hpiece hη (fun t ht => hE₁ s (hle δ₁ h1) t ht) (fun t ht => hF₁ s (hle δ₄ h4) t ht)
    (fun t ht => hC₁ s (hle δ₇ h7) t ht)
  have c2 := hpiece hηb (fun t ht => hE₂ s (hle δ₂ h2) t ht) (fun t ht => hF₂ s (hle δ₅ h5) t ht)
    (fun t ht => hC₂ s (hle δ₈ h8) t ht)
  have c3 := hpiece hbT (fun t ht => hE₃ s (hle δ₃ h3) t ht) (fun t ht => hF₃ s (hle δ₆ h6) t ht)
    (fun t ht => hC₃ s (hle δ₉ h9) t ht)
  have hds : dist s 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_le h0
  obtain ⟨hst, hjη⟩ := hδ₀p hds
  have hjb : S.expVar γ V₀ Z₀ (s, b) = S.expVar γ V₁ Z₁ (s, b) := by
    simp only [expVar, hjunc, hZb]
  have hend' : S.expVar γ V₁ Z₁ (s, T) = γ T := by
    simp only [expVar, hend, hZT, smul_zero, add_zero, S.expS_zero]
  have hst' : cs (s, 0) = e.symm (β s) := hst
  have hjη' : cs (s, η) = S.expVar γ V₀ Z₀ (s, η) := hjη
  rw [hst', hjη'] at c1
  rw [hjb] at c2
  rw [hend'] at c3
  exact c1.trans (c2.trans c3)

end LorentzSpacetime

end SingularityLab.Geometry
