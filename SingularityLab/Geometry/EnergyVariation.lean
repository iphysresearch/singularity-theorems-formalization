import SingularityLab.Geometry.NullFocal

/-!
# SG-02 closeout 7c: second variation of energy, initial curve osculating the surface

`energy_variation`: for the exponential variation `c = expVar γ V Z` of a space-time geodesic over
an arbitrary closed segment `[a,b]` (across charts), the energy
`E(s) = ∫_a^b g(∂_tc, ∂_tc)` satisfies

`E'(0) = 2 [g(V,γ')]_a^b`,  `E''(0) = 2 ( I_{[a,b]}(V) + [g(Z,γ')]_a^b )`.

For the null normal geodesic of a spacelike 2-surface (`surface_energy_variation`), take
`V(0) = Dφ(w)`, `Z(0) = accel(w)` (the covariant acceleration of the surface curve
`s ↦ φ(y₀ + s w)`), `V(b) = Z(b) = 0`: then `E'(0) = 0` and
`E''(0) = 2 ( I(V) − II_k(w,w) )` — exactly the boundary term of `nullFocal_of_index_neg`.  The
initial curve `s ↦ c(s,0)` **osculates the surface curve to second order**
(`surface_osculation`): same point, same velocity and same covariant acceleration at `s = 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- `[g(W, γ')]_a^b = ∫_a^b g(D_tW, γ')` for a smooth field along a space-time geodesic. -/
theorem integral_gA_covDA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {W : ℝ → E}
    (hW : SmoothAlong γ W I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    ∫ t in a..b, S.gA γ (S.covDA γ W) (vel γ) t = S.gA γ W (vel γ) b - S.gA γ W (vel γ) a := by
  have hv := hγ.parallel_vel S
  have hsub' : uIcc a b ⊆ I := by rw [uIcc_of_le hab]; exact hsub
  refine integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
  · have h := S.hasDerivAt_gA (hγ.curveDiffAt S (hsub' ht))
      ((hW t (hsub' ht)).differentiableAt (by norm_num)) (hv t (hsub' ht)).1
    rwa [show S.gA γ W (S.covDA γ (vel γ)) t = 0 by simp [gA, (hv t (hsub' ht)).2], add_zero] at h
  · refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have hvc : ContinuousAt (rep (chartAt E (γ t)) γ (vel γ)) t :=
      (hv t (hsub' ht)).1.continuousAt
    exact (S.continuousAt_gA_of_rep hγ (hsub' ht) (S.continuousAt_rep_covDA hγ hW (hsub' ht))
      hvc).continuousWithinAt

/-- **First and second variation of energy** for the exponential variation, on an arbitrary closed
segment (no chart condition). -/
theorem energy_variation {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) {V Z : ℝ → E} (hV : SmoothAlong γ V I)
    (hZ : SmoothAlong γ Z I) :
    ∃ δ > 0, ∃ E₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun s => ∫ t in a..b, S.energyV (S.expVar γ V Z) (s, t))
        (E₁ s) s) ∧
      E₁ 0 = 2 * (S.gA γ V (vel γ) b - S.gA γ V (vel γ) a) ∧
      HasDerivAt E₁ (2 * (S.indexA γ V a b + (S.gA γ Z (vel γ) b - S.gA γ Z (vel γ) a))) 0 := by
  classical
  set c := S.expVar γ V Z
  have hloc := fun t₁ (ht₁ : t₁ ∈ Icc a b) =>
    S.energyV_derivs hγ (hsub ht₁) (hV t₁ (hsub ht₁)) (hZ t₁ (hsub ht₁))
  choose O hOo hOmem hOI hOC hOcurve hOder using hloc
  set N : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), O t₁ h
  have hNo : IsOpen N := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hOo t₁ h
  have hNC : ∀ q ∈ N, ContDiffAt ℝ 2 (S.energyV c) q := by
    intro q hq
    simp only [N, mem_iUnion] at hq
    obtain ⟨t₁, h, hq⟩ := hq
    exact hOC t₁ h q hq
  have h0N : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ N := fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hOmem t ht⟩⟩
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hNo h0N
  set f : ℝ × ℝ → ℝ := S.energyV c
  have hf1 : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (s, t) := fun s hs t ht =>
    (hNC _ (hδN s hs t ht)).of_le (by norm_num)
  set g : ℝ × ℝ → ℝ := fun q => fderiv ℝ f q (1, 0)
  have hg1 : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g (s, t) := fun s hs t ht =>
    ((hNC _ (hδN s hs t ht)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h0I : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hpt : ∀ t ∈ Icc a b, g (0, t) = 2 * S.gA γ (S.covDA γ V) (vel γ) t ∧
      fderiv ℝ g (0, t) (1, 0) = 2 * (S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t) := by
    intro t ht
    obtain ⟨hD1, hD2⟩ := hOder t ht t (hOmem t ht)
    have hg0 : g (0, t) = deriv (fun s => f (s, t)) 0 :=
      (hasDerivAt_slice_fst ((hf1 0 h0I t ht).differentiableAt one_ne_zero)).deriv.symm
    refine ⟨by rw [hg0]; exact hD1.deriv, ?_⟩
    have h3 : fderiv ℝ g (0, t) (1, 0) = deriv (fun s => g (s, t)) 0 :=
      (hasDerivAt_slice_fst ((hg1 0 h0I t ht).differentiableAt one_ne_zero)).deriv.symm
    have hev : (fun s => g (s, t)) =ᶠ[𝓝 0] fun s => deriv (fun s' => f (s', t)) s :=
      Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) fun s hs =>
        (hasDerivAt_slice_fst ((hf1 s hs t ht).differentiableAt one_ne_zero)).deriv.symm
    rw [h3, hev.deriv_eq, hD2.deriv]
  refine ⟨δ, hδ, fun s => ∫ t in a..b, g (s, t),
    fun s hs => hasDerivAt_integral_param hab hf1 hs, ?_, ?_⟩
  · simp only
    rw [integral_congr (g := fun t => 2 * S.gA γ (S.covDA γ V) (vel γ) t) fun t ht =>
      (hpt t (by rwa [uIcc_of_le hab] at ht)).1, intervalIntegral.integral_const_mul,
      S.integral_gA_covDA hγ hV hab hsub]
  · have hL₁ := hasDerivAt_integral_param hab hg1 (s₀ := 0) ⟨by linarith, by linarith⟩
    convert hL₁ using 1
    rw [integral_congr (g := fun t => 2 * (S.indexIntegrandA γ V t +
      S.gA γ (S.covDA γ Z) (vel γ) t)) fun t ht => (hpt t (by rwa [uIcc_of_le hab] at ht)).2,
      intervalIntegral.integral_const_mul]
    have hsub' : uIcc a b ⊆ I := by rw [uIcc_of_le hab]; exact hsub
    have hi1 : IntervalIntegrable (S.indexIntegrandA γ V) volume a b :=
      ContinuousOn.intervalIntegrable fun t ht =>
        (S.continuousAt_indexIntegrandA hγ hV (hsub' ht)).continuousWithinAt
    have hi2 : IntervalIntegrable (fun t => S.gA γ (S.covDA γ Z) (vel γ) t) volume a b :=
      ContinuousOn.intervalIntegrable fun t ht =>
        (S.continuousAt_gA_of_rep hγ (hsub' ht) (S.continuousAt_rep_covDA hγ hZ (hsub' ht))
          ((hγ.parallel_vel S) t (hsub' ht)).1.continuousAt).continuousWithinAt
    rw [integral_add hi1 hi2, S.integral_gA_covDA hγ hZ hab hsub]
    rfl

/-- Two curves through the same point whose chart velocities agree at `0` and whose chart
covariant accelerations agree at `0` have the same velocity and the same `D_s σ'` at `0`. -/
theorem vel_covDA_eq_of_chart {σ τ : ℝ → X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hστ : σ 0 = τ 0) (hσ0 : σ 0 ∈ e.source) (hσd : CurveDiffAt (E := E) σ 0)
    (hτd : CurveDiffAt (E := E) τ 0) {A B : ℝ → E} {a b : E}
    (hA : rep e σ (vel σ) =ᶠ[𝓝 0] A) (hB : rep e τ (vel τ) =ᶠ[𝓝 0] B) (hAB : A 0 = B 0)
    (hAd : HasDerivAt A a 0) (hBd : HasDerivAt B b 0)
    (hcov : a + (S.metric e he).Γ (e (σ 0)) (A 0) (A 0) =
      b + (S.metric e he).Γ (e (σ 0)) (B 0) (B 0)) :
    vel (E := E) σ 0 = vel (E := E) τ 0 ∧ S.covDA σ (vel σ) 0 = S.covDA τ (vel τ) 0 := by
  have hτ0 : τ 0 ∈ e.source := hστ ▸ hσ0
  have hinj := trD_injective (chart_mem_atlas E (σ 0)) he (mem_chart_source E (σ 0)) hσ0
  have hdσ : DifferentiableAt ℝ (rep (chartAt E (σ 0)) σ (vel σ)) 0 :=
    differentiableAt_rep hσd he (chart_mem_atlas E _) hσ0 (mem_chart_source E _)
      (hAd.differentiableAt.congr_of_eventuallyEq hA)
  have hdτ : DifferentiableAt ℝ (rep (chartAt E (τ 0)) τ (vel τ)) 0 :=
    differentiableAt_rep hτd he (chart_mem_atlas E _) hτ0 (mem_chart_source E _)
      (hBd.differentiableAt.congr_of_eventuallyEq hB)
  have hc1 : rep e σ (S.covDA σ (vel σ)) 0 = a + (S.metric e he).Γ (e (σ 0)) (A 0) (A 0) := by
    rw [S.rep_covDA hσd hdσ he hσ0, LorentzMetric.covD, hA.deriv_eq, hAd.deriv,
      deriv_chart hσd he hσ0, hA.self_of_nhds]
  have hc2 : rep e τ (S.covDA τ (vel τ)) 0 = b + (S.metric e he).Γ (e (σ 0)) (B 0) (B 0) := by
    rw [S.rep_covDA hτd hdτ he hτ0, LorentzMetric.covD, hB.deriv_eq, hBd.deriv,
      deriv_chart hτd he hτ0, hB.self_of_nhds, hστ]
  refine ⟨hinj ?_, hinj ?_⟩
  · have h := hA.self_of_nhds.trans (hAB.trans hB.self_of_nhds.symm)
    simp only [rep] at h
    rwa [← hστ] at h
  · have h := hc1.trans (hcov.trans hc2.symm)
    simp only [rep] at h
    rwa [← hστ] at h

section surface

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂} {u : Fin 2 → F₂} {l : ℝ → E}
  {f : Fin 2 → ℝ → E}

/-- **Second variation of energy, initial curve osculating the surface** (to second order, see
`surface_osculation`; it need not lie on the surface): for `V(0) = Dφ(w)`,
`Z(0) = accel(w)`, `V(b) = Z(b) = 0`, `E'(0) = 0` and `E''(0) = 2(I(V) − II_k(w,w))`. -/
theorem ScreenData.surface_energy_variation (hD : S.ScreenData P y₀ u l f) {b : ℝ} (hb0 : 0 < b)
    (hsub : Icc 0 b ⊆ S.normalDom P y₀) {V Z : ℝ → E}
    (hVs : SmoothAlong (S.normalGeod P y₀) V (S.normalDom P y₀))
    (hZs : SmoothAlong (S.normalGeod P y₀) Z (S.normalDom P y₀)) {w : F₂}
    (hV0 : rep e (S.normalGeod P y₀) V 0 = fderiv ℝ P.φ y₀ w)
    (hZ0 : rep e (S.normalGeod P y₀) Z 0 = P.accel y₀ w) (hVb : V b = 0) (hZb : Z b = 0) :
    ∃ δ > 0, ∃ E₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt
        (fun s => ∫ t in (0 : ℝ)..b, S.energyV (S.expVar (S.normalGeod P y₀) V Z) (s, t)) (E₁ s) s) ∧
      E₁ 0 = 0 ∧
      HasDerivAt E₁ (2 * (S.indexA (S.normalGeod P y₀) V 0 b - P.secondFF y₀ w w)) 0 := by
  have hy₀ := hD.mem
  obtain ⟨δ, hδ, E₁, hE, hE0, hE1⟩ := S.energy_variation (S.normalGeod_isGeodesic P y₀) hb0.le hsub
    hVs hZs
  obtain ⟨-, -, -, hvel⟩ := S.normalGeod_zero P hy₀
  have hsym := (S.metric e he).symm (P.mem_U y₀ hy₀)
  have hVvel0 : S.gA (S.normalGeod P y₀) V (vel (S.normalGeod P y₀)) 0 = 0 := by
    rw [ScreenData.gA0 S hD, hV0, hvel, hsym]; exact P.normal y₀ hy₀ w
  have hZvel0 : S.gA (S.normalGeod P y₀) Z (vel (S.normalGeod P y₀)) 0 = P.secondFF y₀ w w := by
    rw [ScreenData.gA0 S hD, hZ0, hvel, hsym]; rfl
  have hVb' : S.gA (S.normalGeod P y₀) V (vel (S.normalGeod P y₀)) b = 0 := by simp [gA, hVb]
  have hZb' : S.gA (S.normalGeod P y₀) Z (vel (S.normalGeod P y₀)) b = 0 := by simp [gA, hZb]
  refine ⟨δ, hδ, E₁, hE, by rw [hE0, hVb', hVvel0]; ring, ?_⟩
  rw [hZb', hZvel0] at hE1
  convert hE1 using 2; ring

/-- **The initial curve of the variation osculates the surface to second order**: the curves
`s ↦ c(s,0)` (`c = expVar γ V Z`, `V(0) = Dφ w`, `Z(0) = accel(w)`) and `s ↦ φ(y₀ + s w)` have
the same point, velocity and covariant acceleration at `s = 0`. -/
theorem ScreenData.surface_osculation (hD : S.ScreenData P y₀ u l f) {V Z : ℝ → E} {w : F₂}
    (hV0 : rep e (S.normalGeod P y₀) V 0 = fderiv ℝ P.φ y₀ w)
    (hZ0 : rep e (S.normalGeod P y₀) Z 0 = P.accel y₀ w) :
    S.expVar (S.normalGeod P y₀) V Z (0, 0) = e.symm (P.φ (y₀ + (0 : ℝ) • w)) ∧
    vel (E := E) (fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0)) 0 =
      vel (fun s => e.symm (P.φ (y₀ + s • w))) 0 ∧
    S.covDA (fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0))
        (vel fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0)) 0 =
      S.covDA (fun s => e.symm (P.φ (y₀ + s • w))) (vel fun s => e.symm (P.φ (y₀ + s • w))) 0 := by
  have hy₀ := hD.mem
  have hγ := S.normalGeod_isGeodesic P y₀
  obtain ⟨h0, hsrc, hpos, -⟩ := S.normalGeod_zero P hy₀
  set γ := S.normalGeod P y₀
  have hγ0 : γ 0 = e.symm (P.φ y₀) := by rw [← hpos, e.left_inv hsrc]
  -- the surface curve, read in the chart `e`
  set σ₂ : ℝ → X := fun s => e.symm (P.φ (y₀ + s • w))
  have hline : ∀ᶠ s in 𝓝 (0 : ℝ), y₀ + s • w ∈ P.V := P.eventually_line hy₀ w
  have hσ₂e : (fun s => e (σ₂ s)) =ᶠ[𝓝 0] fun s => P.φ (y₀ + s • w) :=
    hline.mono fun s hs => e.right_inv (S.φ_mem_target P hs)
  have hσ₂s : σ₂ 0 = γ 0 := by simp [σ₂, hγ0]
  have hσ₂src : ∀ᶠ s in 𝓝 (0 : ℝ), σ₂ s ∈ e.source :=
    hline.mono fun s hs => e.map_target (S.φ_mem_target P hs)
  have hφ2 : ContDiffAt ℝ 2 P.φ y₀ := (P.contDiffAt_φ hy₀).of_le (WithTop.coe_le_coe.2 le_top)
  have hlineD : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y₀ + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add y₀
  have hφd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => P.φ (y₀ + s • w))
      (fderiv ℝ P.φ (y₀ + s • w) w) s := by
    filter_upwards [hline] with s hs
    exact ((P.contDiffAt_φ hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hlineD s)
  have hφdd : HasDerivAt (fun s : ℝ => fderiv ℝ P.φ (y₀ + s • w) w)
      (fderiv ℝ (fderiv ℝ P.φ) y₀ w w) 0 := by
    have hd := (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hlineD 0) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    simpa using this
  have hσ₂c : ContinuousAt σ₂ 0 := by
    have h1 : ContinuousAt (fun s : ℝ => P.φ (y₀ + s • w)) 0 := hφd.self_of_nhds.continuousAt
    have hφt : P.φ (y₀ + (0 : ℝ) • w) ∈ e.target := by simpa using S.φ_mem_target P hy₀
    exact ContinuousAt.comp (g := e.symm) (f := fun s : ℝ => P.φ (y₀ + s • w)) (x := 0)
      (e.continuousAt_symm hφt) h1
  have hσ₂d : ∀ᶠ s in 𝓝 (0 : ℝ), CurveDiffAt (E := E) σ₂ s := by
    have hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt σ₂ s := by
      filter_upwards [hline] with s hs
      have h1 : ContinuousAt (fun s : ℝ => P.φ (y₀ + s • w)) s :=
        ((P.contDiffAt_φ hs).continuousAt).comp (f := fun s : ℝ => y₀ + s • w) (x := s)
          (hlineD s).continuousAt
      exact ContinuousAt.comp (g := e.symm) (f := fun s : ℝ => P.φ (y₀ + s • w)) (x := s)
        (e.continuousAt_symm (S.φ_mem_target P hs)) h1
    filter_upwards [hc, hσ₂src, hσ₂e.eventuallyEq_nhds, hφd] with s hs1 hs2 hs3 hs4
    exact curveDiffAt_of_chart hs1 he hs2 ((hs4.congr_of_eventuallyEq hs3).differentiableAt)
  -- velocity of `σ₂` in the chart
  have hrepσ₂ : rep e σ₂ (vel σ₂) =ᶠ[𝓝 0] fun s => fderiv ℝ P.φ (y₀ + s • w) w := by
    filter_upwards [hσ₂d, hσ₂src, hσ₂e.eventuallyEq_nhds, hφd] with s hs1 hs2 hs3 hs4
    rw [← deriv_chart hs1 he hs2, hs3.deriv_eq, hs4.deriv]
  -- the initial curve of the variation, read in the chart `e`
  set x := e (γ 0)
  set v := rep e γ V 0
  set z := rep e γ Z 0
  have hx : x ∈ (S.metric e he).U := by rw [S.domain]; exact e.map_source hsrc
  set σ₁ : ℝ → X := fun s => S.expVar γ V Z (s, 0)
  have hσ₁def : ∀ s, σ₁ s = S.expS (γ 0) (s • V 0 + (s ^ 2 / 2) • Z 0) := fun s => rfl
  have hrepw : ∀ s : ℝ, trD (chartAt E (γ 0)) e (γ 0) (s • V 0 + (s ^ 2 / 2) • Z 0) =
      s • v + (s ^ 2 / 2) • z := fun s => by simp [v, z, rep, map_add, map_smul]
  obtain ⟨hsc1, hsc2, hsc3⟩ := LorentzMetric.scurve (M := S.metric e he) hx v z
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ((1 : ℝ), (x, s • v + (s ^ 2 / 2) • z)) ∈ (S.metric e he).flowDom := by
    have hc : ContinuousAt (fun s : ℝ => (x, s • v + (s ^ 2 / 2) • z)) 0 :=
      continuousAt_const.prodMk (by fun_prop)
    have h0 : (fun s : ℝ => (x, s • v + (s ^ 2 / 2) • z)) 0 = (x, 0) := by simp
    exact Filter.Tendsto.eventually (p := fun q => ((1 : ℝ), q) ∈ (S.metric e he).flowDom) hc
      (by rw [h0]; exact LorentzMetric.expC_nhds (M := S.metric e he) hx)
  have hσ₁ch : ∀ᶠ s in 𝓝 (0 : ℝ), σ₁ s ∈ e.source ∧
      e (σ₁ s) = (S.metric e he).expC x (s • v + (s ^ 2 / 2) • z) := by
    filter_upwards [hdom] with s hs
    rw [← hrepw] at hs
    obtain ⟨-, h2, h3⟩ := S.expS_chart he hsrc hs
    rw [hrepw] at h3
    exact ⟨h2, h3⟩
  have hσ₁e : (fun s => e (σ₁ s)) =ᶠ[𝓝 0] fun s => (S.metric e he).expC x (s • v + (s ^ 2 / 2) • z) :=
    hσ₁ch.mono fun s hs => hs.2
  have hσ₁d : ∀ᶠ s in 𝓝 (0 : ℝ), CurveDiffAt (E := E) σ₁ s := by
    filter_upwards [hσ₁ch.eventually_nhds, hdom, hsc2] with s hs hds hs4
    have hev : σ₁ =ᶠ[𝓝 s] fun s => e.symm ((S.metric e he).expC x (s • v + (s ^ 2 / 2) • z)) :=
      hs.mono fun r hr => by beta_reduce; rw [← hr.2, e.left_inv hr.1]
    have htgt : (S.metric e he).expC x (s • v + (s ^ 2 / 2) • z) ∈ e.target := by
      rw [← S.domain e he]; exact LorentzMetric.expC_mem_U (M := S.metric e he) hds
    have hc : ContinuousAt σ₁ s :=
      (ContinuousAt.comp (g := e.symm) (f := fun s : ℝ => (S.metric e he).expC x (s • v + (s ^ 2 / 2) • z))
        (x := s) (e.continuousAt_symm htgt) hs4.continuousAt).congr hev.symm
    have hee : (fun s => e (σ₁ s)) =ᶠ[𝓝 s] fun s => (S.metric e he).expC x (s • v + (s ^ 2 / 2) • z) :=
      hs.mono fun r hr => hr.2
    exact curveDiffAt_of_chart hc he hs.self_of_nhds.1
      ((hs4.congr_of_eventuallyEq hee).differentiableAt)
  have hrepσ₁ : rep e σ₁ (vel σ₁) =ᶠ[𝓝 0]
      fun s => fderiv ℝ ((S.metric e he).expC x) (s • v + (s ^ 2 / 2) • z) (v + s • z) := by
    filter_upwards [hσ₁d, hσ₁ch, hσ₁e.eventuallyEq_nhds, hsc2] with s hs1 hs2 hs3 hs4
    rw [← deriv_chart hs1 he hs2.1, hs3.deriv_eq, hs4.deriv]
  have hσ₁0 : σ₁ 0 = γ 0 := by rw [hσ₁def]; simp [S.expS_zero]
  have hA0 : fderiv ℝ ((S.metric e he).expC x) ((0 : ℝ) • v + ((0 : ℝ) ^ 2 / 2) • z) (v + (0 : ℝ) • z) = v :=
    hsc2.self_of_nhds.unique hsc1
  have hx' : x = P.φ y₀ := hpos
  have hσ₂0 : σ₂ 0 = γ 0 := hσ₂s
  obtain ⟨h1, h2⟩ := S.vel_covDA_eq_of_chart he (hσ₁0.trans hσ₂0.symm) (by rw [hσ₁0]; exact hsrc)
    hσ₁d.self_of_nhds hσ₂d.self_of_nhds hrepσ₁ hrepσ₂ (by rw [hA0]; simpa [v] using hV0) hsc3 hφdd
    (by
      rw [hA0, hσ₁0]
      simp only [zero_smul, add_zero]
      change -(S.metric e he).Γ x v v + z + (S.metric e he).Γ x v v = _ + (S.metric e he).Γ x _ _
      rw [show z = P.accel y₀ w from hZ0, show v = fderiv ℝ P.φ y₀ w from hV0, hx', LorentzMetric.NullNormalPatch.accel]
      abel)
  exact ⟨hσ₁0.trans hσ₂0.symm, h1, h2⟩

end surface

end LorentzSpacetime

end SingularityLab.Geometry
