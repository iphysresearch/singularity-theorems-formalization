import SingularityLab.Geometry.SG40Spec
import SingularityLab.Geometry.SG39Main

/-!
# SG-40 general proofs, part 1: G36a (fixed-`t` chart regularity of the actual SG-35 family)

Generic lemmas: `C²` from two derivatives with a continuous second derivative; transfer of the
fixed-`t` regularity of a chart-`c₀` reading to any atlas chart through the smooth transition;
`C²` of a chart Jacobi field along a chart geodesic (no `C²` of `exp` is used: only the SG-23 radial
Jacobi field and the geodesic equation of the `s`-curves).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### `C²` from derivative data -/

theorem c2_of_deriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f₁ f₂ : ℝ → F}
    {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt f (f₁ s) s)
    (h2 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt f₁ (f₂ s) s) (h3 : ContinuousOn f₂ (Ioo (-ρ) ρ)) :
    ContDiffAt ℝ 2 f 0 := by
  have hO : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have hc1 : ContDiffOn ℝ 1 f₁ (Ioo (-ρ) ρ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun s hs => (h2 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.2 h3).congr fun s hs => (h2 s hs).deriv
  have hc2 : ContDiffOn ℝ 2 f (Ioo (-ρ) ρ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hc1.congr fun s hs => (h1 s hs).deriv
  exact hc2.contDiffAt (Ioo_mem_nhds (by linarith) hρ)

/-- The line `s ↦ (s, t)` tends to `(0, t)`. -/
theorem line_tendsto (t : ℝ) :
    Tendsto (fun s : ℝ => ((s, t) : ℝ × ℝ)) (𝓝 0) (𝓝 ((0 : ℝ), t)) :=
  (Continuous.prodMk continuous_id continuous_const).continuousAt.tendsto

/-! ### Transfer of fixed-`t` regularity through a smooth transition -/

theorem transfer_regular {c₀ e : OpenPartialHomeomorph X E} (hc₀ : c₀ ∈ atlas E X)
    (he : e ∈ atlas E X) {F : ℝ → ℝ → X} {Φ U : ℝ → ℝ → E} {t : ℝ}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℝ), t), F p.1 p.2 = c₀.symm (Φ p.1 p.2) ∧ Φ p.1 p.2 ∈ c₀.target)
    (hΦc : ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (0, t)) (hF0 : F 0 t ∈ e.source)
    (hΦ2 : ContDiffAt ℝ 2 (fun s => Φ s t) 0)
    (hΦt : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => Φ s r) (U s t) t)
    (hU2 : ContDiffAt ℝ 2 (fun s => U s t) 0) :
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), F p.1 p.2 ∈ e.source) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (F s r)) t) ∧
    ContDiffAt ℝ 2 (fun s => e (F s t)) 0 ∧ ContDiffAt ℝ 2 (fun s => famVelRead e F (s, t)) 0 := by
  set ψ := transition c₀ e with hψdef
  have hψc : ContDiffOn ℝ (⊤ : ℕ∞) ψ ψ.source := (transition_contDiffOn hc₀ he).1
  have hψeq : ∀ y, ψ y = e (c₀.symm y) := fun y => rfl
  have hsrc : ∀ y, y ∈ ψ.source ↔ y ∈ c₀.target ∧ c₀.symm y ∈ e.source := fun y => by
    simp [hψdef, transition]
  have hF00 := hF.self_of_nhds
  have hy₀ : Φ 0 t ∈ ψ.source := (hsrc _).2 ⟨hF00.2, hF00.1 ▸ hF0⟩
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), t), Φ p.1 p.2 ∈ ψ.source :=
    hΦc.preimage_mem_nhds (ψ.open_source.mem_nhds hy₀)
  have hall : ∀ᶠ p in 𝓝 ((0 : ℝ), t), F p.1 p.2 = c₀.symm (Φ p.1 p.2) ∧ Φ p.1 p.2 ∈ ψ.source :=
    hF.and hev |>.mono fun p hp => ⟨hp.1.1, hp.2⟩
  have hcurry : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t,
      F s r = c₀.symm (Φ s r) ∧ Φ s r ∈ ψ.source := by
    have h := hall
    rw [nhds_prod_eq] at h
    exact h.curry
  have hψd : ∀ y ∈ ψ.source, HasFDerivAt ψ (fderiv ℝ ψ y) y := fun y hy =>
    ((hψc.contDiffAt (ψ.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  -- the slice derivative
  have hslice : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => e (F s r)) (fderiv ℝ ψ (Φ s t) (U s t)) t := by
    filter_upwards [hcurry, hΦt] with s hs hd
    have hst := hs.self_of_nhds
    have h := (hψd _ hst.2).comp_hasDerivAt t hd
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hs] with r hr
    rw [hr.1, ← hψeq]
    rfl
  refine ⟨?_, hslice.mono fun s hs => hs.differentiableAt, ?_, ?_⟩
  · filter_upwards [hall] with p hp
    rw [hp.1]; exact ((hsrc _).1 hp.2).2
  · have hcomp : ContDiffAt ℝ 2 (fun s => ψ (Φ s t)) 0 :=
      ((hψc.contDiffAt (ψ.open_source.mem_nhds hy₀)).of_le (WithTop.coe_le_coe.2 le_top)).comp
        (f := fun s => Φ s t) 0 hΦ2
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(line_tendsto t).eventually hall] with s hs
    show e (F s t) = ψ (Φ s t)
    rw [hs.1]; rfl
  · have hD : ContDiffAt ℝ 2 (fun y => fderiv ℝ ψ y) (Φ 0 t) :=
      (hψc.fderiv_of_isOpen ψ.open_source (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (ψ.open_source.mem_nhds hy₀)
    have hcomp : ContDiffAt ℝ 2 (fun s => fderiv ℝ ψ (Φ s t) (U s t)) 0 :=
      (hD.comp (f := fun s => Φ s t) 0 hΦ2).clm_apply hU2
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hslice] with s hs
    exact hs.deriv

/-! ### `C²` of a chart Jacobi field -/

set_option maxHeartbeats 1000000 in
theorem jacobi_c2 (M : LorentzMetricC2 E) {x J : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h0 : (0 : ℝ) ∈ K) (hx : M.IsGeodesic x K) (hJ : M.IsJacobiField x J K) :
    ContDiffAt ℝ 2 J 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK 0 h0
  have hsub : Ioo (-ρ) ρ ⊆ K := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have hsys := fun s (hs : s ∈ Ioo (-ρ) ρ) => hJ.hasDerivAt_sys (hsub hs)
  have h1 : ∀ s ∈ Ioo (-ρ) ρ,
      HasDerivAt J (M.covD x J s - M.Γ (x s) (deriv x s) (J s)) s := fun s hs => (hsys s hs).1
  have hΓx : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun r => M.Γ (x r))
      (fderiv ℝ M.Γ (x s) (deriv x s)) s := fun s hs =>
    ((M.differentiableAt_Γ (hx.mem_U s (hsub hs))).hasFDerivAt).comp_hasDerivAt s
      (hx.hasDerivAt s (hsub hs))
  have h2 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun r => M.covD x J r - M.Γ (x r) (deriv x r) (J r))
      ((-M.riem (x s) (J s) (deriv x s) (deriv x s) - M.Γ (x s) (deriv x s) (M.covD x J s)) -
        ((fderiv ℝ M.Γ (x s) (deriv x s) (deriv x s) +
            M.Γ (x s) (-M.Γ (x s) (deriv x s) (deriv x s))) (J s) +
          M.Γ (x s) (deriv x s) (M.covD x J s - M.Γ (x s) (deriv x s) (J s)))) s := fun s hs =>
    (hsys s hs).2.sub (((hΓx s hs).clm_apply (hx.hasDerivAt_deriv s (hsub hs))).clm_apply (h1 s hs))
  have cx : ContinuousOn x (Ioo (-ρ) ρ) := fun s hs =>
    (hx.hasDerivAt s (hsub hs)).continuousAt.continuousWithinAt
  have cx' : ContinuousOn (deriv x) (Ioo (-ρ) ρ) := fun s hs =>
    (hx.hasDerivAt_deriv s (hsub hs)).continuousAt.continuousWithinAt
  have cJ : ContinuousOn J (Ioo (-ρ) ρ) := fun s hs => (h1 s hs).continuousAt.continuousWithinAt
  have cP : ContinuousOn (M.covD x J) (Ioo (-ρ) ρ) := fun s hs =>
    (hsys s hs).2.continuousAt.continuousWithinAt
  have hxat : ∀ s ∈ Ioo (-ρ) ρ, ContinuousAt x s := fun s hs =>
    (hx.hasDerivAt s (hsub hs)).continuousAt
  have cΓ : ContinuousOn (fun s => M.Γ (x s)) (Ioo (-ρ) ρ) := fun s hs =>
    ((M.continuousAt_Γ (hx.mem_U s (hsub hs))).comp (hxat s hs)).continuousWithinAt
  have cDΓ : ContinuousOn (fun s => fderiv ℝ M.Γ (x s)) (Ioo (-ρ) ρ) := fun s hs =>
    ((M.continuousAt_fderiv_Γ (hx.mem_U s (hsub hs))).comp (hxat s hs)).continuousWithinAt
  have cR : ContinuousOn (fun s => M.riem (x s) (J s) (deriv x s) (deriv x s)) (Ioo (-ρ) ρ) := by
    have hm : ContinuousOn (fun s => (x s, J s, deriv x s, deriv x s)) (Ioo (-ρ) ρ) :=
      cx.prodMk (cJ.prodMk (cx'.prodMk cx'))
    have h := M.continuousOn_riem.comp hm fun s hs => ⟨hx.mem_U s (hsub hs), mem_univ _⟩
    simpa only [Function.comp_def] using h
  have cA : ContinuousOn (fun s => M.Γ (x s) (deriv x s)) (Ioo (-ρ) ρ) := cΓ.clm_apply cx'
  have cf₁ : ContinuousOn (fun s => M.covD x J s - M.Γ (x s) (deriv x s) (J s)) (Ioo (-ρ) ρ) :=
    cP.sub (cA.clm_apply cJ)
  have cB : ContinuousOn (fun s => fderiv ℝ M.Γ (x s) (deriv x s) (deriv x s) +
      M.Γ (x s) (-M.Γ (x s) (deriv x s) (deriv x s))) (Ioo (-ρ) ρ) :=
    ((cDΓ.clm_apply cx').clm_apply cx').add (cΓ.clm_apply (cA.clm_apply cx').neg)
  have h3 := (cR.neg.sub (cA.clm_apply cP)).sub ((cB.clm_apply cJ).add (cA.clm_apply cf₁))
  exact c2_of_deriv2 hρ h1 h2 h3

/-! ### The radial pieces: fixed-`t` regularity in any chart -/

set_option maxHeartbeats 1000000 in
theorem radial_regular (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), S.radialVar γ V p.1 p.2 ∈ e.source) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => e (S.radialVar γ V s r))
      (rep e (S.radialCurve γ V t) (S.radialU γ V t) s) t) ∧
    ContDiffAt ℝ 2 (fun s => e (S.radialVar γ V s t)) 0 ∧
    ContDiffAt ℝ 2 (fun s => rep e (S.radialCurve γ V t) (S.radialU γ V t) s) 0 := by
  obtain ⟨ε, hε, hsub⟩ := exists_Icc_nhds hγ.1 ht
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFam, hJac, -, -⟩ :=
    radialSecondVariation S γ I V (t - ε) (t + ε) hγ (by linarith) hsub hV
  have htLR : t ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hbox : Ioo (-η) η ×ˢ Ioo L R ∈ 𝓝 ((0 : ℝ), t) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) hη) (Ioo_mem_nhds htLR.1 htLR.2)
  have hc0 : ContinuousAt (fun p : ℝ × ℝ => S.radialVar γ V p.1 p.2) ((0 : ℝ), t) :=
    hFam.2.1.continuousAt hbox
  have h00 : S.radialVar γ V 0 t = γ t := (hFam.1 t htLR).2.2.2.1
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), S.radialVar γ V p.1 p.2 ∈ e.source :=
    hc0.preimage_mem_nhds (e.open_source.mem_nhds (h00 ▸ hte))
  refine ⟨h1, ?_, ?_, ?_⟩
  · filter_upwards [(line_tendsto t).eventually h1, Ioo_mem_nhds (by linarith : -η < 0) hη]
      with s hs hsη
    exact (hJac.2.2.1 e he s hsη t htLR hs).fst
  · obtain ⟨ε₁, hε₁, hK1, -, -⟩ := joinCorr_props S (γ := γ) (τ := t) he hte V
    set qc : ℝ → E := fun r => e (S.radialVar γ V r t) with hqc
    have cq : ContinuousOn qc (Ioo (-ε₁) ε₁) := fun s hs =>
      (hK1 s hs).2.2.1.continuousAt.continuousWithinAt
    have cq' : ContinuousOn (deriv qc) (Ioo (-ε₁) ε₁) := fun s hs =>
      (hK1 s hs).2.2.2.continuousAt.continuousWithinAt
    have cΓ := (S.metric e he).contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s hs).2.1
    exact c2_of_deriv2 hε₁ (fun s hs => (hK1 s hs).2.2.1) (fun s hs => (hK1 s hs).2.2.2)
      ((cΓ.clm_apply cq').clm_apply cq').neg
  · set α := S.radialCurve γ V t with hα
    have hαgeo : S.IsSpacetimeGeodesic α (Ioo (-η) η) := (hFam.1 t htLR).2.2.1
    have hα0 : α 0 ∈ e.source := by rw [hα]; show S.radialVar γ V 0 t ∈ e.source; rw [h00]; exact hte
    have hαc : ContinuousAt α 0 := hαgeo.continuousAt S ⟨by linarith, hη⟩
    have hK : α ⁻¹' e.source ∩ Ioo (-η) η ∈ 𝓝 (0 : ℝ) :=
      inter_mem (hαc.preimage_mem_nhds (e.open_source.mem_nhds hα0)) (Ioo_mem_nhds (by linarith) hη)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hK
    have hsub' : Ioo (-ρ) ρ ⊆ α ⁻¹' e.source ∩ Ioo (-η) η := fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
    have hKI : Ioo (-ρ) ρ ⊆ Ioo (-η) η := fun s hs => (hsub' hs).2
    have hKe : ∀ s ∈ Ioo (-ρ) ρ, α s ∈ e.source := fun s hs => (hsub' hs).1
    have hJ : S.IsJacobiAlong α (S.radialU γ V t) (Ioo (-ρ) ρ) := fun s hs =>
      (hJac.1 t htLR) s (hKI hs)
    have hJF := (S.isJacobiAlong_iff_chart hαgeo isOpen_Ioo hKI he hKe).1 hJ
    have hgeo := hαgeo.chart S he isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      hKI hKe
    exact jacobi_c2 _ isOpen_Ioo ⟨by linarith, hρ⟩ hgeo hJF

/-! ### The head piece: chart-`c₀` data -/

set_option maxHeartbeats 1000000 in
theorem head_regular (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀)) (hτ : 0 < τ)
    (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    ∃ U : ℝ → ℝ → E,
      ContinuousAt (fun p : ℝ × ℝ => headRead S σ ℓ u₀ w V τ p.1 p.2) (0, t) ∧
      ContDiffAt ℝ 2 (fun s => headRead S σ ℓ u₀ w V τ s t) 0 ∧
      (∀ s, HasDerivAt (fun r => headRead S σ ℓ u₀ w V τ s r) (U s t) t) ∧
      ContDiffAt ℝ 2 (fun s => U s t) 0 ∧
      headRead S σ ℓ u₀ w V τ 0 t = chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t) := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIccD : Icc 0 τ ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hτD
  have htD : t ∈ normalDom S σ ℓ u₀ := hIccD (Ioo_subset_Icc_self ht)
  have hGgeo : (S.metric c hc).IsGeodesic (fun r => c (γ r)) (Ioo 0 τ) :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨t, ht⟩
      (fun r hr => hIccD (Ioo_subset_Icc_self hr)) (fun r hr => hsrc r (Ioo_subset_Icc_self hr))
  have hVc : ContDiffAt ℝ 1 (rep c γ V) t :=
    (S.contDiffAt_radialZeta hγ hV hc htD (hsrc t (Ioo_subset_Icc_self ht))).snd
  obtain ⟨ρ₀, hρ₀, hK0, hK0c, hK00, -⟩ := startCorr_props S hσ w
  have hK₀2 : ContDiffAt ℝ 2 (startCorr (E := E) σ u₀ w) 0 :=
    c2_of_deriv2 hρ₀ (fun s hs => (hK0 s hs).2.1) (fun s hs => (hK0 s hs).2.2) hK0c
  obtain ⟨ε₁, hε₁, hK1, -, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqc
  have cq : ContinuousOn qc (Ioo (-ε₁) ε₁) := fun s hs =>
    (hK1 s hs).2.2.1.continuousAt.continuousWithinAt
  have cq' : ContinuousOn (deriv qc) (Ioo (-ε₁) ε₁) := fun s hs =>
    (hK1 s hs).2.2.2.continuousAt.continuousWithinAt
  have cΓ := (S.metric c hc).contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s hs).2.1
  have hqc2 : ContDiffAt ℝ 2 qc 0 :=
    c2_of_deriv2 hε₁ (fun s hs => (hK1 s hs).2.2.1) (fun s hs => (hK1 s hs).2.2.2)
      ((cΓ.clm_apply cq').clm_apply cq').neg
  have hK₁eq : joinCorr S σ ℓ u₀ V τ = fun s => qc s - c (γ τ) - s • rep c γ V τ := rfl
  have hK₁2 : ContDiffAt ℝ 2 (joinCorr S σ ℓ u₀ V τ) 0 := by
    rw [hK₁eq]; exact (hqc2.sub contDiffAt_const).sub (contDiffAt_id.smul contDiffAt_const)
  have hK₁0 : joinCorr S σ ℓ u₀ V τ 0 = 0 := by
    rw [hK₁eq]; simp only [hqc, zero_smul, sub_zero]; rw [hq0, sub_self]
  refine ⟨fun s r => SG35Chart.uvel (deriv (fun r => c (γ r))) (deriv (rep c γ V))
    (startCorr (E := E) σ u₀ w) (joinCorr S σ ℓ u₀ V τ) τ s r, ?_, ?_, fun s => ?_, ?_, ?_⟩
  · have hG : ContinuousAt (fun r => c (γ r)) t := (hGgeo.hasDerivAt t ht).continuousAt
    have hVt : ContinuousAt (rep c γ V) t := hVc.continuousAt
    have hK0a : ContinuousAt (startCorr (E := E) σ u₀ w) 0 := hK₀2.continuousAt
    have hK1a : ContinuousAt (joinCorr S σ ℓ u₀ V τ) 0 := hK₁2.continuousAt
    show ContinuousAt (fun p : ℝ × ℝ => c (γ p.2) + p.1 • rep c γ V p.2 +
      (1 - p.2 / τ) • startCorr (E := E) σ u₀ w p.1 + (p.2 / τ) • joinCorr S σ ℓ u₀ V τ p.1) (0, t)
    have hs : ContinuousAt (fun p : ℝ × ℝ => p.2) ((0 : ℝ), t) := continuousAt_snd
    have hf : ContinuousAt (fun p : ℝ × ℝ => p.1) ((0 : ℝ), t) := continuousAt_fst
    have hK0p : ContinuousAt (fun p : ℝ × ℝ => startCorr (E := E) σ u₀ w p.1) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := startCorr (E := E) σ u₀ w) (f := fun p : ℝ × ℝ => p.1)
        (x := ((0 : ℝ), t)) hK0a hf
    have hK1p : ContinuousAt (fun p : ℝ × ℝ => joinCorr S σ ℓ u₀ V τ p.1) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := joinCorr S σ ℓ u₀ V τ) (f := fun p : ℝ × ℝ => p.1)
        (x := ((0 : ℝ), t)) hK1a hf
    have hGp : ContinuousAt (fun p : ℝ × ℝ => c (γ p.2)) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := fun r => c (γ r)) (f := fun p : ℝ × ℝ => p.2)
        (x := ((0 : ℝ), t)) hG hs
    have hVp : ContinuousAt (fun p : ℝ × ℝ => rep c γ V p.2) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := rep c γ V) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), t)) hVt hs
    exact ((hGp.add (hf.smul hVp)).add
      ((continuousAt_const.sub (hs.div_const τ)).smul hK0p)).add ((hs.div_const τ).smul hK1p)
  · show ContDiffAt ℝ 2 (fun s => c (γ t) + s • rep c γ V t +
      (1 - t / τ) • startCorr (E := E) σ u₀ w s + (t / τ) • joinCorr S σ ℓ u₀ V τ s) 0
    exact ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      (contDiffAt_const.smul hK₀2)).add (contDiffAt_const.smul hK₁2)
  · exact SG35Chart.hasDerivAt_phi_t (hGgeo.hasDerivAt t ht)
      (hVc.differentiableAt (by norm_num)).hasDerivAt
  · show ContDiffAt ℝ 2 (fun s => deriv (fun r => c (γ r)) t + s • deriv (rep c γ V) t +
      (1 / τ) • (joinCorr S σ ℓ u₀ V τ s - startCorr (E := E) σ u₀ w s)) 0
    exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      (contDiffAt_const.smul (hK₁2.sub hK₀2))
  · show c (γ t) + (0 : ℝ) • rep c γ V t + (1 - t / τ) • startCorr (E := E) σ u₀ w 0 +
      (t / τ) • joinCorr S σ ℓ u₀ V τ 0 = c (γ t)
    rw [hK00, hK₁0]; simp

/-! ### Local agreement of the glued family with its pieces -/

theorem surfFam_eq_head (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) {τ t₁ r : ℝ} (hr : r ≤ τ) (s : ℝ) :
    surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r = headVar S σ ℓ u₀ w V₁ τ s r := by
  simp [surfFam, surfStartVar, hr]

theorem surfFam_eq_rad₁ (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) {τ t₁ r : ℝ} (hr : τ < r)
    (hr' : r ≤ t₁) (s : ℝ) :
    surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r = S.radialVar (normalGeo S σ ℓ u₀) V₁ s r := by
  simp [surfFam, surfStartVar, not_le.2 hr, hr']

theorem surfFam_eq_rad₂ (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) {τ t₁ r : ℝ} (hτ : τ < t₁)
    (hr : t₁ < r) (s : ℝ) :
    surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r = S.radialVar (normalGeo S σ ℓ u₀) V₂ s r := by
  simp [surfFam, surfStartVar, not_le.2 (hτ.trans hr), not_le.2 hr]

/-- Regularity data transfer along a local agreement `F = G` on `ℝ × (a, c)`. -/
theorem regular_of_eq {e : OpenPartialHomeomorph X E} {F G : ℝ → ℝ → X} {a c t : ℝ}
    (ht : t ∈ Ioo a c) (hFG : ∀ s, ∀ r ∈ Ioo a c, F s r = G s r)
    (h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), G p.1 p.2 ∈ e.source) {u : ℝ → E}
    (h2 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => e (G s r)) (u s) t)
    (h3 : ContDiffAt ℝ 2 (fun s => e (G s t)) 0) (h4 : ContDiffAt ℝ 2 u 0) :
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), F p.1 p.2 ∈ e.source) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (F s r)) t) ∧
    ContDiffAt ℝ 2 (fun s => e (F s t)) 0 ∧ ContDiffAt ℝ 2 (fun s => famVelRead e F (s, t)) 0 := by
  have hnb : Ioo a c ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hloc : ∀ s, (fun r => e (F s r)) =ᶠ[𝓝 t] fun r => e (G s r) := fun s =>
    Filter.mem_of_superset hnb fun r hr => by simp [hFG s r hr]
  have h2' : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => e (F s r)) (u s) t :=
    h2.mono fun s hs => hs.congr_of_eventuallyEq (hloc s)
  refine ⟨?_, h2'.mono fun s hs => hs.differentiableAt, ?_, ?_⟩
  · have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), t), p.2 ∈ Ioo a c :=
      continuousAt_snd.preimage_mem_nhds hnb
    filter_upwards [h1, hev] with p hp hpe
    rw [hFG p.1 p.2 hpe]; exact hp
  · refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show e (F s t) = e (G s t); rw [hFG s t ht]
  · refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h2'] with s hs
    exact hs.deriv

/-! ### G36a -/

theorem surfFamChartRegular (S : LorentzSpacetimeC2 E X) : SurfFamChartRegular S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hsrc t ht e he hte
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIccD : Icc 0 b ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hbD
  have hc : chartAt E (σ u₀) ∈ atlas E X := chart_mem_atlas E (σ u₀)
  rcases ht with (ht | ht) | ht
  · -- head piece
    obtain ⟨U, hΦc, hΦ2, hΦt, hU2, hΦ0⟩ :=
      head_regular S σ ℓ u₀ w hσ V₁ τ hV₁ hτ (hIccD ⟨hτ.le, by linarith⟩) hsrc ht
    have hT : headRead S σ ℓ u₀ w V₁ τ 0 t ∈ (chartAt E (σ u₀)).target := by
      rw [hΦ0]; exact (chartAt E (σ u₀)).map_source (hsrc t (Ioo_subset_Icc_self ht))
    have hT' : ∀ᶠ p in 𝓝 ((0 : ℝ), t), headRead S σ ℓ u₀ w V₁ τ p.1 p.2 ∈ (chartAt E (σ u₀)).target :=
      hΦc.preimage_mem_nhds ((chartAt E (σ u₀)).open_target.mem_nhds hT)
    have hle : ∀ᶠ p in 𝓝 ((0 : ℝ), t), p.2 ≤ τ :=
      continuousAt_snd.preimage_mem_nhds (Iic_mem_nhds ht.2)
    have hF : ∀ᶠ p in 𝓝 ((0 : ℝ), t), surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ p.1 p.2 =
        (chartAt E (σ u₀)).symm (headRead S σ ℓ u₀ w V₁ τ p.1 p.2) ∧
        headRead S σ ℓ u₀ w V₁ τ p.1 p.2 ∈ (chartAt E (σ u₀)).target := by
      filter_upwards [hT', hle] with p hp hpl
      exact ⟨by rw [surfFam_eq_head S σ ℓ u₀ w V₁ V₂ hpl]; rfl, hp⟩
    have hF0 : surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ 0 t ∈ e.source := by
      rw [hF.self_of_nhds.1, hΦ0, (chartAt E (σ u₀)).left_inv (hsrc t (Ioo_subset_Icc_self ht))]
      exact hte
    exact transfer_regular hc he hF hΦc hF0 hΦ2 (Eventually.of_forall hΦt) hU2
  · -- radial piece of `V₁`
    obtain ⟨h1, h2, h3, h4⟩ := radial_regular S hγ hV₁ (hIccD ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      he hte
    exact regular_of_eq ht (fun s r hr => surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hr.1 hr.2.le s) h1 h2 h3 h4
  · -- radial piece of `V₂`
    obtain ⟨h1, h2, h3, h4⟩ := radial_regular S hγ hV₂ (hIccD ⟨by linarith [ht.1], ht.2.le⟩)
      he hte
    exact regular_of_eq (a := t₁) (c := b + 1) ⟨ht.1, by linarith [ht.2]⟩
      (fun s r hr => surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ hτt hr.1 s) h1 h2 h3 h4

end SG40Spec

end SingularityLab.Geometry
