import SingularityLab.Geometry.SG40Bridge

/-!
# SG-40 general proofs, part 4: G38 (Q2 for the actual corrected SG-35 family) and the root

The explicit profile `ν(t) = ¼∫₀ᵗ (famSecond − 2·surfaceIndex/b)`, its `C¹` extensions off each
closed piece, the head and radial boxes feeding G37 (the head density's `s`-derivatives are computed
from the chart reading; the radial ones are SG-23's), the future direction of the null base along
`[0,b]`, and the piecewise splice into `IsPWFutureTimelikeC2`.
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

/-! ### Boxes with a `t`-margin -/

theorem box_Icc' {O : Set (ℝ × ℝ)} (hO : IsOpen O) {a c : ℝ} (hac : a ≤ c)
    (hK : ∀ r ∈ Icc a c, ((0 : ℝ), r) ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ r ∈ Icc (a - δ) (c + δ), (s, r) ∈ O := by
  set O' := (fun p : ℝ × ℝ => (p.1, p.2 + a)) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (by fun_prop)
  obtain ⟨δ, hδ, hbox⟩ := SG35Chart.exists_box hO'o (τ := c - a) (by linarith) fun t ht =>
    hK (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨δ, hδ, fun s hs r hr => ?_⟩
  have h := hbox s hs (r - a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  simpa [hO'] using h

/-! ### Future direction of a causal curve with nonvanishing velocity -/

theorem causal_future_locally_const (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {b t₀ : ℝ}
    (hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t)
    (hnull : ∀ t ∈ Icc 0 b, S.gA c (vel c) (vel c) t ≤ 0)
    (hv0 : ∀ t ∈ Icc 0 b, vel (E := E) c t ≠ 0) (ht₀ : t₀ ∈ Icc 0 b) :
    ∀ᶠ r in 𝓝[Icc 0 b] t₀,
      (S.IsFutureVecC2 (c r) (vel c r) ↔ S.IsFutureVecC2 (c t₀) (vel c t₀)) := by
  set e := chartAt E (c t₀) with he_def
  have he : e ∈ atlas E X := chart_mem_atlas E (c t₀)
  obtain ⟨hcont, hcd⟩ := hc1 t₀ ht₀
  have hx₀ : c t₀ ∈ e.source := mem_chart_source E (c t₀)
  set f : ℝ → ℝ := fun r => (S.metric e he).g (e (c r)) (S.timeField e he (e (c r)))
    (deriv (fun r' => e (c r')) r) with hf_def
  have hiff : ∀ r ∈ Icc 0 b, c r ∈ e.source → (S.IsFutureVecC2 (c r) (vel c r) ↔ f r < 0) := by
    intro r hr hrs
    have hcd' : CurveDiffAt (E := E) c r :=
      ⟨(hc1 r hr).1, (hc1 r hr).2.differentiableAt (by norm_num)⟩
    rw [S.isFutureVecC2_iff_chart (hnull r hr) (hv0 r hr) he hrs]
    simp only [hf_def]
    rw [deriv_chart hcd' he hrs]
    rfl
  have hy : ContinuousAt (fun r => e (c r)) t₀ := hcd.continuousAt
  have hyU : e (c t₀) ∈ e.target := e.map_source hx₀
  have hT : ContinuousAt (S.timeField e he) (e (c t₀)) :=
    (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hyU)
  have hG : ContinuousAt (S.metric e he).g (e (c t₀)) :=
    (S.metric e he).c2.continuousOn.continuousAt
      ((S.metric e he).isOpen_U.mem_nhds (S.metric_mem_U he hx₀))
  have hD : ContinuousAt (deriv (fun r' => e (c r'))) t₀ :=
    (hcd.continuousAt_fderiv (by norm_num)).clm_apply (continuousAt_const (y := (1 : ℝ)))
  have hf : ContinuousAt f t₀ :=
    ((hG.comp_of_eq hy rfl).clm_apply (hT.comp_of_eq hy rfl)).clm_apply hD
  have hne : f t₀ ≠ 0 := by
    intro h0
    have hTt : (S.metric e he).g (e (c t₀)) (S.timeField e he (e (c t₀)))
        (S.timeField e he (e (c t₀))) < 0 := S.timeField_timelike e he _ hyU
    have hLor : IsLorentzian ((S.metric e he).g (e (c t₀))) :=
      (S.metric e he).lorentz _ (S.metric_mem_U he hx₀)
    have hcd' : CurveDiffAt (E := E) c t₀ :=
      ⟨(hc1 t₀ ht₀).1, (hc1 t₀ ht₀).2.differentiableAt (by norm_num)⟩
    have hdv : deriv (fun r' => e (c r')) t₀ = vel c t₀ := by
      rw [deriv_chart hcd' he hx₀]
      simp only [rep, he_def]
      rw [trD_self (mem_chart_source E (c t₀))]
      rfl
    have hvle : (S.metric e he).g (e (c t₀)) (deriv (fun r' => e (c r')) t₀)
        (deriv (fun r' => e (c r')) t₀) ≤ 0 := by rw [hdv]; exact hnull t₀ ht₀
    have hdv0 : deriv (fun r' => e (c r')) t₀ ≠ 0 := by rw [hdv]; exact hv0 t₀ ht₀
    have hpos := hLor.pos_of_perp_timelike hTt h0 hdv0
    linarith
  have hsign : ∀ᶠ r in 𝓝 t₀, (f r < 0 ↔ f t₀ < 0) := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hf.eventually (gt_mem_nhds h)] with r hr
      exact ⟨fun _ => h, fun _ => hr⟩
    · filter_upwards [hf.eventually (lt_mem_nhds h)] with r hr
      exact ⟨fun h' => absurd h' (not_lt.2 hr.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  have hsrc : ∀ᶠ r in 𝓝 t₀, c r ∈ e.source := eventually_mem_source hcont hx₀
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsrc, nhdsWithin_le_nhds hsign]
    with r hr hrs hrsign
  rw [hiff r hr hrs, hrsign, hiff t₀ ht₀ hx₀]

theorem causal_future_const (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {b : ℝ} (hb : 0 ≤ b)
    (hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t)
    (hnull : ∀ t ∈ Icc 0 b, S.gA c (vel c) (vel c) t ≤ 0)
    (hv0 : ∀ t ∈ Icc 0 b, vel (E := E) c t ≠ 0) (h0 : S.IsFutureVecC2 (c 0) (vel c 0)) :
    ∀ t ∈ Icc 0 b, S.IsFutureVecC2 (c t) (vel c t) := by
  classical
  set h : ℝ → ℝ := fun t => if S.IsFutureVecC2 (c t) (vel c t) then -1 else 1 with hh_def
  have hcont : ContinuousOn h (Icc 0 b) := by
    intro t₀ ht₀
    have hloc := causal_future_locally_const S hc1 hnull hv0 ht₀
    have hev : h =ᶠ[𝓝[Icc 0 b] t₀] fun _ => h t₀ := by
      filter_upwards [hloc] with r hr
      simp only [hh_def, hr]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hne : ∀ t ∈ Icc 0 b, h t ≠ 0 := fun t _ => by
    simp only [hh_def]; split_ifs <;> norm_num
  have hh0 : h 0 < 0 := by simp only [hh_def, if_pos h0]; norm_num
  have hneg := SG36Spec.futureSignPersists h 0 b hb hcont hne hh0
  intro t ht
  by_contra hn
  have := hneg t ht
  simp only [hh_def, if_neg hn] at this
  norm_num at this

/-! ### A continuous function vanishing on an open interval vanishes at its ends -/

theorem zero_of_cont_Ioo {f : ℝ → ℝ} {a c t : ℝ} (hac : a < c) (ht : t ∈ Icc a c)
    (hf : ContinuousAt f t) (h0 : ∀ r ∈ Ioo a c, f r = 0) : f t = 0 := by
  have hcl : t ∈ closure (Ioo a c) := by rw [closure_Ioo hac.ne]; exact ht
  have hT : Tendsto f (𝓝[Ioo a c] t) (𝓝 (f t)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Ioo a c] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hT0 : Tendsto f (𝓝[Ioo a c] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (h0 r hr).symm)
  exact tendsto_nhds_unique hT hT0

/-! ### The radial box (SG-23) -/

set_option maxHeartbeats 2000000 in
theorem radial_box (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {a c : ℝ} (hac : a < c)
    (hsub : Icc a c ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a c, γ t ∈ e.source) :
    ∃ η l r : ℝ, 0 < η ∧ l < a ∧ c < r ∧ Ioo l r ⊆ I ∧
      (∀ t ∈ Ioo l r, radialFam S γ V 0 t = γ t) ∧
      (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r, radialFam S γ V s t ∈ e.source ∧
        HasDerivAt (fun r' => e (radialFam S γ V s r')) (famVelRead e (radialFam S γ V) (s, t)) t ∧
        HasDerivAt (fun σ' => famDensity S (radialFam S γ V) σ' t) (2 * SG23Spec.gPU S γ V s t) s ∧
        HasDerivAt (fun σ' => 2 * SG23Spec.gPU S γ V σ' t) (2 * SG23Spec.gSecond S γ V s t) s) ∧
      ContinuousOn (famRead e (radialFam S γ V)) (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (famVelRead e (radialFam S γ V)) (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => 2 * SG23Spec.gSecond S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) ∧
      (∀ t ∈ Ioo l r, 2 * SG23Spec.gPU S γ V 0 t = 2 * S.gA γ (S.covDA γ V) (vel γ) t ∧
        2 * SG23Spec.gSecond S γ V 0 t = 2 * S.indexDensity γ V t) := by
  obtain ⟨η₀, L, R, hη₀, hLa, hcR, hLR, hFam, hJac, hE, -⟩ :=
    radialSecondVariation S γ I V a c hγ hac hsub hV
  set B₀ := Ioo (-η₀) η₀ ×ˢ Ioo L R with hB₀
  have hB₀o : IsOpen B₀ := isOpen_Ioo.prod isOpen_Ioo
  have hO := hFam.2.1.isOpen_inter_preimage hB₀o e.open_source
  obtain ⟨δ, hδ, hbox⟩ := box_Icc' hO hac.le fun t ht =>
    ⟨⟨⟨by linarith, hη₀⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, by
      show S.radialVar γ V 0 t ∈ e.source
      rw [(hFam.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2.1]; exact hsrc t ht⟩
  have hin : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (a - δ) (c + δ),
      (s, t) ∈ B₀ ∩ (fun p : ℝ × ℝ => S.radialVar γ V p.1 p.2) ⁻¹' e.source := fun s hs t ht =>
    hbox s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
  have hsubB : Ioo (-δ) δ ×ˢ Ioo (a - δ) (c + δ) ⊆ B₀ := fun p hp => (hin p.1 hp.1 p.2 hp.2).1
  have hderiv : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (a - δ) (c + δ),
      HasDerivAt (fun r' => e (S.radialVar γ V s r'))
        (rep e (S.radialCurve γ V t) (S.radialU γ V t) s) t := fun s hs t ht => by
    obtain ⟨⟨hs0, ht0⟩, hst⟩ := hin s hs t ht
    exact (hJac.2.2.1 e he s hs0 t ht0 hst).fst
  refine ⟨δ, a - δ, c + δ, hδ, by linarith, by linarith, fun t ht => hLR (hin 0 ⟨by linarith, hδ⟩ t ht).1.2,
    fun t ht => (hFam.1 t (hin 0 ⟨by linarith, hδ⟩ t ht).1.2).2.2.2.1,
    fun s hs t ht => ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨⟨hs0, ht0⟩, hst⟩ := hin s hs t ht
    have hd := hderiv s hs t ht
    refine ⟨hst, ?_, (hE.1 t ht0 s hs0).1, (hE.1 t ht0 s hs0).2⟩
    have heq : famVelRead e (radialFam S γ V) (s, t) = rep e (S.radialCurve γ V t) (S.radialU γ V t) s :=
      hd.deriv
    rw [heq]; exact hd
  · exact e.continuousOn.comp (hFam.2.1.mono hsubB) fun p hp => (hin p.1 hp.1 p.2 hp.2).2
  · intro p hp
    obtain ⟨⟨hs0, ht0⟩, hst⟩ := hin p.1 hp.1 p.2 hp.2
    have hc := (hJac.2.2.2 e he p ⟨hs0, ht0⟩ hst).1
    refine (hc.continuousWithinAt).congr (fun q hq => ?_) ?_
    · exact (hderiv q.1 hq.1 q.2 hq.2).deriv
    · exact (hderiv p.1 hp.1 p.2 hp.2).deriv
  · exact hE.2.2.2.2.1.mono hsubB
  · exact ⟨(hE.2.1 t (hin 0 ⟨by linarith, hδ⟩ t ht).1.2).2.1,
      (hE.2.1 t (hin 0 ⟨by linarith, hδ⟩ t ht).1.2).2.2⟩

/-! ### The head box (chart-`c₀` density derivatives) -/

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 8000000 in
theorem head_box (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀)) (hτ : 0 < τ)
    (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ (η l r : ℝ) (D₁ D₂ : ℝ → ℝ → ℝ), 0 < η ∧ l < 0 ∧ τ < r ∧ Ioo l r ⊆ normalDom S σ ℓ u₀ ∧
      (∀ t ∈ Ioo l r, headVar S σ ℓ u₀ w V τ 0 t = normalGeo S σ ℓ u₀ t) ∧
      (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r,
        headVar S σ ℓ u₀ w V τ s t ∈ (chartAt E (σ u₀)).source ∧
        HasDerivAt (fun r' => chartAt E (σ u₀) (headVar S σ ℓ u₀ w V τ s r'))
          (famVelRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t) (s, t)) t ∧
        HasDerivAt (fun σ' => famDensity S (fun s t => headVar S σ ℓ u₀ w V τ s t) σ' t)
          (D₁ s t) s ∧
        HasDerivAt (fun σ' => D₁ σ' t) (D₂ s t) s) ∧
      ContinuousOn (famRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t))
        (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (famVelRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t))
        (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set M := S.metric c hc with hMdef
  have hdom : M.U = c.target := S.domain c hc
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIccD : Icc 0 τ ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ (normalDom S σ ℓ u₀) := fun t ht =>
    (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η₀, hη₀, hηA⟩ := SG35Spec.exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source)
    hτ.le (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  set I := Ioo (-η₀) (τ + η₀) with hIdef
  have hIA : ∀ t ∈ I, t ∈ normalDom S σ ℓ u₀ ∧ γ t ∈ c.source := fun t ht =>
    hηA (Ioo_subset_Icc_self ht)
  have hGgeo : M.IsGeodesic (fun t => c (γ t)) I :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  have hVc : ∀ t ∈ I, ContDiffAt ℝ 1 (rep c γ V) t := fun t ht =>
    (S.contDiffAt_radialZeta hγ hV hc (hIA t ht).1 (hIA t ht).2).snd
  have hVcOn : ContDiffOn ℝ 1 (rep c γ V) I := fun t ht => (hVc t ht).contDiffWithinAt
  have hV'c : ContinuousOn (deriv (rep c γ V)) I :=
    hVcOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨ρ₀, hρ₀, hK0, hK0c, hK00, hK01⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, hK1d0, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqcdef
  set ρ := min ρ₀ ε₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε₁
  have hρ₀' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ρ₀) ρ₀ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hε₁' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ε₁) ε₁ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  -- the correction data
  set K₀ := startCorr (E := E) σ u₀ w with hK₀def
  set K₀' : ℝ → E := fun s => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w
  set K₀'' : ℝ → E := fun s => fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w
  set K₁ := joinCorr S σ ℓ u₀ V τ with hK₁def
  set K₁' : ℝ → E := fun s => deriv qc s - rep c γ V τ
  set K₁'' : ℝ → E := fun s => -M.Γ (qc s) (deriv qc s) (deriv qc s)
  have dK0 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.1
  have dK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀' (K₀'' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.2
  have dK1 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp only [one_smul]; rfl)
  have dK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (K₁'' s) s := fun s hs =>
    (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have cK0'' : ContinuousOn K₀'' (Ioo (-ρ) ρ) := hK0c.mono fun s hs => hρ₀' s hs
  have cK1'' : ContinuousOn K₁'' (Ioo (-ρ) ρ) := by
    have cq : ContinuousOn qc (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.1.continuousAt.continuousWithinAt
    have cq' : ContinuousOn (deriv qc) (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.2.continuousAt.continuousWithinAt
    have cΓ := M.contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s (hε₁' s hs)).2.1
    exact ((cΓ.clm_apply cq').clm_apply cq').neg
  have cK0 : ContinuousOn K₀ (Ioo (-ρ) ρ) := fun s hs => (dK0 s hs).continuousAt.continuousWithinAt
  have cK0' : ContinuousOn K₀' (Ioo (-ρ) ρ) := fun s hs => (dK0' s hs).continuousAt.continuousWithinAt
  have cK1 : ContinuousOn K₁ (Ioo (-ρ) ρ) := fun s hs => (dK1 s hs).continuousAt.continuousWithinAt
  have cK1' : ContinuousOn K₁' (Ioo (-ρ) ρ) := fun s hs => (dK1' s hs).continuousAt.continuousWithinAt
  have hK10 : K₁ 0 = 0 := by
    show c (S.radialVar γ V 0 τ) - c (γ τ) - (0 : ℝ) • rep c γ V τ = 0
    rw [hq0, sub_self, zero_smul, sub_zero]
  -- the chart family and its `t`-velocity
  set G : ℝ → E := fun t => c (γ t) with hGdef
  set Vc : ℝ → E := rep c γ V with hVcdef
  set Φ : ℝ → ℝ → E := fun s t => G t + s • Vc t + (1 - t / τ) • K₀ s + (t / τ) • K₁ s with hΦdef
  set U : ℝ → ℝ → E := fun s t => deriv G t + s • deriv Vc t + (1 / τ) • (K₁ s - K₀ s) with hUdef
  set Φ₁ : ℝ → ℝ → E := fun s t => Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s with hΦ₁def
  set Φ₂ : ℝ → ℝ → E := fun s t => (1 - t / τ) • K₀'' s + (t / τ) • K₁'' s with hΦ₂def
  set U₁ : ℝ → ℝ → E := fun s t => deriv Vc t + (1 / τ) • (K₁' s - K₀' s) with hU₁def
  set U₂ : ℝ → ℝ → E := fun s t => (1 / τ) • (K₁'' s - K₀'' s) with hU₂def
  have hΦeq : ∀ s t, headVar S σ ℓ u₀ w V τ s t = c.symm (Φ s t) := fun s t => rfl
  set B₀ := Ioo (-ρ) ρ ×ˢ I with hB₀
  have hB₀o : IsOpen B₀ := isOpen_Ioo.prod isOpen_Ioo
  have cG : ContinuousOn G I := fun t ht => (hGgeo.hasDerivAt t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn (deriv G) I := fun t ht =>
    (hGgeo.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn Vc I := fun t ht => (hVc t ht).continuousAt.continuousWithinAt
  have snd' : ∀ {f : ℝ → E}, ContinuousOn f I → ContinuousOn (fun q : ℝ × ℝ => f q.2) B₀ := fun hf =>
    hf.comp continuousOn_snd fun q hq => hq.2
  have fst' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo (-ρ) ρ) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1) B₀ := fun hf => hf.comp continuousOn_fst fun q hq => hq.1
  have cs : ContinuousOn (fun q : ℝ × ℝ => q.1) B₀ := continuousOn_fst
  have ct : ContinuousOn (fun q : ℝ × ℝ => q.2) B₀ := continuousOn_snd
  have cΦ : ContinuousOn (fun q : ℝ × ℝ => Φ q.1 q.2) B₀ :=
    (((snd' cG).add (cs.smul (snd' cV))).add ((continuousOn_const.sub (ct.div_const τ)).smul
      (fst' cK0))).add ((ct.div_const τ).smul (fst' cK1))
  have cU : ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) B₀ :=
    ((snd' cT).add (cs.smul (snd' hV'c))).add (continuousOn_const.smul ((fst' cK1).sub (fst' cK0)))
  have cΦ₁ : ContinuousOn (fun q : ℝ × ℝ => Φ₁ q.1 q.2) B₀ :=
    ((snd' cV).add ((continuousOn_const.sub (ct.div_const τ)).smul (fst' cK0'))).add
      ((ct.div_const τ).smul (fst' cK1'))
  have cΦ₂ : ContinuousOn (fun q : ℝ × ℝ => Φ₂ q.1 q.2) B₀ :=
    ((continuousOn_const.sub (ct.div_const τ)).smul (fst' cK0'')).add
      ((ct.div_const τ).smul (fst' cK1''))
  have cU₁ : ContinuousOn (fun q : ℝ × ℝ => U₁ q.1 q.2) B₀ :=
    (snd' hV'c).add (continuousOn_const.smul ((fst' cK1').sub (fst' cK0')))
  have cU₂ : ContinuousOn (fun q : ℝ × ℝ => U₂ q.1 q.2) B₀ :=
    continuousOn_const.smul ((fst' cK1'').sub (fst' cK0''))
  have hO := cΦ.isOpen_inter_preimage hB₀o c.open_target
  obtain ⟨δ, hδ, hbox⟩ := SG35Chart.exists_box hO hτ.le fun t ht =>
    ⟨⟨⟨by linarith, hρ⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, by
      show G t + (0 : ℝ) • Vc t + (1 - t / τ) • K₀ 0 + (t / τ) • K₁ 0 ∈ c.target
      rw [hK00, hK10]; simp only [zero_smul, add_zero, smul_zero]
      exact c.map_source (hsrc t ht)⟩
  set B := Ioo (-δ) δ ×ˢ Ioo (-δ) (τ + δ) with hBdef
  have hin : ∀ p ∈ B, p ∈ B₀ ∩ (fun q : ℝ × ℝ => Φ q.1 q.2) ⁻¹' c.target := fun p hp =>
    hbox p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBsub : B ⊆ B₀ := fun p hp => (hin p hp).1
  -- `t`-derivatives
  have hdt : ∀ s, ∀ t ∈ I, HasDerivAt (fun r => Φ s r) (U s t) t := fun s t ht =>
    SG35Chart.hasDerivAt_phi_t (hGgeo.hasDerivAt t ht)
      ((hVc t ht).differentiableAt (by norm_num)).hasDerivAt
  have hloc : ∀ p ∈ B, (fun r => c (headVar S σ ℓ u₀ w V τ p.1 r)) =ᶠ[𝓝 p.2] fun r => Φ p.1 r :=
    fun p hp => by
      have hev : ∀ᶠ r in 𝓝 p.2, (p.1, r) ∈ B :=
        (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
          (hBo.mem_nhds hp)
      filter_upwards [hev] with r hr
      rw [hΦeq]; exact c.right_inv (hin _ hr).2
  have hvel : ∀ p ∈ B, famVelRead c (fun s t => headVar S σ ℓ u₀ w V τ s t) p = U p.1 p.2 :=
    fun p hp => ((hdt p.1 p.2 (hBsub hp).2).congr_of_eventuallyEq (hloc p hp)).deriv
  have hread : ∀ p ∈ B, famRead c (fun s t => headVar S σ ℓ u₀ w V τ s t) p = Φ p.1 p.2 :=
    fun p hp => by show c (c.symm (Φ p.1 p.2)) = _; exact c.right_inv (hin p hp).2
  -- the density in the chart
  have hdens : ∀ p ∈ B, famDensity S (fun s t => headVar S σ ℓ u₀ w V τ s t) p.1 p.2 =
      M.g (Φ p.1 p.2) (U p.1 p.2) (U p.1 p.2) := fun p hp => by
    have hd := (hdt p.1 p.2 (hBsub hp).2).congr_of_eventuallyEq (hloc p hp)
    have hsrc' : headVar S σ ℓ u₀ w V τ p.1 p.2 ∈ c.source := c.map_target (hin p hp).2
    have hcont : ContinuousAt (fun r => headVar S σ ℓ u₀ w V τ p.1 r) p.2 := by
      have hsy : ContinuousAt (fun r => c.symm (Φ p.1 r)) p.2 :=
        ContinuousAt.comp (g := c.symm) (f := fun r => Φ p.1 r) (x := p.2)
          (c.continuousAt_symm (hin p hp).2) (hdt p.1 p.2 (hBsub hp).2).continuousAt
      exact hsy
    have hcd := curveDiffAt_of_chart hcont hc hsrc' hd.differentiableAt
    show S.gA _ (vel _) (vel _) p.2 = _
    rw [S.gA_vel_chart hcd hc hsrc', hd.deriv]
    show M.g (c (c.symm (Φ p.1 p.2))) _ _ = _
    rw [c.right_inv (hin p hp).2]
  -- `s`-derivatives of the chart data
  have hΦs : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => Φ σ' t) (Φ₁ s t) s := fun t s hs => by
    have h := (((hasDerivAt_id s).smul_const (Vc t)).const_add (G t)).add
      ((dK0 s hs).const_smul (1 - t / τ)) |>.add ((dK1 s hs).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦ₁def])
  have hΦ₁s : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => Φ₁ σ' t) (Φ₂ s t) s := fun t s hs => by
    have h := (((dK0' s hs).const_smul (1 - t / τ)).const_add (Vc t)).add
      ((dK1' s hs).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦ₂def])
  have hUs : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => U σ' t) (U₁ s t) s := fun t s hs => by
    have h := (((hasDerivAt_id s).smul_const (deriv Vc t)).const_add (deriv G t)).add
      (((dK1 s hs).sub (dK0 s hs)).const_smul (1 / τ))
    exact h.congr_deriv (by simp [hU₁def])
  have hU₁s : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => U₁ σ' t) (U₂ s t) s := fun t s hs => by
    have h := (((dK1' s hs).sub (dK0' s hs)).const_smul (1 / τ)).const_add (deriv Vc t)
    exact h.congr_deriv (by simp [hU₂def])
  have hΦU : ∀ p ∈ B, Φ p.1 p.2 ∈ M.U := fun p hp => by rw [hdom]; exact (hin p hp).2
  have hgd : ∀ y ∈ M.U, HasFDerivAt M.g (fderiv ℝ M.g y) y := fun y hy =>
    ((M.contDiffAt_g hy).differentiableAt (by norm_num)).hasFDerivAt
  have hDgd : ∀ y ∈ M.U, HasFDerivAt (fderiv ℝ M.g) (fderiv ℝ (fderiv ℝ M.g) y) y := fun y hy =>
    ((M.contDiffOn_fderiv_g.contDiffAt (M.isOpen_U.mem_nhds hy)).differentiableAt
      one_ne_zero).hasFDerivAt
  set D₁ : ℝ → ℝ → ℝ := fun s t =>
    (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U s t) +
      M.g (Φ s t) (U s t) (U₁ s t) with hD₁def
  set D₂ : ℝ → ℝ → ℝ := fun s t =>
    (((fderiv ℝ (fderiv ℝ M.g) (Φ s t) (Φ₁ s t) (Φ₁ s t) + fderiv ℝ M.g (Φ s t) (Φ₂ s t)) (U s t) +
        fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U₁ s t) + (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U₁ s t) +
          M.g (Φ s t) (U₂ s t))) (U s t) +
      (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U₁ s t)) +
    ((fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U₁ s t) +
      M.g (Φ s t) (U s t) (U₂ s t)) with hD₂def
  have hsd : ∀ p ∈ B, HasDerivAt (fun σ' => M.g (Φ σ' p.2) (U σ' p.2) (U σ' p.2)) (D₁ p.1 p.2) p.1 ∧
      HasDerivAt (fun σ' => D₁ σ' p.2) (D₂ p.1 p.2) p.1 := fun p hp => by
    obtain ⟨⟨hs, ht⟩, -⟩ := hin p hp
    have hg := (hgd _ (hΦU p hp)).comp_hasDerivAt p.1 (hΦs p.2 p.1 hs)
    have hDg := HasFDerivAt.comp_hasDerivAt (f := fun σ' => Φ σ' p.2) (l := fderiv ℝ M.g)
      (l' := fderiv ℝ (fderiv ℝ M.g) (Φ p.1 p.2)) p.1 (hDgd _ (hΦU p hp)) (hΦs p.2 p.1 hs)
    have hP := hDg.clm_apply (hΦ₁s p.2 p.1 hs)
    refine ⟨(hg.clm_apply (hUs p.2 p.1 hs)).clm_apply (hUs p.2 p.1 hs), ?_⟩
    have h1 := ((hP.clm_apply (hUs p.2 p.1 hs)).add (hg.clm_apply (hU₁s p.2 p.1 hs))).clm_apply
      (hUs p.2 p.1 hs)
    have h2 := (hg.clm_apply (hUs p.2 p.1 hs)).clm_apply (hU₁s p.2 p.1 hs)
    exact h1.add h2
  have h0B : ∀ t ∈ Ioo (-δ) (τ + δ), ((0 : ℝ), t) ∈ B := fun t ht => ⟨⟨neg_lt_zero.2 hδ, hδ⟩, ht⟩
  refine ⟨δ, -δ, τ + δ, D₁, D₂, hδ, by linarith, by linarith,
    fun t ht => (hIA t (hBsub (h0B t ht)).2).1, fun t ht => ?_, fun s hs t ht => ?_,
    ?_, ?_, ?_⟩
  · have htI := (hBsub (h0B t ht)).2
    show c.symm (G t + (0 : ℝ) • Vc t + (1 - t / τ) • K₀ 0 + (t / τ) • K₁ 0) = γ t
    rw [hK00, hK10]; simp only [zero_smul, add_zero, smul_zero]
    exact c.left_inv (hIA t htI).2
  · have hp : ((s, t) : ℝ × ℝ) ∈ B := ⟨hs, ht⟩
    refine ⟨c.map_target (hin _ hp).2, ?_, ?_, (hsd _ hp).2⟩
    · rw [hvel _ hp]
      exact (hdt s t (hBsub hp).2).congr_of_eventuallyEq (hloc _ hp)
    · refine (hsd _ hp).1.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ σ' in 𝓝 s, ((σ', t) : ℝ × ℝ) ∈ B :=
        (Continuous.prodMk continuous_id continuous_const).continuousAt.preimage_mem_nhds
          (hBo.mem_nhds hp)
      filter_upwards [hev] with σ' hσ'
      exact hdens _ hσ'
  · exact (cΦ.mono hBsub).congr fun p hp => hread p hp
  · exact (cU.mono hBsub).congr fun p hp => hvel p hp
  · -- joint continuity of `D₂`
    have cg : ContinuousOn (fun q : ℝ × ℝ => M.g (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := M.g) (f := fun q : ℝ × ℝ => Φ q.1 q.2) (x := q)
        (M.contDiffAt_g (hΦU q hq)).continuousAt ((cΦ.mono hBsub) q hq)
    have cDg : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ M.g (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ M.g) (f := fun q : ℝ × ℝ => Φ q.1 q.2)
        (x := q) (M.contDiffOn_fderiv_g.continuousOn.continuousAt (M.isOpen_U.mem_nhds (hΦU q hq)))
        ((cΦ.mono hBsub) q hq)
    have cD2g : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ M.g) (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ (fderiv ℝ M.g))
        (f := fun q : ℝ × ℝ => Φ q.1 q.2) (x := q)
        ((M.contDiffOn_fderiv_g.continuousOn_fderiv_of_isOpen M.isOpen_U le_rfl).continuousAt
          (M.isOpen_U.mem_nhds (hΦU q hq))) ((cΦ.mono hBsub) q hq)
    have cΦ₁' := cΦ₁.mono hBsub
    have cΦ₂' := cΦ₂.mono hBsub
    have cU' := cU.mono hBsub
    have cU₁' := cU₁.mono hBsub
    have cU₂' := cU₂.mono hBsub
    have cA : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ M.g (Φ q.1 q.2) (Φ₁ q.1 q.2) (U q.1 q.2) +
        M.g (Φ q.1 q.2) (U₁ q.1 q.2)) B :=
      ((cDg.clm_apply cΦ₁').clm_apply cU').add (cg.clm_apply cU₁')
    refine ⟨?_, (cA.clm_apply cU').add ((cg.clm_apply cU').clm_apply cU₁')⟩
    exact ((((((cD2g.clm_apply cΦ₁').clm_apply cΦ₁').add (cDg.clm_apply cΦ₂')).clm_apply cU').add
      ((cDg.clm_apply cΦ₁').clm_apply cU₁') |>.add (((cDg.clm_apply cΦ₁').clm_apply cU₁').add
        (cg.clm_apply cU₂'))).clm_apply cU' |>.add (cA.clm_apply cU₁')).add
      ((cA.clm_apply cU₁').add ((cg.clm_apply cU').clm_apply cU₂'))

/-! ### Helpers for G38 -/

theorem coeffs_of_box (S : LorentzSpacetimeC2 E X) {F : ℝ → ℝ → X} {t η : ℝ} {D₁ D₂ : ℝ → ℝ → ℝ}
    (hη : 0 < η) (h : ∀ s ∈ Ioo (-η) η, HasDerivAt (fun σ' => famDensity S F σ' t) (D₁ s t) s ∧
      HasDerivAt (fun σ' => D₁ σ' t) (D₂ s t) s) :
    famFirst S F t = D₁ 0 t ∧ famSecond S F t = D₂ 0 t := by
  have hev : deriv (fun s => famDensity S F s t) =ᶠ[𝓝 0] fun s => D₁ s t :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) hη) fun s hs => (h s hs).1.deriv
  refine ⟨by rw [famFirst, hev.eq_of_nhds], ?_⟩
  rw [famSecond, hev.deriv_eq]
  exact (h 0 ⟨by linarith, hη⟩).2.deriv

theorem first_of_coeffs {S : LorentzSpacetimeC2 E X} {c : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ}
    (h : HasFamCoeffs S c t Q₁ Q₂) : famFirst S c t = Q₁ := by
  obtain ⟨D₁, h1, h2, -⟩ := h
  have hev : deriv (fun s => famDensity S c s t) =ᶠ[𝓝 0] D₁ := h1.mono fun s hs => hs.deriv
  rw [famFirst, hev.eq_of_nhds, h2]

theorem famDensity_eq_of_local (S : LorentzSpacetimeC2 E X) {F G : ℝ → ℝ → X} {a c t : ℝ}
    (ht : t ∈ Ioo a c) (h : ∀ s, ∀ r ∈ Ioo a c, F s r = G s r) (s : ℝ) :
    famDensity S F s t = famDensity S G s t :=
  gA_vel_congr S (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun r hr => h s r hr)

theorem screen_cov (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hs : ∀ t ∈ I, S.gA γ V (vel γ) t = 0)
    {t : ℝ} (ht : t ∈ I) : S.gA γ (S.covDA γ V) (vel γ) t = 0 := by
  have h := hasDerivAt_gAV S hγ hV ht
  have h0 : HasDerivAt (S.gA γ V (vel γ)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hγ.1.mem_nhds ht) fun r hr => hs r hr)
  exact h.unique h0

theorem geo_c1 (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) : C1CurveAt (E := E) γ t := by
  set e := chartAt E (γ t) with hedef
  have he : e ∈ atlas E X := chart_mem_atlas E (γ t)
  have hcont : ContinuousAt γ t := hγ.continuousAt S ht
  have hK : I ∩ γ ⁻¹' e.source ∈ 𝓝 t := inter_mem (hγ.1.mem_nhds ht)
    (hcont.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source E (γ t))))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hK
  have hsub : Ioo (t - ρ) (t + ρ) ⊆ I ∩ γ ⁻¹' e.source := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hgeo := hγ.chart S he isOpen_Ioo isPreconnected_Ioo ⟨t, by linarith, by linarith⟩
    (fun r hr => (hsub hr).1) (fun r hr => (hsub hr).2)
  exact ⟨hcont, c1_of_hasDerivAt_Ioo ⟨by linarith, by linarith⟩ (fun r hr => hgeo.hasDerivAt r hr)
    (fun r hr => (hgeo.hasDerivAt_deriv r hr).continuousAt.continuousWithinAt)⟩

theorem vel_ne_of_norm (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {t : ℝ}
    (hcd : CurveDiffAt (E := E) γ t) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hte : γ t ∈ e.source) {L : E}
    (hn : (S.metric e he).g (e (γ t)) L (deriv (fun r => e (γ r)) t) = -1) :
    vel (E := E) γ t ≠ 0 := by
  intro h0
  have h := deriv_chart hcd he hte
  rw [h] at hn
  simp only [rep, h0, map_zero] at hn
  norm_num at hn

theorem nu_piece {Q Qi : ℝ → ℝ} {avg a c l r : ℝ} (hla : l < a) (hac : a ≤ c) (hcr : c < r)
    (hQi : ContinuousOn Qi (Ioo l r)) (hQQ : ∀ t ∈ Ioo a c, Q t = Qi t)
    {ν : ℝ → ℝ} (hν : ∀ t ∈ Icc a c, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)) :
    ∃ νi : ℝ → ℝ, (∀ t ∈ Ioo l r, HasDerivAt νi ((Qi t - avg) / 4) t) ∧
      ContinuousOn (fun t => (Qi t - avg) / 4) (Ioo l r) ∧ ∀ t ∈ Icc a c, νi t = ν t := by
  have hc : ContinuousOn (fun x => Qi x - avg) (Ioo l r) := hQi.sub continuousOn_const
  have hii : ∀ t ∈ Ioo l r, IntervalIntegrable (fun x => Qi x - avg) volume a t := fun t ht =>
    (hc.mono fun x hx => ⟨lt_of_lt_of_le (lt_min hla ht.1) hx.1,
      lt_of_le_of_lt hx.2 (max_lt (by linarith) ht.2)⟩).intervalIntegrable
  refine ⟨fun t => ν a + 1 / 4 * ∫ x in a..t, (Qi x - avg), fun t ht => ?_,
    hc.div_const 4, fun t ht => ?_⟩
  · have h := intervalIntegral.integral_hasDerivAt_right (hii t ht)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
    exact (h.const_mul (1 / 4)).const_add (ν a) |>.congr_deriv (by ring)
  · rw [hν t ht]
    show ν a + 1 / 4 * ∫ x in a..t, (Qi x - avg) = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)
    congr 2
    refine (SG35Spec.integral_congr_Ioo' ht.1 (hii t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      fun x hx => ?_).2.symm
    rw [hQQ x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩]

/-- The splice at `t₁` for small `s` (affine transition). -/
theorem splice_eventually {c e₂ : OpenPartialHomeomorph X E} {y₀ v₁ v₂ : E}
    (haff : IsAffineAlongAt c e₂ y₀ v₁ v₂) {F : ℝ → X} {α : ℝ → ℝ} (hF : ContinuousAt F 0)
    (hF0 : F 0 ∈ c.source) (hy : c (F 0) = y₀) (hα : ContinuousAt α 0) (hα0 : α 0 = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), c.symm (c (F s) + α s • v₁) = e₂.symm (e₂ (F s) + α s • v₂) := by
  obtain ⟨U, hU, -, hUaff⟩ := haff
  have hl : ContinuousAt (fun s => c (F s)) 0 :=
    ContinuousAt.comp (g := c) (f := F) (x := 0) (c.continuousAt hF0) hF
  have h2 : ContinuousAt (fun s => c (F s) + α s • v₁) 0 := hl.add (hα.smul continuousAt_const)
  have e1 : (fun s => c (F s)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := hl.preimage_mem_nhds (by rw [hy]; exact hU)
  have e2 : (fun s => c (F s) + α s • v₁) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    h2.preimage_mem_nhds (by simpa [hy, hα0] using hU)
  have e3 : F ⁻¹' c.source ∈ 𝓝 (0 : ℝ) := hF.preimage_mem_nhds (c.open_source.mem_nhds hF0)
  filter_upwards [e1, e2, e3] with s hs1 hs2 hs3
  obtain ⟨-, h2', h3⟩ := hUaff _ hs1 (α s) hs2
  rw [c.left_inv hs3] at h3
  rw [← h3, e₂.left_inv h2']

set_option maxHeartbeats 4000000 in
theorem head_piece_tl (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀)) (hτ : 0 < τ)
    (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source)
    (hnull : ∀ t ∈ normalDom S σ ℓ u₀,
      S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0)
    {L : ℝ → E} (hL : ContDiff ℝ 1 L)
    (hn : ∀ t ∈ Icc 0 τ, (S.metric (chartAt E (σ u₀)) (chart_mem_atlas E (σ u₀))).g
      (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (L t)
      (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) = -1)
    {Q : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ℓ u₀ w V τ s t) t)
    (hQ1 : ∀ t ∈ Ioo 0 τ, famFirst S (fun s t => headVar S σ ℓ u₀ w V τ s t) t = 0)
    {ν : ℝ → ℝ} (hν : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg))
    (hfut : S.IsFutureVecC2 (normalGeo S σ ℓ u₀ 0) (vel (normalGeo S σ ℓ u₀) 0)) :
    ∃ (νH : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ t ∈ Icc 0 τ, νH t = ν t) ∧
      ∀ s : ℝ, s ≠ 0 → |s| < δ →
        S.TLPiece (chartCorr (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t) νH L s) 0 τ := by
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIcc : Icc 0 τ ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hτD
  obtain ⟨η, l, r, D₁, D₂, hη, hl, hr, hsubI, hF0, hbox, hx, hu, hD2, hD1⟩ :=
    head_box S σ ℓ u₀ w hσ V τ hV hτ hτD hsrc
  have hcoef : ∀ t ∈ Ioo 0 τ, famFirst S (fun s t => headVar S σ ℓ u₀ w V τ s t) t = D₁ 0 t ∧
      famSecond S (fun s t => headVar S σ ℓ u₀ w V τ s t) t = D₂ 0 t := fun t ht =>
    coeffs_of_box S hη (fun s hs => ⟨(hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.1,
      (hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2⟩)
  have hD10 : ∀ t ∈ Icc 0 τ, D₁ 0 t = 0 := by
    intro t ht
    refine zero_of_cont_Ioo hτ ht ?_ fun r' hr' => by rw [← (hcoef r' hr').1, hQ1 r' hr']
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ => D₁ p.1 p.2) (f := fun r : ℝ => ((0 : ℝ), r))
      (x := t) (hD1.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith, hη⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩))
      (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hQc : ContinuousOn (fun t => D₂ 0 t) (Ioo l r) :=
    hD2.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨by linarith, hη⟩, ht⟩
  obtain ⟨νH, hνHd, hνHc, hνHeq⟩ := nu_piece (avg := avg) hl hτ.le hr hQc
    (fun t ht => by rw [hQ t ht]; exact (hcoef t ht).2) hν
  obtain ⟨δ, hδ, hTL⟩ := (correctedPieceCriterion S (fun s t => headVar S σ ℓ u₀ w V τ s t)
    (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) (chartAt E (σ u₀)) (chart_mem_atlas E (σ u₀)) νH
    (fun t => (D₂ 0 t - avg) / 4) L (deriv L) D₁ D₂ 0 τ η l r hγ hsubI hl hτ hr hη hF0 hbox hx hu
    hD2 (fun t ht => ⟨hνHd t ht, ((hL.differentiable one_ne_zero) t).hasDerivAt⟩) hνHc
    (hL.continuous_deriv le_rfl).continuousOn hn
    (fun t ht => by
      have h : (fun s t => headVar S σ ℓ u₀ w V τ s t) 0 =ᶠ[𝓝 t] normalGeo S σ ℓ u₀ :=
        Filter.mem_of_superset (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
          fun r' hr' => hF0 r' hr'
      show S.gA _ (vel _) (vel _) t = 0
      rw [gA_vel_congr S h]; exact hnull t (hIcc ht)) hD10).2
    (fun t _ => by linarith) hfut
  exact ⟨νH, δ, hδ, hνHeq, hTL⟩


end SG40Spec

end SingularityLab.Geometry
