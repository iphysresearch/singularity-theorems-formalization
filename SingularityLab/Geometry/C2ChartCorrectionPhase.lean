import SingularityLab.Geometry.SG40Q2

/-!
Actual C² chart corrections on finite atlas cells.

Actual chart correction phase on ANY closed atlas cell inside a genuine SG40 open box.
The displayed velocity is derived by differentiating the actual corrected curve, including
the inverse-chart identity on an OPEN target neighbourhood. Compactness constructs one
smaller closed parameter box. No source/phase/C¹ conclusion is supplied by a provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap
open SG35Spec SG38Spec SG39Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual chart velocity formula of the displayed longitudinal correction. -/
noncomputable def c2ChartCorrVelocity (e : OpenPartialHomeomorph X E)
    (F : ℝ → ℝ → X) (ν : ℝ → ℝ) (L : ℝ → E) (p : ℝ × ℝ) : E :=
  famVelRead e F p + p.1 ^ 2 • deriv (fun r => ν r • L r) p.2

/-- A genuine raw SG40 box and constructed C¹ ν/L extensions give all actual phase and C¹
facts required by the nonlinear local repair theorem on the smaller closed cell box. -/
theorem c2_chartCorr_phase_box (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {F : ℝ → ℝ → X} {ν : ℝ → ℝ} {L : ℝ → E} {a b η l r : ℝ}
    (hη : 0 < η) (hla : l < a) (hbr : b < r)
    (hbox : ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r, F s t ∈ e.source ∧
      HasDerivAt (fun z => e (F s z)) (famVelRead e F (s, t)) t)
    (hx : ContinuousOn (famRead e F) (Ioo (-η) η ×ˢ Ioo l r))
    (hu : ContinuousOn (famVelRead e F) (Ioo (-η) η ×ˢ Ioo l r))
    (hν : ContDiff ℝ 1 ν) (hL : ContDiff ℝ 1 L) :
    ∃ ρ > 0, ρ ≤ η ∧
      (∀ s : ℝ, |s| ≤ ρ → ∀ t ∈ Icc a b, chartCorr e F ν L s t ∈ e.source) ∧
      ContinuousOn (fun p : ℝ × ℝ => e (chartCorr e F ν L p.1 p.2))
        (Icc (-ρ) ρ ×ˢ Icc a b) ∧
      ContinuousOn (c2ChartCorrVelocity e F ν L) (Icc (-ρ) ρ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b,
        ContinuousAt (fun p : ℝ × ℝ => chartCorr e F ν L p.1 p.2) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => e (chartCorr e F ν L p.1 p.2)) (0, t) ∧
        ContinuousAt (c2ChartCorrVelocity e F ν L) (0, t) ∧
        chartCorr e F ν L 0 t = F 0 t) ∧
      ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b,
        HasDerivAt (fun z => e (chartCorr e F ν L s z))
          (c2ChartCorrVelocity e F ν L (s, t)) t ∧
        ContDiffAt ℝ 1 (fun z => e (chartCorr e F ν L s z)) t ∧
        C1CurveAt (E := E) (chartCorr e F ν L s) t ∧
        famDensity S (chartCorr e F ν L) s t = (S.metric e he).g
          (e (chartCorr e F ν L s t)) (c2ChartCorrVelocity e F ν L (s, t))
          (c2ChartCorrVelocity e F ν L (s, t)) := by
  let B : Set (ℝ × ℝ) := Ioo (-η) η ×ˢ Ioo l r
  let N : ℝ → E := fun t => ν t • L t
  let Y : ℝ × ℝ → E := fun p => famRead e F p + p.1 ^ 2 • N p.2
  let W : Set (ℝ × ℝ) := B ∩ Y ⁻¹' e.target
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hN : ContDiff ℝ 1 N := hν.smul hL
  have hNc : Continuous N := hN.continuous
  have hN'c : Continuous (deriv N) := hN.continuous_deriv le_rfl
  have hY : ContinuousOn Y B := hx.add ((continuousOn_fst.pow 2).smul
    (hNc.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)))
  have hU : ContinuousOn (c2ChartCorrVelocity e F ν L) B :=
    hu.add ((continuousOn_fst.pow 2).smul
      (hN'c.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)))
  have hWo : IsOpen W := hY.isOpen_inter_preimage hBo e.open_target
  have h0η : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have htime : ∀ t ∈ Icc a b, t ∈ Ioo l r := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hW0 : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ W := by
    intro t ht
    refine ⟨⟨h0η, htime t ht⟩, ?_⟩
    change Y (0, t) ∈ e.target
    simpa only [Y, famRead, zero_pow two_ne_zero, zero_smul, add_zero] using
      e.map_source (hbox 0 h0η t (htime t ht)).1
  obtain ⟨δ, hδ, hδbox⟩ := box_Icc hWo hW0
  let ρ : ℝ := min δ (η / 2)
  have hρ : 0 < ρ := lt_min hδ (half_pos hη)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρη : ρ ≤ η := (min_le_right _ _).trans (half_le_self hη.le)
  have hsmallW : Icc (-ρ) ρ ×ˢ Icc a b ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact hδbox s (abs_le.mp ((abs_le.mpr hs).trans hρδ)) t ht
  have hCorr : ∀ p : ℝ × ℝ, chartCorr e F ν L p.1 p.2 = e.symm (Y p) := by
    intro p
    simp only [chartCorr, Y, famRead, N, mul_smul]
  have hread : ∀ p ∈ W, e (chartCorr e F ν L p.1 p.2) = Y p := by
    intro p hp
    rw [hCorr p, e.right_inv hp.2]
  have hsrc : ∀ p ∈ W, chartCorr e F ν L p.1 p.2 ∈ e.source := by
    intro p hp
    rw [hCorr p]
    exact e.map_target hp.2
  have hreadC : ContinuousOn (fun p : ℝ × ℝ => e (chartCorr e F ν L p.1 p.2)) W :=
    (hY.mono inter_subset_left).congr (fun p hp => hread p hp)
  have hkin : ∀ s t, (s, t) ∈ W →
      HasDerivAt (fun z => e (chartCorr e F ν L s z))
        (c2ChartCorrVelocity e F ν L (s, t)) t ∧
      ContDiffAt ℝ 1 (fun z => e (chartCorr e F ν L s z)) t ∧
      ContinuousAt (chartCorr e F ν L s) t := by
    intro s t hp
    have hs := hp.1.1
    have ht := hp.1.2
    have hraw : ContDiffAt ℝ 1 (fun z => e (F s z)) t := by
      apply c1_of_hasDerivAt_Ioo ht (fun z hz => (hbox s hs z hz).2)
      exact hu.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hs, hz⟩)
    have hYd : HasDerivAt (fun z => Y (s, z))
        (c2ChartCorrVelocity e F ν L (s, t)) t :=
      (hbox s hs t ht).2.add (((hN.differentiable one_ne_zero) t).hasDerivAt.const_smul (s ^ 2))
    have hYc1 : ContDiffAt ℝ 1 (fun z => Y (s, z)) t :=
      hraw.add ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => s ^ 2) t).smul hN.contDiffAt)
    have heq : (fun z => e (chartCorr e F ν L s z)) =ᶠ[𝓝 t] (fun z => Y (s, z)) := by
      filter_upwards [hYd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hp.2)] with z hz
      rw [hCorr (s, z), e.right_inv hz]
    have hcont : ContinuousAt (chartCorr e F ν L s) t := by
      have hc : ContinuousAt (fun z : ℝ => e.symm (Y (s, z))) t :=
        ContinuousAt.comp (g := e.symm) (f := fun z : ℝ => Y (s, z))
          (e.continuousAt_symm hp.2) hYd.continuousAt
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun z => hCorr (s, z))
    exact ⟨hYd.congr_of_eventuallyEq heq, hYc1.congr_of_eventuallyEq heq, hcont⟩
  refine ⟨ρ, hρ, hρη, ?_, hreadC.mono hsmallW,
    hU.mono (hsmallW.trans inter_subset_left), ?_, ?_⟩
  · intro s hs t ht
    exact hsrc (s, t) (hsmallW (show (s, t) ∈ Icc (-ρ) ρ ×ˢ Icc a b from ⟨abs_le.mp hs, ht⟩))
  · intro t ht
    have hp := hW0 t ht
    have hYat := hY.continuousAt (hBo.mem_nhds hp.1)
    have hactual : ContinuousAt (fun p : ℝ × ℝ => chartCorr e F ν L p.1 p.2) (0, t) := by
      have hc := (e.continuousAt_symm hp.2).comp hYat
      exact hc.congr_of_eventuallyEq (Eventually.of_forall hCorr)
    exact ⟨hactual, hreadC.continuousAt (hWo.mem_nhds hp),
      hU.continuousAt (hBo.mem_nhds hp.1), chartCorr_zero e F ν L t (hbox 0 h0η t (htime t ht)).1⟩
  · intro s hs t ht
    have hp : (s, t) ∈ W := hsmallW
      (show (s, t) ∈ Icc (-ρ) ρ ×ˢ Icc a b from ⟨abs_le.mp hs.le, ht⟩)
    obtain ⟨hd, hc1, hc⟩ := hkin s t hp
    have hC1 : C1CurveAt (E := E) (chartCorr e F ν L s) t :=
      c1CurveAt_of_chart he hc (hsrc (s, t) hp) hc1
    refine ⟨hd, hc1, hC1, ?_⟩
    have hcd := curveDiffAt_of_chart hc he (hsrc (s, t) hp) hd.differentiableAt
    show S.gA (chartCorr e F ν L s) (vel (chartCorr e F ν L s))
      (vel (chartCorr e F ν L s)) t = _
    rw [S.gA_vel_chart hcd he (hsrc (s, t) hp), hd.deriv]

end SingularityLab.Geometry
