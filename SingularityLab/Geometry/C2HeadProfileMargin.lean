import SingularityLab.Geometry.C2RadialCellMargin

/-!
# Actual surface-start correction with one common negative density margin
Only the genuinely small head [0,τ] lies in the base chart. The actual head_box coefficients
and SG40 uniform Peano theorem construct a global C¹ branch profile and the explicit margin
κ=−avg/4. Profiles are glued by their values; derivative matching is not assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap MeasureTheory
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem c2_head_profile_margin (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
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
    {ν : ℝ → ℝ} (hν : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)) :
    ∃ νe : ℝ → ℝ, ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc 0 τ) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc 0 τ,
        |famDensity S (chartCorr (chartAt E (σ u₀))
          (fun s t => headVar S σ ℓ u₀ w V τ s t) νe L) s t - s ^ 2 / 2 * avg| ≤ ε * s ^ 2) ∧
      0 < -avg / 4 ∧ ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc 0 τ,
        famDensity S (chartCorr (chartAt E (σ u₀))
          (fun s t => headVar S σ ℓ u₀ w V τ s t) νe L) s t ≤ -(-avg / 4) * s ^ 2 := by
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
  have hP0 : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc 0 τ,
      |famDensity S (chartCorr (chartAt E (σ u₀))
        (fun s t => headVar S σ ℓ u₀ w V τ s t) νH L) s t -
        s ^ 2 / 2 * (D₂ 0 t - 4 * ((D₂ 0 t - avg) / 4))| ≤ ε * s ^ 2 :=
    (correctedPieceCriterion S (fun s t => headVar S σ ℓ u₀ w V τ s t)
    (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) (chartAt E (σ u₀)) (chart_mem_atlas E (σ u₀)) νH
    (fun t => (D₂ 0 t - avg) / 4) L (deriv L) D₁ D₂ 0 τ η l r hγ hsubI hl hτ hr hη hF0 hbox hx hu
    hD2 (fun t ht => ⟨hνHd t ht, ((hL.differentiable one_ne_zero) t).hasDerivAt⟩) hνHc
    (hL.continuous_deriv le_rfl).continuousOn hn
    (fun t ht => by
      have h : (fun s t => headVar S σ ℓ u₀ w V τ s t) 0 =ᶠ[𝓝 t] normalGeo S σ ℓ u₀ :=
        Filter.mem_of_superset (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
          fun r' hr' => hF0 r' hr'
      show S.gA _ (vel _) (vel _) t = 0
      rw [gA_vel_congr S h]; exact hnull t (hIcc ht)) hD10).1
  have hC1 : ∀ t ∈ Icc 0 τ, ContDiffAt ℝ 1 νH t := by
    intro t ht
    exact c1_of_hasDerivAt_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩ hνHd hνHc
  obtain ⟨νe, hνe, -, hνeq, hnear⟩ := c2_exists_global_c1_extension_on_cell hC1
  have hdens : ∀ s : ℝ, ∀ t ∈ Icc 0 τ,
      famDensity S (chartCorr (chartAt E (σ u₀))
        (fun s t => headVar S σ ℓ u₀ w V τ s t) νe L) s t =
      famDensity S (chartCorr (chartAt E (σ u₀))
        (fun s t => headVar S σ ℓ u₀ w V τ s t) νH L) s t :=
    fun s t ht => c2_chartCorr_density_eq_of_profile_germ S
      (e := chartAt E (σ u₀)) (F := fun s t => headVar S σ ℓ u₀ w V τ s t)
      (ν := νe) (ν' := νH) (L := L) (s := s) (t := t) (hnear t ht)
  have hP : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc 0 τ,
      |famDensity S (chartCorr (chartAt E (σ u₀))
        (fun s t => headVar S σ ℓ u₀ w V τ s t) νe L) s t - s ^ 2 / 2 * avg| ≤ ε * s ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hP0 ε hε
    refine ⟨δ, hδ, fun s hs t ht => ?_⟩
    have hc : D₂ 0 t - 4 * ((D₂ 0 t - avg) / 4) = avg := by ring
    rw [hdens s t ht]
    simpa only [hc] using hbound s hs t ht
  obtain ⟨hκ, δ, hδ, hmargin⟩ := c2_constant_peano_negative_margin havg hP
  exact ⟨νe, hνe, fun t ht => (hνeq ht).trans (hνHeq t ht), hP, hκ, δ, hδ, hmargin⟩

end SingularityLab.Geometry
