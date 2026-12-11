import SingularityLab.Geometry.C2HeadProfileMargin
import SingularityLab.Geometry.C2CellBaseGeometry

/-!
The actual small head canonical family is constructed from
the genuine normal ray, ONE physical null-frame partner, actual SG39 variation inputs and
the actual coefficient primitive. The first coefficient is proved by the production
surfaceDensityIndex/screen_cov helper. The moved start is EXACTLY σ(u₀+s•w).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Actual canonical corrected small head, including its EXACT same-surface moved start.
No raw-phase/negative-margin/TLPiece/Chron provider is used. -/
theorem c2_head_cell_construction (S : LorentzSpacetimeC2 E X)
    {d k : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {n : ℝ → E} {screen : Fin k → ℝ → E}
    (F : S.IsNullFrameAlong (normalGeo S σ ell u₀) n screen (normalDom S σ ell u₀))
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hscr : ∀ t ∈ normalDom S σ ell u₀,
      S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0)
    {Q ν : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ell u₀ w V₁ τ s t) t)
    (hν : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg))
    (hν0 : ν 0 = 0) :
    ∃ (Le : ℝ → E) (νe : ℝ → ℝ) (ρ : ℝ),
      ContDiff ℝ 1 Le ∧ EqOn Le (rep (chartAt E (σ u₀)) (normalGeo S σ ell u₀) n) (Icc 0 τ) ∧
      ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc 0 τ) ∧ 0 < ρ ∧ 0 < -avg / 4 ∧
      let e := chartAt E (σ u₀)
      let C : ℝ → ℝ → X := chartCorr e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le
      let velC : ℝ → ℝ → E := fun s t =>
        c2ChartCorrVelocity e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le (s, t)
      (∀ s : ℝ, |s| < ρ → C s 0 = σ (u₀ + s • w)) ∧
      (∀ s : ℝ, |s| ≤ ρ → ∀ t ∈ Icc 0 τ, C s t ∈ e.source) ∧
      ContinuousOn (fun p : ℝ × ℝ => e (C p.1 p.2)) (Icc (-ρ) ρ ×ˢ Icc 0 τ) ∧
      ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-ρ) ρ ×ˢ Icc 0 τ) ∧
      (∀ t ∈ Icc 0 τ,
        (fun r => headVar S σ ell u₀ w V₁ τ 0 r) =ᶠ[𝓝 t] normalGeo S σ ell u₀ ∧
        C 0 t = normalGeo S σ ell u₀ t ∧
        ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => e (C p.1 p.2)) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
      ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc 0 τ,
        HasDerivAt (fun r => e (C s r)) (velC s t) t ∧
        ContDiffAt ℝ 1 (fun r => e (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
        (S.metric e (chart_mem_atlas E (σ u₀))).g (e (C s t)) (velC s t) (velC s t) ≤
          -(-avg / 4) * s ^ 2 := by
  let e := chartAt E (σ u₀)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ u₀)
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hτD : τ ∈ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hbD
    ⟨hτ.le, by linarith⟩
  have hsub : Icc 0 τ ⊆ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hτD
  obtain ⟨Le, hLe, -, hLeq, -, hn⟩ := c2_nullFrame_chart_partner_extension S F he hsub hsrc
  have hfirst : ∀ t ∈ Ioo 0 τ, famFirst S (fun s r => headVar S σ ell u₀ w V₁ τ s r) t = 0 :=
    c2_surface_head_first_zero S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc hscr
  obtain ⟨νe, hνe, hνeq, -, hκ, δm, hδm, hmargin⟩ :=
    c2_head_profile_margin S σ ell u₀ w hσ V₁ τ hV₁ hτ hτD hsrc F.null hLe hn
      havg hQ hfirst hν
  obtain ⟨η, l, r, D₁, D₂, hη, hl, hr, -, hF0, hbox, hx, hu, -, -⟩ :=
    head_box S σ ell u₀ w hσ V₁ τ hV₁ hτ hτD hsrc
  obtain ⟨ρp, hρp, hρpη, hsource, hread, hvel, hcentral, hkin⟩ :=
    c2_chartCorr_phase_box S he (F := fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (ν := νe) (L := Le) (a := 0) (b := τ) (η := η) (l := l) (r := r) hη hl hr
      (fun s hs t ht => ⟨(hbox s hs t ht).1, (hbox s hs t ht).2.1⟩) hx hu hνe hLe
  obtain ⟨δh, hδh, hhead, -⟩ := head_aux S σ ell u₀ w hσ V₁ τ hV₁ hV0 hτ hτD hsrc
  let ρ : ℝ := min (min ρp δm) δh
  have hρ : 0 < ρ := lt_min (lt_min hρp hδm) hδh
  have hρp' : ρ ≤ ρp := (min_le_left _ _).trans (min_le_left _ _)
  have hρm : ρ ≤ δm := (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ δh := min_le_right _ _
  have hstrip : Icc (-ρ) ρ ×ˢ Icc 0 τ ⊆ Icc (-ρp) ρp ×ˢ Icc 0 τ := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans hρp'⟩, hp.2⟩
  have htime : ∀ t ∈ Icc 0 τ, t ∈ Ioo l r :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Le, νe, ρ, hLe, hLeq, hνe, hνeq, hρ, hκ, ?_,
    (fun s hs t ht => hsource s (hs.trans hρp') t ht), hread.mono hstrip,
    hvel.mono hstrip, ?_, ?_⟩
  · intro s hs
    have hsη : s ∈ Ioo (-η) η := abs_lt.mp (hs.trans_le (hρp'.trans hρpη))
    have hsδ : s ∈ Ioo (-δh) δh := abs_lt.mp (hs.trans_le hρh)
    have hsrcH : headVar S σ ell u₀ w V₁ τ s 0 ∈ e.source :=
      (hbox s hsη 0 (htime 0 ⟨le_rfl, hτ.le⟩)).1
    have hνe0 : νe 0 = 0 := (hνeq ⟨le_rfl, hτ.le⟩).trans hν0
    have hstart : chartCorr e (fun s t => headVar S σ ell u₀ w V₁ τ s t) νe Le s 0 =
        headVar S σ ell u₀ w V₁ τ s 0 := by
      simp only [chartCorr, hνe0, mul_zero, zero_smul, add_zero]
      exact e.left_inv hsrcH
    exact hstart.trans (hhead.1 s hsδ).1
  · intro t ht
    have hc := hcentral t ht
    have hbase : (fun r => headVar S σ ell u₀ w V₁ τ 0 r) =ᶠ[𝓝 t]
        normalGeo S σ ell u₀ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds (htime t ht)) (fun r hr => hF0 r hr)
    exact ⟨hbase, hc.2.2.2.trans (hF0 t (htime t ht)), hc.1, hc.2.1, hc.2.2.1⟩
  · intro s hs t ht
    have hk := hkin s (hs.trans_le hρp') t ht
    refine ⟨hk.1, hk.2.1, hk.2.2.1, ?_⟩
    rw [← hk.2.2.2]
    exact hmargin s (hs.trans_le hρm) t ht

end SingularityLab.Geometry
