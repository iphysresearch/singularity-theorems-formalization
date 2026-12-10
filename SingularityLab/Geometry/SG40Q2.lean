import SingularityLab.Geometry.SG40Conn

/-!
# SG-40 general proofs, part 5: the radial pieces as G37 pieces, G38 and the root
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

/-! ### The corrected pieces as G37 pieces -/

set_option maxHeartbeats 8000000 in
theorem radial_piece_tl (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {a c : ℝ} (hac : a < c)
    (hsub : Icc a c ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a c, γ t ∈ e.source) (hnull : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0)
    (hscr : ∀ t ∈ I, S.gA γ V (vel γ) t = 0) {L : ℝ → E} (hL : ContDiff ℝ 1 L)
    (hn : ∀ t ∈ Icc a c, (S.metric e he).g (e (γ t)) (L t) (deriv (fun r => e (γ r)) t) = -1)
    {Q : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo a c, Q t = famSecond S (radialFam S γ V) t) {ν : ℝ → ℝ}
    (hν : ∀ t ∈ Icc a c, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg))
    (hfut : S.IsFutureVecC2 (γ a) (vel γ a)) :
    ∃ (νi : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ t ∈ Icc a c, νi t = ν t) ∧
      ∀ s : ℝ, s ≠ 0 → |s| < δ → S.TLPiece (chartCorr e (radialFam S γ V) νi L s) a c := by
  obtain ⟨η, l, r, hη, hl, hr, hsubI, hF0, hbox, hx, hu, hD2, hbase⟩ :=
    radial_box S hγ hV hac hsub he hsrc
  have hcoef : ∀ t ∈ Ioo a c, Q t = 2 * SG23Spec.gSecond S γ V 0 t := fun t ht => by
    rw [hQ t ht]
    exact (coeffs_of_box S hη (D₁ := fun s t => 2 * SG23Spec.gPU S γ V s t)
      (D₂ := fun s t => 2 * SG23Spec.gSecond S γ V s t)
      (fun s hs => ⟨(hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.1,
        (hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2⟩)).2
  have hQc : ContinuousOn (fun t => 2 * SG23Spec.gSecond S γ V 0 t) (Ioo l r) := by
    have h := ContinuousOn.comp (g := fun p : ℝ × ℝ => 2 * SG23Spec.gSecond S γ V p.1 p.2)
      (f := fun t : ℝ => ((0 : ℝ), t)) (s := Ioo l r) hD2
      (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨by linarith, hη⟩, ht⟩
    simpa only [Function.comp_def] using h
  obtain ⟨νi, hνid, hνic, hνieq⟩ := nu_piece (avg := avg) hl hac.le hr hQc hcoef hν
  obtain ⟨δ, hδ, hTL⟩ := (correctedPieceCriterion S (radialFam S γ V) γ I e he νi
    (fun t => (2 * SG23Spec.gSecond S γ V 0 t - avg) / 4) L (deriv L)
    (fun s t => 2 * SG23Spec.gPU S γ V s t) (fun s t => 2 * SG23Spec.gSecond S γ V s t)
    a c η l r hγ hsubI hl hac hr hη hF0 hbox hx hu hD2
    (fun t ht => ⟨hνid t ht, ((hL.differentiable one_ne_zero) t).hasDerivAt⟩) hνic
    (hL.continuous_deriv le_rfl).continuousOn hn
    (fun t ht => by
      have h : radialFam S γ V 0 =ᶠ[𝓝 t] γ := Filter.mem_of_superset (Ioo_mem_nhds
        (by linarith [ht.1]) (by linarith [ht.2])) fun r' hr' => hF0 r' hr'
      show S.gA (radialFam S γ V 0) (vel (radialFam S γ V 0)) (vel (radialFam S γ V 0)) t = 0
      rw [gA_vel_congr S h]; exact hnull t (hsub ht))
    (fun t ht => by
      show 2 * SG23Spec.gPU S γ V 0 t = 0
      rw [(hbase t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
        screen_cov S hγ hV hscr (hsub ht), mul_zero])).2
    (fun t _ => by
      show 2 * SG23Spec.gSecond S γ V 0 t - 4 * ((2 * SG23Spec.gSecond S γ V 0 t - avg) / 4) < 0
      generalize SG23Spec.gSecond S γ V 0 t = q
      linarith) hfut
  exact ⟨νi, δ, hδ, hνieq, hTL⟩

set_option maxHeartbeats 4000000 in
theorem surfaceFamilyConnection (S : LorentzSpacetimeC2 E X) : SurfaceFamilyConnection S := by
  intro d σ ℓ u₀ w hσ hfut V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hs1 hs2 e₂ he₂ L₁ L₂
    hsrc1 hsrc2 hL₁ hL₂ hn1 hn2 haff hSI
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIcc : Icc 0 b ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hbD
  have hsrc0 : ∀ t ∈ Icc 0 τ, γ t ∈ c.source := fun t ht => hsrc1 t ⟨ht.1, ht.2.trans hτt.le⟩
  have hb0 : (0 : ℝ) ≤ b := by linarith
  obtain ⟨hnull, hfut0⟩ := normalBaseNullFuture S d σ ℓ u₀ hσ
  have hfutγ0 := hfut0 hfut
  -- G34 data
  obtain ⟨hH1, -, -, -, -, hc1, hc2, hc3, hQint, -, hQtot, -⟩ := surfaceDensityIndex S d σ ℓ u₀ w hσ
    V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc0
  set avg := 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b with havgdef
  have havg : avg < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  set Q := famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) with hQdef
  set ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg) with hνdef
  have hQi : IntervalIntegrable (fun x => Q x - avg) volume 0 b := hQint.sub intervalIntegrable_const
  have hQi' : ∀ a ∈ Icc 0 b, IntervalIntegrable (fun x => Q x - avg) volume 0 a := fun a ha =>
    hQi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hb0]; exact ha))
  have hν0 : ν 0 = 0 := by simp [hνdef]
  have hνb : ν b = 0 := by
    simp only [hνdef]
    rw [intervalIntegral.integral_sub hQint intervalIntegrable_const, hQtot,
      intervalIntegral.integral_const, smul_eq_mul, havgdef]
    have hbne : b ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hνc : ContinuousOn ν (Icc 0 b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hQi left_mem_uIcc
    rw [uIcc_of_le hb0] at h
    exact continuousOn_const.mul h
  have hpiece_cont : ∀ t ∈ pieceSet τ t₁ b, ContinuousAt Q t := by
    intro t ht
    rcases ht with (ht | ht) | ht
    · exact hc1.continuousAt (isOpen_Ioo.mem_nhds ht)
    · exact hc2.continuousAt (isOpen_Ioo.mem_nhds ht)
    · exact hc3.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hνd : ∀ t ∈ pieceSet τ t₁ b, HasDerivAt ν ((Q t - avg) / 4) t := by
    intro t ht
    have htb := pieceSet_sub hτ hτt hbt ht
    have hQc : ContinuousOn (fun x => Q x - avg) (Ioo 0 b \ {τ, t₁}) := by
      intro x hx
      have hxp : x ∈ pieceSet τ t₁ b := by
        rcases lt_trichotomy x τ with h | h | h
        · exact Or.inl (Or.inl ⟨hx.1.1, h⟩)
        · exact absurd (Or.inl h) hx.2
        · rcases lt_trichotomy x t₁ with h' | h' | h'
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · exact absurd (Or.inr h') hx.2
          · exact Or.inr ⟨h', hx.1.2⟩
      exact ((hpiece_cont x hxp).sub continuousAt_const).continuousWithinAt
    have hO : IsOpen (Ioo 0 b \ {τ, t₁}) := isOpen_Ioo.sdiff (Set.toFinite _).isClosed
    have htO : t ∈ Ioo 0 b \ {τ, t₁} := by
      refine ⟨htb, ?_⟩
      intro hmem
      rcases hmem with h | h
      · rcases ht with (ht | ht) | ht
        · exact absurd h (ne_of_lt ht.2)
        · exact absurd h (ne_of_gt ht.1)
        · linarith [ht.1, hτt]
      · have h : t = t₁ := h
        rcases ht with (ht | ht) | ht
        · linarith [ht.2, hτt]
        · exact absurd h (ne_of_lt ht.2)
        · exact absurd h (ne_of_gt ht.1)
    have h := intervalIntegral.integral_hasDerivAt_right (hQi' t ⟨htb.1.le, htb.2.le⟩)
      (hQc.stronglyMeasurableAtFilter hO t htO) ((hpiece_cont t ht).sub continuousAt_const)
    exact (h.const_mul (1 / 4)).congr_deriv (by ring)
  -- G36: the correction clause, endpoints
  obtain ⟨⟨δ₃₆, hδ₃₆, hend⟩, -, -, -, hcorr, -⟩ := correctedSurfaceFamily S d σ ℓ u₀ w hσ V₁ V₂ τ
    t₁ b hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b e₂ he₂ L₁ L₂ ν hsrc1 hsrc2 hL₁ hL₂ hn1 hn2 haff hνc
    (fun t ht => (hνd t ht).differentiableAt) hν0 hνb
  -- the base is future along `[0,b]`
  have hvne : ∀ t ∈ Icc 0 b, vel (E := E) γ t ≠ 0 := by
    intro t ht
    have hcd : CurveDiffAt (E := E) γ t := hγ.curveDiffAt S (hIcc ht)
    rcases le_total t t₁ with h | h
    · exact vel_ne_of_norm S hcd hc (hsrc1 t ⟨ht.1, h⟩) (hn1 t ⟨ht.1, h⟩)
    · exact vel_ne_of_norm S hcd he₂ (hsrc2 t ⟨h, ht.2⟩) (hn2 t ⟨h, ht.2⟩)
  have hfutγ : ∀ t ∈ Icc 0 b, S.IsFutureVecC2 (γ t) (vel γ t) :=
    causal_future_const S hb0 (fun t ht => geo_c1 S hγ (hIcc ht))
      (fun t ht => (hnull t (hIcc ht)).le) hvne hfutγ0
  -- the explicit profile on the pieces
  have hνsub : ∀ a ∈ Icc 0 b, ∀ t ∈ Icc a b,
      ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg) := fun a ha t ht => by
    simp only [hνdef]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hQi' a ha)
      (hQi.mono_set (by rw [uIcc_of_le hb0, uIcc_of_le ht.1]; exact Icc_subset_Icc ha.1 ht.2))]
    ring
  have hGD : GluedData S σ ℓ u₀ V₁ V₂ τ t₁ b := ⟨hσ, hV₁, hV₂, hτ, hτt, hbt, hbD, hV12, hsrc0⟩
  -- the three pieces (G37)
  have hFH : ∀ t ∈ Ioo 0 τ, ∀ s, famDensity S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s t =
      famDensity S (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) s t := fun t ht =>
    famDensity_eq_of_local S (a := t - 1) (c := τ) ⟨by linarith, ht.2⟩
      fun s r hr => surfFam_eq_head S σ ℓ u₀ w V₁ V₂ hr.2.le s
  obtain ⟨νH, δH, hδH, hνHeq, hTLH⟩ := head_piece_tl S σ ℓ u₀ w hσ V₁ τ hV₁ hτ
    (hIcc ⟨hτ.le, by linarith⟩) hsrc0 hnull hL₁ (fun t ht => hn1 t ⟨ht.1, ht.2.trans hτt.le⟩)
    havg (Q := Q) (fun t ht => by
      show famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t =
        famSecond S (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) t
      unfold famSecond
      rw [show (fun s => famDensity S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s t) =
        fun s => famDensity S (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) s t from funext (hFH t ht)])
    (fun t ht => by
      have h := first_of_coeffs ((hH1 t ht).2)
      unfold famFirst at h ⊢
      rw [show (fun s => famDensity S (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) s t) =
        fun s => famDensity S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s t from (funext (hFH t ht)).symm, h,
        screen_cov S hγ hV₁ hs1 (hIcc ⟨ht.1.le, by linarith [ht.2]⟩), mul_zero])
    (fun t ht => hνsub 0 ⟨le_rfl, hb0⟩ t ⟨ht.1, by linarith [ht.2]⟩) hfutγ0
  obtain ⟨ν1, δ1, hδ1, hν1eq, hTL1⟩ := radial_piece_tl S hγ hV₁ hτt
    (fun t ht => hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩) hc
    (fun t ht => hsrc1 t ⟨by linarith [ht.1], ht.2⟩) hnull hs1 hL₁
    (fun t ht => hn1 t ⟨by linarith [ht.1], ht.2⟩) havg (Q := Q)
    (fun t ht => by
      show famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t = famSecond S (radialFam S γ V₁) t
      unfold famSecond
      rw [funext (famDensity_eq_of_local S (F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
        (G := radialFam S γ V₁) ht fun s r hr => surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hr.1 hr.2.le s)])
    (fun t ht => hνsub τ ⟨hτ.le, by linarith⟩ t ⟨ht.1, by linarith [ht.2]⟩)
    (hfutγ τ ⟨hτ.le, by linarith⟩)
  obtain ⟨ν2, δ2, hδ2, hν2eq, hTL2⟩ := radial_piece_tl S hγ hV₂ hbt
    (fun t ht => hIcc ⟨by linarith [ht.1], ht.2⟩) he₂ hsrc2 hnull hs2 hL₂ hn2 havg (Q := Q)
    (fun t ht => by
      show famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t = famSecond S (radialFam S γ V₂) t
      unfold famSecond
      rw [funext (famDensity_eq_of_local S (F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
        (G := radialFam S γ V₂) (a := t₁) (c := b + 1) ⟨ht.1, by linarith [ht.2]⟩
        fun s r hr => surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ hτt hr.1 s)])
    (fun t ht => hνsub t₁ ⟨by linarith, hbt.le⟩ t ht) (hfutγ t₁ ⟨by linarith, hbt.le⟩)
  -- junctions
  obtain ⟨-, hbr⟩ := surfaceStartBridge S d σ ℓ u₀ w hσ V₁ V₂ t₁ b hV₁ hV₂ (hτ.trans hτt) hbt hbD
    hV0 hV12 hV2b
  obtain ⟨δ₃₅, hvar⟩ := hbr τ hτ hτt hsrc0
  obtain ⟨-, -, -, hδ₃₅, hsl, -⟩ := hvar
  obtain ⟨hFc₁, hF0₁, -⟩ := surfFam_base S w hGD (r := t₁) ⟨by linarith, hbt.le⟩
  have hsp := splice_eventually haff (F := fun s => (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s t₁) (α := fun s => s ^ 2 * ν t₁)
    (ContinuousAt.comp (g := fun p : ℝ × ℝ => (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) p.1 p.2) (f := fun s : ℝ => ((s, t₁) : ℝ × ℝ))
      (x := 0) hFc₁ (Continuous.prodMk continuous_id continuous_const).continuousAt)
    (by show (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) 0 t₁ ∈ c.source; rw [hF0₁]; exact hsrc1 t₁ ⟨by linarith, le_rfl⟩)
    (by show c ((surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) 0 t₁) = c (γ t₁); rw [hF0₁]) (by fun_prop) (by simp)
  obtain ⟨δsp, hδsp, hsp'⟩ := Metric.eventually_nhds_iff.1 hsp
  set δ := min (min (min δ₃₆ δH) (min δ1 δ2)) (min δ₃₅ δsp) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₃₆ hδH) (lt_min hδ1 hδ2)) (lt_min hδ₃₅ hδsp)
  refine ⟨ν, hν0, hνb, hνc, hνd, hcorr, δ, hδ, fun s hs0 hs => ?_⟩
  have hs36 : s ∈ Ioo (-δ₃₆) δ₃₆ := abs_lt.1 (lt_of_lt_of_le hs
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hsH : |s| < δH := lt_of_lt_of_le hs ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hs1' : |s| < δ1 := lt_of_lt_of_le hs ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hs2' : |s| < δ2 := lt_of_lt_of_le hs ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hs35 : s ∈ Ioo (-δ₃₅) δ₃₅ := abs_lt.1 (lt_of_lt_of_le hs ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hssp : dist s 0 < δsp := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hst, hen, -⟩ := hend s hs36
  obtain ⟨-, -, hjτ, -⟩ := hsl s hs35
  refine ⟨hst, hen, ?_⟩
  have hc'1 : ∀ r, r ≤ t₁ → corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s r =
      chartCorr c (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₁ s r := fun r hr => by simp only [corrSurfFam, if_pos hr]; rfl
  have hc'2 : ∀ r, t₁ < r → corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s r =
      chartCorr e₂ (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₂ s r := fun r hr => by
      simp only [corrSurfFam, if_neg (not_le.2 hr)]
  have eqH : EqOn (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s)
      (chartCorr c (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) νH L₁ s) (Icc 0 τ) := fun r hr => by
    rw [hc'1 r (hr.2.trans hτt.le)]
    simp only [chartCorr]
    rw [surfFam_eq_head S σ ℓ u₀ w V₁ V₂ hr.2 s, hνHeq r hr]
  have eq1 : EqOn (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s)
      (chartCorr c (radialFam S γ V₁) ν1 L₁ s) (Icc τ t₁) := fun r hr => by
    rw [hc'1 r hr.2]
    simp only [chartCorr]
    rw [hν1eq r hr]
    have hFr : (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s r = radialFam S γ V₁ s r := by
      rcases hr.1.lt_or_eq with h | h
      · exact surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ h hr.2 s
      · rw [← h, surfFam_eq_head S σ ℓ u₀ w V₁ V₂ le_rfl s]; exact hjτ
    rw [hFr]
  have eq2 : EqOn (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s)
      (chartCorr e₂ (radialFam S γ V₂) ν2 L₂ s) (Icc t₁ b) := fun r hr => by
    have hFr : ∀ r', t₁ ≤ r' → (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) s r' = radialFam S γ V₂ s r' := fun r' hr' => by
      rcases hr'.lt_or_eq with h | h
      · exact surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ hτt h s
      · rw [← h, surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hτt le_rfl s]
        show S.maxGeo (γ t₁) (V₁ t₁) 0 s = S.maxGeo (γ t₁) (V₂ t₁) 0 s
        rw [hV12]
    rcases hr.1.lt_or_eq with h | h
    · rw [hc'2 r h]
      simp only [chartCorr]
      rw [hν2eq r hr, hFr r hr.1]
    · rw [← h, hc'1 t₁ le_rfl]
      have hspl := hsp' hssp
      simp only [chartCorr]
      rw [hspl, hν2eq t₁ ⟨le_rfl, hbt.le⟩, hFr t₁ le_rfl]
  exact PWC2.trans (PWC2.trans (PWC2.piece _ (hTLH s hs0 hsH) eqH)
    (PWC2.piece _ (hTL1 s hs0 hs1') eq1)) (PWC2.piece _ (hTL2 s hs0 hs2') eq2)

/-- **SG-40 main root.** -/
theorem sg40MainRoot (S : LorentzSpacetimeC2 E X) : SG40MainRoot S :=
  ⟨surfFamChartRegular S, correctedSurfaceFamily S, correctionClauseInstance S,
    correctedPieceCriterion S, surfaceFamilyConnection S⟩

end SG40Spec

end SingularityLab.Geometry
