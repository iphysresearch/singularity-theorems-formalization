import SingularityLab.Geometry.SG40Ctl
import SingularityLab.Geometry.SG40Q2

/-!
# SG-40 consumers (through the SG-40 general theorems G36a/G36/G36b/G38)

The actual corrected SG-35 mixed family `corrB` in `TwoChart.S`: the G35(a) clause instantiated,
the correction in both atlas charts on the overlap, and actual piecewise `C¹` future timelike slices
from `σ(s w_B)` to `γ(5/2)` across both charts (not future for the reversed orientation).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec.Control

open ContinuousLinearMap Filter Topology Set MeasureTheory SG32Spec SG34Spec SG35Spec SG36Spec
  SG38Spec SG38Spec.Control TwoChart SG39Spec SG39Spec.Control SG40Spec

/-! ### The data of the general theorems in `TwoChart.S` -/

theorem hsrc1_B : ∀ t ∈ Icc (0 : ℝ) 2,
    normalGeo TwoChart.S sigTC ellTC 0 t ∈ (chartAt StrictC2.E4 (sigTC 0)).source := by
  intro t ht; rw [normalGeo_TC, chart_sig0]; exact tcCorrectionData.2.2.2.2.2.1 t ht

theorem hsrc2_B : ∀ t ∈ Icc (2 : ℝ) (5 / 2), normalGeo TwoChart.S sigTC ellTC 0 t ∈ ePlus.source := by
  intro t ht; rw [normalGeo_TC]; exact tcCorrectionData.2.2.2.2.2.2.1 t ht

theorem hn1_B : ∀ t ∈ Icc (0 : ℝ) 2, (TwoChart.S.met (sigTC 0)).g
    (chartAt StrictC2.E4 (sigTC 0) (normalGeo TwoChart.S sigTC ellTC 0 t)) ((fun _ => lB) t)
    (deriv (fun r => chartAt StrictC2.E4 (sigTC 0) (normalGeo TwoChart.S sigTC ellTC 0 r)) t) = -1 := by
  intro t _
  rw [normalGeo_TC]
  have key : ∀ (e : OpenPartialHomeomorph Carrier StrictC2.E4) (he : e ∈ atlas StrictC2.E4 Carrier),
      e = eMinus → (TwoChart.S.metric e he).g (e (gamTC t)) lB (deriv (fun r => e (gamTC r)) t) = -1 := by
    rintro e he rfl; exact lB_norm_eMinus t
  exact key _ (chart_mem_atlas _ _) chart_sig0

theorem hn2_B : ∀ t ∈ Icc (2 : ℝ) (5 / 2), (TwoChart.S.metric ePlus ePlus_mem).g
    (ePlus (normalGeo TwoChart.S sigTC ellTC 0 t)) ((fun _ => lB) t)
    (deriv (fun r => ePlus (normalGeo TwoChart.S sigTC ellTC 0 r)) t) = -1 := by
  intro t _; rw [normalGeo_TC]; exact lB_norm_ePlus t

theorem haff_B : IsAffineAlongAt (chartAt StrictC2.E4 (sigTC 0)) ePlus
    (chartAt StrictC2.E4 (sigTC 0) (normalGeo TwoChart.S sigTC ellTC 0 2)) ((fun _ => lB) 2)
    ((fun _ => lB) 2) := by
  rw [normalGeo_TC, chart_sig0]; exact affine_lB

theorem screen_B : ∀ t ∈ normalDom TwoChart.S sigTC ellTC 0,
    TwoChart.S.gA (normalGeo TwoChart.S sigTC ellTC 0) VB (vel (normalGeo TwoChart.S sigTC ellTC 0)) t = 0 := by
  intro t _
  rw [normalGeo_TC, vel_gamTC_fun, gA_ptT (VB_pt t) rfl, strictC2_g_vec]; ring

theorem avg_B : 2 * surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) / (5 / 2) = avgB := by
  rw [surfaceIndex_B]; ring

/-! ### Both atlas charts carry the same correction (zero time component of `lB`) -/

theorem chartCorr_ePlus_eq_eMinus (F : ℝ → ℝ → Carrier) (ν : ℝ → ℝ) :
    chartCorr ePlus F ν (fun _ => lB) = chartCorr eMinus F ν (fun _ => lB) := by
  funext s t
  simp only [chartCorr, ePlus_apply, ePlus_symm_apply, eMinus_apply, eMinus_symm_apply]
  congr 1
  have h0 : (H (F s t) + (s ^ 2 * ν t) • lB) 0 = (H (F s t)) 0 := by simp [lB]
  have h1 : P (H (F s t)) + (s ^ 2 * ν t) • lB = P (H (F s t) + (s ^ 2 * ν t) • lB) := by
    simp only [P]; rw [h0]; abel
  rw [h1, Pinv_P]

theorem corrB_eq (ν : ℝ → ℝ) : corrB ν = chartCorr eMinus surfB ν (fun _ => lB) := by
  funext s t
  unfold corrB corrSurfFam
  rw [chart_sig0]
  split_ifs
  · rfl
  · rw [chartCorr_ePlus_eq_eMinus]; rfl

theorem gluedData_B : GluedData TwoChart.S sigTC ellTC 0 VB VB 1 2 (5 / 2) :=
  ⟨consumerB_hyps.1, hV_B, hV_B, by norm_num, by norm_num, by norm_num, hb_B, rfl,
    fun t ht => hsrc1_B t ⟨ht.1, by linarith [ht.2]⟩⟩

theorem corrB_in (ν : ℝ → ℝ) {t : ℝ} (ht : t ∈ pieceSet 1 2 (5 / 2)) (h1 : 1 / 4 < t) (h2 : t < 9 / 4)
    (hν : DifferentiableAt ℝ ν t) (e : OpenPartialHomeomorph Carrier StrictC2.E4)
    (he : e ∈ atlas StrictC2.E4 Carrier) (hee : e = eMinus ∨ e = ePlus) :
    IsChartCorrectionIn TwoChart.S e surfB (corrB ν) t ν := by
  have htb : t ∈ Icc (0 : ℝ) (5 / 2) := ⟨by linarith, by linarith⟩
  have hte : gamTC t ∈ e.source := by
    rcases hee with rfl | rfl
    · rw [eMinus_source]; show (H (gamTC t)) 0 < 1; rw [H_gamTC_time]; linarith
    · rw [ePlus_source]; show -1 < (H (gamTC t)) 0; rw [H_gamTC_time]; linarith
  obtain ⟨r1, r2, r3, r4⟩ := surfFamChartRegular TwoChart.S 2 sigTC ellTC 0 wB consumerB_hyps.1 VB VB
    1 2 (5 / 2) hV_B hV_B (by norm_num) (by norm_num) (by norm_num) hb_B
    (fun t ht => hsrc1_B t ⟨ht.1, by linarith [ht.2]⟩) t ht e he (by rw [normalGeo_TC]; exact hte)
  have hc' : ∀ s, ∀ r ∈ Ioo (1 / 4 : ℝ) (9 / 4), corrB ν s r = chartCorr e surfB ν (fun _ => lB) s r := by
    intro s r _
    rw [corrB_eq]
    rcases hee with rfl | rfl
    · rfl
    · rw [chartCorr_ePlus_eq_eMinus]
  have hn : ∀ r ∈ Ioo (1 / 4 : ℝ) (9 / 4), (TwoChart.S.metric e he).g (e (gamTC r)) ((fun _ => lB) r)
      (deriv (fun r' => e (gamTC r')) r) = -1 := by
    intro r _
    rcases hee with rfl | rfl
    · exact lB_norm_eMinus r
    · exact lB_norm_ePlus r
  have hFc := (surfFam_base TwoChart.S wB gluedData_B htb).1
  exact corr_in TwoChart.S he ⟨h1, h2⟩ hc' hFc (fun r _ => surfB_zero r) hte r1 r2 r3 r4 hν
    contDiff_const hn

/-- **Consumer A.** -/
theorem tcCorrectedInstance : TCCorrectedInstance := by
  obtain ⟨ν, hν0, hνb, hνc, hνd, hcorr, hsec⟩ := correctionClauseInstance TwoChart.S 2 sigTC ellTC 0
    wB consumerB_hyps.1 VB VB 1 2 (5 / 2) hV_B hV_B (by norm_num) (by norm_num) (by norm_num) hb_B
    VB_zero rfl VB_end ePlus ePlus_mem (fun _ => lB) (fun _ => lB) hsrc1_B hsrc2_B contDiff_const
    contDiff_const hn1_B hn2_B haff_B
  refine ⟨ν, hν0, hνb, fun t ht => ?_, hcorr, fun t ht => ?_, fun t ht h1 h2 =>
    ⟨corrB_in ν ht h1 h2 (hνd t ht).differentiableAt eMinus eMinus_mem (Or.inl rfl),
      corrB_in ν ht h1 h2 (hνd t ht).differentiableAt ePlus ePlus_mem (Or.inr rfl)⟩,
    (tcMixedConnection).2.2.2.2.2.1⟩
  · have h := hνd t ht; rw [avg_B] at h; exact h
  · have h := hsec t ht; rw [avg_B] at h; exact h

/-! ### Reversed orientation of a piecewise future timelike curve -/

theorem pw_first {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}
    (h : PWC2 Q c a b) : ∃ (σ : ℝ → Y) (b' : ℝ), Q σ a b' ∧ EqOn c σ (Icc a b') := by
  induction h with
  | piece σ hσ heq => exact ⟨σ, _, hσ, heq⟩
  | trans _ _ ih1 _ => exact ih1

theorem vel_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {σ₁ σ₂ : ℝ → X} {ε : ℝ} (hε : 0 < ε)
    (h : EqOn σ₁ σ₂ (Icc 0 ε)) (h1 : C1CurveAt (E := E) σ₁ 0) (h2 : C1CurveAt (E := E) σ₂ 0) :
    vel (E := E) σ₁ 0 = vel (E := E) σ₂ 0 := by
  have h0 : σ₁ 0 = σ₂ 0 := h ⟨le_rfl, hε.le⟩
  unfold vel
  rw [h0]
  set p := chartAt E (σ₂ 0) with hp
  have hd1 : HasDerivAt (fun s => p (σ₁ s)) (deriv (fun s => p (σ₁ s)) 0) 0 := by
    have hc := h1.2
    rw [h0] at hc
    exact (hc.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (fun s => p (σ₂ s)) (deriv (fun s => p (σ₂ s)) 0) 0 :=
    (h2.2.differentiableAt (by norm_num)).hasDerivAt
  have hev : (fun s => p (σ₁ s)) =ᶠ[𝓝[Ici 0] 0] fun s => p (σ₂ s) :=
    mem_nhdsWithin.2 ⟨Iio ε, isOpen_Iio, hε, fun s hs => by
      show p (σ₁ s) = p (σ₂ s); rw [h ⟨hs.2, hs.1.le⟩]⟩
  have hw : HasDerivWithinAt (fun s => p (σ₁ s)) (deriv (fun s => p (σ₂ s)) 0) (Ici 0) 0 :=
    hd2.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp only [h0])
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd1.hasDerivWithinAt hw

theorem pw_not_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {b : ℝ} (h : S.IsPWFutureTimelikeC2 c 0 b) :
    ¬ (revC2 S).IsPWFutureTimelikeC2 c 0 b := by
  intro h'
  obtain ⟨σ₁, b₁, ⟨hb₁, hf₁⟩, he₁⟩ := pw_first h
  obtain ⟨σ₂, b₂, ⟨hb₂, hf₂⟩, he₂⟩ := pw_first h'
  have hε : 0 < min b₁ b₂ := lt_min hb₁ hb₂
  have hEq : EqOn σ₁ σ₂ (Icc 0 (min b₁ b₂)) := fun r hr =>
    (he₁ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).symm.trans (he₂ ⟨hr.1, hr.2.trans (min_le_right _ _)⟩)
  obtain ⟨c1, c2, -, fut1⟩ := hf₁ 0 ⟨le_rfl, hb₁.le⟩
  obtain ⟨c1', c2', -, fut2⟩ := hf₂ 0 ⟨le_rfl, hb₂.le⟩
  have hv := vel_eq_of_eqOn hε hEq ⟨c1, c2⟩ ⟨c1', c2'⟩
  have h0 : σ₁ 0 = σ₂ 0 := hEq ⟨le_rfl, hε.le⟩
  rw [h0, hv] at fut1
  exact future_not_rev S _ _ fut1 fut2

/-- **Consumer B.** -/
theorem tcCorrectedConnection : TCCorrectedConnection := by
  obtain ⟨ν, hν0, hνb, -, -, hcorr, δ, hδ, hconn⟩ := surfaceFamilyConnection TwoChart.S 2 sigTC ellTC
    0 wB consumerB_hyps.1 tcSurfaceData.2.2.1 VB VB 1 2 (5 / 2) hV_B hV_B (by norm_num) (by norm_num)
    (by norm_num) hb_B VB_zero rfl VB_end screen_B screen_B ePlus ePlus_mem (fun _ => lB) (fun _ => lB)
    hsrc1_B hsrc2_B contDiff_const contDiff_const hn1_B hn2_B haff_B surfaceIndex_B_neg
  refine ⟨ν, hν0, hνb, hcorr, δ, hδ, fun s hs0 hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hconn s hs0 hs
  refine ⟨h1, ?_, h3, pw_not_rev TwoChart.S h3⟩
  rw [normalGeo_TC] at h2; exact h2

/-- **All SG-40 consumers.** -/
theorem sg40Consumers : SG40Consumers := ⟨tcCorrectedInstance, tcCorrectedConnection⟩

end SG40Spec.Control

end SingularityLab.Geometry
