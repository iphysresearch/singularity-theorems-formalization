import SingularityLab.Geometry.SG36SpecB
import SingularityLab.Geometry.SG36Main
import SingularityLab.Geometry.C2NullCorr
import SingularityLab.Geometry.C2CausalCone

/-!
# SG-36 main results for the corrected (C1b) targets

* `correctionWeightedAverageC` (G21′): the weighted-average identity, in the form that is *equivalent*
  to the fixed-end condition `h₂(b) = 0` (computed with the frozen `corrPrim`/`integral_c_sub`).
* `chordRegularC` (G16′): chord regularity given the chart-source hypothesis on the moved start.
* `chordTimelikeOfDensityC` (G18′): pointwise timelike + future at `0` + continuity of the time
  pairing gives `IsFutureTimelikeC1On` (via `futureSignPersists` and `pos_of_perp_timelike`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### G21′ -/

/-- **G21′**: the weighted identity is exactly the fixed-end condition. -/
theorem correctionWeightedAverageC (S : LorentzSpacetimeC2 E X) : CorrectionWeightedAverageC S := by
  intro γ I V₁ V₂ a m b c₁ c₂ hγ ham hmb habI hV₁ hV₂ hend
  have hamb : a ≤ b := le_trans ham.le hmb.le
  have haI : a ∈ I := habI ⟨le_rfl, hamb⟩
  have hmI : m ∈ I := habI ⟨ham.le, hmb.le⟩
  have hbI : b ∈ I := habI ⟨hamb, le_rfl⟩
  have h1 : S.corrPrim γ V₁ c₁ 0 a m = c₁ * (m - a) - S.indexForm γ V₁ a m := by
    unfold LorentzSpacetimeC2.corrPrim
    rw [integral_c_sub hγ hV₁ c₁ haI hmI]
    ring
  have h2 : S.corrPrim γ V₂ c₂ (S.corrPrim γ V₁ c₁ 0 a m) m b
      = S.corrPrim γ V₁ c₁ 0 a m + (c₂ * (b - m) - S.indexForm γ V₂ m b) := by
    unfold LorentzSpacetimeC2.corrPrim
    rw [integral_c_sub hγ hV₂ c₂ hmI hbI]
    ring
  rw [h2, h1] at hend
  linarith

/-! ### G16′: chord regularity -/

/-- `chordRead` is affine in `t` with derivative `chordVel`. -/
theorem chordRead_hasDerivAt (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    HasDerivAt (chordRead S σ ℓ u₀ w b s) (chordVel S σ ℓ u₀ w b s) t := by
  have heq : chordRead S σ ℓ u₀ w b s =
      fun r => surfRead σ u₀ (u₀ + s • w) +
        (r / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w)) := rfl
  rw [heq]
  have h1 : HasDerivAt (fun r : ℝ => r / b) (1 / b) t := (hasDerivAt_id t).div_const b
  have h := (h1.smul_const
    (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w))).const_add
    (surfRead σ u₀ (u₀ + s • w))
  simpa only [chordVel] using h

theorem chordRead_contDiffAt (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    ContDiffAt ℝ 1 (fun r => chordRead S σ ℓ u₀ w b s r) t := by
  have heq : chordRead S σ ℓ u₀ w b s =
      fun r => surfRead σ u₀ (u₀ + s • w) +
        (r / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w)) := rfl
  rw [heq]
  fun_prop

/-- **G16′**: chord regularity with the chart-source hypothesis on the moved start. -/
theorem chordRegularC (S : LorentzSpacetimeC2 E X) : ChordRegularC S := by
  intro d σ ℓ u₀ w hσ b hb hγb hγt s hσs hchord
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hcr_cont : ∀ t : ℝ, ContinuousAt (chordRead S σ ℓ u₀ w b s) t := fun t =>
    (chordRead_contDiffAt S σ ℓ u₀ w b s t).continuousAt
  have hslice : chordSlice S σ ℓ u₀ w b s =
      (chartAt E (σ u₀)).symm ∘ chordRead S σ ℓ u₀ w b s := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- start on σ
    show (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s 0) = σ (u₀ + s • w)
    rw [show chordRead S σ ℓ u₀ w b s 0 = surfRead (E := E) σ u₀ (u₀ + s • w) from by
      simp [chordRead]]
    exact (chartAt E (σ u₀)).left_inv hσs
  · -- end at γ(b)
    show (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s b) = normalGeo S σ ℓ u₀ b
    rw [show chordRead S σ ℓ u₀ w b s b = chordEnd S σ ℓ u₀ b from by
      simp only [chordRead]
      rw [div_self hb0, one_smul]
      abel]
    exact (chartAt E (σ u₀)).left_inv hγb
  · -- `C¹` at each point
    intro t ht
    have hmem : chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target := hchord t ht
    have hpt : ContinuousAt (chordSlice S σ ℓ u₀ w b s) t := by
      rw [hslice]
      exact ((chartAt E (σ u₀)).continuousAt_symm hmem).comp (hcr_cont t)
    have hsrc : chordSlice S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).source := by
      rw [hslice, Function.comp_apply]
      rw [← (chartAt E (σ u₀)).symm_target]
      exact (chartAt E (σ u₀)).symm.map_source hmem
    refine ⟨hpt, ?_⟩
    have hev : (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
        =ᶠ[𝓝 t] chordRead S σ ℓ u₀ w b s := by
      have h2 : ∀ᶠ r in 𝓝 t, chordRead S σ ℓ u₀ w b s r ∈ (chartAt E (σ u₀)).target :=
        (hcr_cont t).preimage_mem_nhds ((chartAt E (σ u₀)).open_target.mem_nhds hmem)
      filter_upwards [h2] with r hr
      show chartAt E (σ u₀) ((chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s r)) = _
      exact (chartAt E (σ u₀)).right_inv hr
    have hmain : ContDiffAt ℝ 1
        (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r)) t :=
      (chordRead_contDiffAt S σ ℓ u₀ w b s t).congr_of_eventuallyEq hev
    exact contDiffAt_pref_of_chart hpt (chart_mem_atlas E (σ u₀)) hsrc hmain
  · -- the derivative in the chart `c`
    intro t ht
    have hmem : chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target := hchord t ht
    have hev : (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
        =ᶠ[𝓝 t] chordRead S σ ℓ u₀ w b s := by
      have h2 : ∀ᶠ r in 𝓝 t, chordRead S σ ℓ u₀ w b s r ∈ (chartAt E (σ u₀)).target :=
        (hcr_cont t).preimage_mem_nhds ((chartAt E (σ u₀)).open_target.mem_nhds hmem)
      filter_upwards [h2] with r hr
      show chartAt E (σ u₀) ((chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s r)) = _
      exact (chartAt E (σ u₀)).right_inv hr
    exact (chordRead_hasDerivAt S σ ℓ u₀ w b s t).congr_of_eventuallyEq hev

/-! ### G18′: future timelikeness from pointwise data plus pairing continuity -/

/-- **G18′**: pointwise timelike, future at `0`, and a continuous nowhere-zero time pairing give the
actual `C¹` future-directed timelike property. -/
theorem chordTimelikeOfDensityC (S : LorentzSpacetimeC2 E X) : ChordTimelikeOfDensityC S := by
  intro c b hbpos hc1 hcont htime hfut0
  have hne : ∀ t ∈ Icc 0 b, S.gA c (fun r => S.timeVecC2 (c r)) (vel c) t ≠ 0 := by
    intro t ht h0
    have hTtimelike : (S.met (c t)).g (chartAt E (c t) (c t)) (S.timeVecC2 (c t))
        (S.timeVecC2 (c t)) < 0 :=
      S.timeField_timelike _ (chart_mem_atlas E (c t)) _
        (S.domain _ _ ▸ S.metric_mem_U (chart_mem_atlas E (c t)) (mem_chart_source E (c t)))
    have hLor : IsLorentzian ((S.met (c t)).g (chartAt E (c t) (c t))) :=
      (S.metric _ (chart_mem_atlas E (c t))).lorentz _
        (S.metric_mem_U (chart_mem_atlas E (c t)) (mem_chart_source E (c t)))
    have hvneg : (S.met (c t)).g (chartAt E (c t) (c t)) (vel c t) (vel c t) < 0 := htime t ht
    have hv0 : vel (E := E) c t ≠ 0 := by
      intro h
      rw [h] at hvneg
      simp at hvneg
    have hperp : (S.met (c t)).g (chartAt E (c t) (c t)) (S.timeVecC2 (c t)) (vel c t) = 0 := h0
    have hpos := hLor.pos_of_perp_timelike hTtimelike hperp hv0
    linarith
  have hsign : ∀ t ∈ Icc 0 b, S.gA c (fun r => S.timeVecC2 (c r)) (vel c) t < 0 :=
    futureSignPersists _ _ _ hbpos.le hcont hne hfut0
  intro t ht
  obtain ⟨hcontAt, hcd⟩ := hc1 t ht
  exact ⟨hcontAt, hcd, htime t ht, hsign t ht⟩

/-! ### The combined root and the controls conjunction -/

/-- **SG-36 main root** (C1b targets): the weighted-average identity (in fixed-end form), chord
regularity, and future timelikeness from pointwise data. -/
def SG36MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  CorrectionWeightedAverageC S ∧ ChordRegularC S ∧ ChordTimelikeOfDensityC S

theorem sg36MainRoot (S : LorentzSpacetimeC2 E X) : SG36MainRoot S :=
  ⟨correctionWeightedAverageC S, chordRegularC S, chordTimelikeOfDensityC S⟩

theorem sg36MainRoot_iff (S : LorentzSpacetimeC2 E X) :
    SG36MainRoot S ↔ CorrectionWeightedAverageC S ∧ ChordRegularC S ∧
      ChordTimelikeOfDensityC S := Iff.rfl

end General

end SG36Spec

end SingularityLab.Geometry
