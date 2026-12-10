import SingularityLab.Geometry.SG37Spec
import SingularityLab.Geometry.SG36MainB
import SingularityLab.Geometry.SG35Chart

/-!
# SG-37 general results (general `C²` space-time; same actual objects as SG-36)

* `chordTimelikeOfDensity` (G22): SG-36's **original** C1 target `ChordTimelikeOfDensity S` —
  `C¹` + pointwise timelike + future at the start ⇒ `IsFutureTimelikeC1On` — proved **without** the
  SG-36 C1b′ continuity premise on the moving preferred-chart time pairing.  Proof: at every
  `t₀` the pairing read in the fixed chart `e = chartAt E (c t₀)` with `e`'s own time field is
  continuous at `t₀` (`timeField_cont`, `C²` metric, `C¹` chart reading) and non-zero
  (`pos_of_perp_timelike`), so its sign is locally constant; by `isFutureVecC2_iff_chart` (frozen,
  from `timeField_compat`) the actual future property is locally constant on `[0,b]`, and G17
  (`futureSignPersists`) propagates it.  Nothing is claimed about the moving-chart pairing itself.
* `uniformSecondOrderSign` (G23): joint `C²` + compactness of `{0} × [0,b]` (frozen
  `SG35Chart.exists_box`) + two mean value steps.
* `chordDensityBinding` (G24), `chordDensityC2` (G25), `chordUniformCriterion` (G26),
  `sg37MainRoot`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### G22: future direction from pointwise data (no pairing-continuity premise) -/

/-- **Local constancy of the future property** along a `C¹` pointwise timelike curve. -/
theorem future_locally_const (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {b t₀ : ℝ}
    (hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t) (htime : IsPointwiseTimelikeOn S c 0 b)
    (ht₀ : t₀ ∈ Icc 0 b) :
    ∀ᶠ r in 𝓝[Icc 0 b] t₀,
      (S.IsFutureVecC2 (c r) (vel c r) ↔ S.IsFutureVecC2 (c t₀) (vel c t₀)) := by
  set e := chartAt E (c t₀) with he_def
  have he : e ∈ atlas E X := chart_mem_atlas E (c t₀)
  obtain ⟨hcont, hcd⟩ := hc1 t₀ ht₀
  have hx₀ : c t₀ ∈ e.source := mem_chart_source E (c t₀)
  set f : ℝ → ℝ := fun r => (S.metric e he).g (e (c r)) (S.timeField e he (e (c r)))
    (deriv (fun r' => e (c r')) r) with hf_def
  -- the actual future property is the sign of the fixed-chart pairing `f`
  have hiff : ∀ r ∈ Icc 0 b, c r ∈ e.source → (S.IsFutureVecC2 (c r) (vel c r) ↔ f r < 0) := by
    intro r hr hrs
    have hneg : (S.met (c r)).g (chartAt E (c r) (c r)) (vel c r) (vel c r) < 0 := htime r hr
    have hv0 : vel (E := E) c r ≠ 0 := by
      intro h0; rw [h0] at hneg; simp at hneg
    have hcd' : CurveDiffAt (E := E) c r := ⟨(hc1 r hr).1, (hc1 r hr).2.differentiableAt (by norm_num)⟩
    rw [S.isFutureVecC2_iff_chart hneg.le hv0 he hrs]
    simp only [hf_def]
    rw [deriv_chart hcd' he hrs]
    rfl
  -- `f` is continuous at `t₀`
  have hy : ContinuousAt (fun r => e (c r)) t₀ := hcd.continuousAt
  have hyU : e (c t₀) ∈ e.target := e.map_source hx₀
  have hT : ContinuousAt (S.timeField e he) (e (c t₀)) :=
    (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hyU)
  have hG : ContinuousAt (S.metric e he).g (e (c t₀)) :=
    (S.metric e he).c2.continuousOn.continuousAt
      ((S.metric e he).isOpen_U.mem_nhds (S.metric_mem_U he hx₀))
  have hD : ContinuousAt (deriv (fun r' => e (c r'))) t₀ := by
    have h := (hcd.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (1 : ℝ)))
    exact h
  have hf : ContinuousAt f t₀ :=
    ((hG.comp_of_eq hy rfl).clm_apply (hT.comp_of_eq hy rfl)).clm_apply hD
  -- `f t₀ ≠ 0`
  have hne : f t₀ ≠ 0 := by
    intro h0
    have hTt : (S.metric e he).g (e (c t₀)) (S.timeField e he (e (c t₀)))
        (S.timeField e he (e (c t₀))) < 0 := S.timeField_timelike e he _ hyU
    have hLor : IsLorentzian ((S.metric e he).g (e (c t₀))) :=
      (S.metric e he).lorentz _ (S.metric_mem_U he hx₀)
    have hvneg : (S.metric e he).g (e (c t₀)) (deriv (fun r' => e (c r')) t₀)
        (deriv (fun r' => e (c r')) t₀) < 0 := htime t₀ ht₀
    have hv0 : deriv (fun r' => e (c r')) t₀ ≠ 0 := by
      intro h; rw [h] at hvneg; simp at hvneg
    have hpos := hLor.pos_of_perp_timelike hTt h0 hv0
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

/-- **G22** (SG-36's original C1 statement, no pairing-continuity premise). -/
theorem chordTimelikeOfDensity (S : LorentzSpacetimeC2 E X) : ChordTimelikeOfDensity S := by
  classical
  intro c b hb hc1 htime hfut0
  set h : ℝ → ℝ := fun t => if S.IsFutureVecC2 (c t) (vel c t) then -1 else 1 with hh_def
  have hcont : ContinuousOn h (Icc 0 b) := by
    intro t₀ ht₀
    have hloc := future_locally_const S hc1 htime ht₀
    have hev : h =ᶠ[𝓝[Icc 0 b] t₀] fun _ => h t₀ := by
      filter_upwards [hloc] with r hr
      simp only [hh_def, hr]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hne : ∀ t ∈ Icc 0 b, h t ≠ 0 := fun t _ => by
    simp only [hh_def]; split_ifs <;> norm_num
  have h0 : h 0 < 0 := by simp only [hh_def, if_pos hfut0]; norm_num
  have hneg := futureSignPersists h 0 b hb.le hcont hne h0
  intro t ht
  have hfut : S.IsFutureVecC2 (c t) (vel c t) := by
    by_contra hn
    have := hneg t ht
    simp only [hh_def, if_neg hn] at this
    norm_num at this
  exact ⟨(hc1 t ht).1, (hc1 t ht).2, htime t ht, hfut⟩

/-! ### G23: uniform second-order sign -/

/-- **G23.** -/
theorem uniformSecondOrderSign : UniformSecondOrderSign := by
  intro F b hb hC2 h0 h1 h2
  set G : ℝ × ℝ → ℝ := fun p => F p.1 p.2 with hG_def
  set W : Set (ℝ × ℝ) := {p | ContDiffAt ℝ 2 G p} with hW_def
  have hmemW : ∀ p, p ∈ W ↔ ContDiffAt ℝ 2 G p := fun p => by rw [hW_def]; rfl
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact (ContDiffAt.eventually ((hmemW p).1 hp) (by simp)).mono fun q hq => (hmemW q).2 hq
  have hGW : ContDiffOn ℝ 2 G W := fun p hp => ((hmemW p).1 hp).contDiffWithinAt
  have hG1 : ContDiffOn ℝ 1 (fderiv ℝ G) W := hGW.fderiv_of_isOpen hWo (by norm_num)
  have hG2 : ContinuousOn (fderiv ℝ (fderiv ℝ G)) W :=
    hG1.continuousOn_fderiv_of_isOpen hWo (by norm_num)
  set e1 : ℝ × ℝ := (1, 0) with he1
  set Q : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fderiv ℝ G) p e1 e1 with hQ_def
  have hQ : ContinuousOn Q W := (hG2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hline : ∀ s t : ℝ, HasDerivAt (fun r : ℝ => ((r, t) : ℝ × ℝ)) e1 s := fun s t =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hd1 : ∀ s t : ℝ, (s, t) ∈ W → HasDerivAt (fun r => F r t) (fderiv ℝ G (s, t) e1) s := by
    intro s t hst
    have hdiff : DifferentiableAt ℝ G (s, t) :=
      ((hmemW _).1 hst).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hline s t)
  have hd2 : ∀ s t : ℝ, (s, t) ∈ W →
      HasDerivAt (fun r => fderiv ℝ G (r, t) e1) (Q (s, t)) s := by
    intro s t hst
    have hdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) :=
      (hG1.differentiableOn (by norm_num)).differentiableAt (hWo.mem_nhds hst)
    have hF := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const e1 (s, t))
    have h := hF.comp_hasDerivAt s (hline s t)
    refine h.congr_deriv ?_
    simp [hQ_def]
  set O : Set (ℝ × ℝ) := W ∩ Q ⁻¹' Iio 0 with hO_def
  have hOo : IsOpen O := hQ.isOpen_inter_preimage hWo isOpen_Iio
  have hK : ∀ t ∈ Icc 0 b, ((0 : ℝ), t) ∈ O := by
    intro t ht
    have hW0 : ((0 : ℝ), t) ∈ W := (hmemW _).2 (hC2 t ht)
    refine ⟨hW0, ?_⟩
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), (r, t) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hWo.mem_nhds hW0)
    have hev : deriv (fun s => F s t) =ᶠ[𝓝 0] fun r => fderiv ℝ G (r, t) e1 := by
      filter_upwards [hnear] with r hr
      exact (hd1 r t hr).deriv
    have := h2 t ht
    rw [hev.deriv_eq, (hd2 0 t hW0).deriv] at this
    exact this
  obtain ⟨δ, hδ, hbox⟩ := SG35Chart.exists_box hOo hb hK
  refine ⟨δ, hδ, fun s hs0 hsδ t ht => ?_⟩
  have hin : ∀ r : ℝ, |r| ≤ δ → (r, t) ∈ O := fun r hr =>
    hbox r (abs_le.1 hr) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD1 : ∀ r : ℝ, |r| ≤ δ → HasDerivAt (fun r => F r t) (fderiv ℝ G (r, t) e1) r :=
    fun r hr => hd1 r t (hin r hr).1
  have hD2 : ∀ r : ℝ, |r| ≤ δ → HasDerivAt (fun r => fderiv ℝ G (r, t) e1) (Q (r, t)) r :=
    fun r hr => hd2 r t (hin r hr).1
  have hQn : ∀ r : ℝ, |r| ≤ δ → Q (r, t) < 0 := fun r hr => (hin r hr).2
  have hf0 : F 0 t = 0 := h0 t ht
  have hf'0 : fderiv ℝ G (0, t) e1 = 0 := by
    have := h1 t ht
    rwa [(hD1 0 (by simp [hδ.le])).deriv] at this
  have habs : ∀ r ∈ uIcc 0 s, |r| ≤ δ := by
    intro r hr
    have : |r - 0| ≤ |s - 0| := Set.abs_sub_left_of_mem_uIcc hr
    simp only [sub_zero] at this
    linarith
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · -- `s < 0`
    have hsub : ∀ r ∈ Icc s 0, |r| ≤ δ := fun r hr => habs r (by rw [uIcc_comm]; exact Icc_subset_uIcc hr)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r => F r t)
      (fun r => fderiv ℝ G (r, t) e1) hneg
      (fun r hr => (hD1 r (hsub r hr)).continuousAt.continuousWithinAt)
      (fun r hr => hD1 r (hsub r (Ioo_subset_Icc_self hr)))
    have hsubξ : ∀ r ∈ Icc ξ 0, |r| ≤ δ := fun r hr =>
      hsub r ⟨hξ.1.le.trans hr.1, hr.2⟩
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun r => fderiv ℝ G (r, t) e1)
      (fun r => Q (r, t)) hξ.2
      (fun r hr => (hD2 r (hsubξ r hr)).continuousAt.continuousWithinAt)
      (fun r hr => hD2 r (hsubξ r (Ioo_subset_Icc_self hr)))
    have hQη := hQn η (hsubξ η (Ioo_subset_Icc_self hη))
    simp only [hf0, hf'0] at hξeq hηeq
    have hξ0 : ξ < 0 := hξ.2
    have hd' : 0 < fderiv ℝ G (ξ, t) e1 := by
      rw [hηeq] at hQη
      have h3 : (0 - fderiv ℝ G (ξ, t) e1) / (0 - ξ) < 0 := hQη
      rw [div_neg_iff] at h3
      rcases h3 with ⟨_, h4⟩ | ⟨h4, _⟩
      · linarith
      · linarith
    rw [hξeq] at hd'
    have h5 : 0 < (0 - F s t) / (0 - s) := hd'
    rw [div_pos_iff] at h5
    rcases h5 with ⟨_, h6⟩ | ⟨h6, _⟩
    · linarith
    · linarith
  · -- `s > 0`
    have hsub : ∀ r ∈ Icc 0 s, |r| ≤ δ := fun r hr => habs r (Icc_subset_uIcc hr)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r => F r t)
      (fun r => fderiv ℝ G (r, t) e1) hpos
      (fun r hr => (hD1 r (hsub r hr)).continuousAt.continuousWithinAt)
      (fun r hr => hD1 r (hsub r (Ioo_subset_Icc_self hr)))
    have hsubξ : ∀ r ∈ Icc 0 ξ, |r| ≤ δ := fun r hr =>
      hsub r ⟨hr.1, hr.2.trans hξ.2.le⟩
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun r => fderiv ℝ G (r, t) e1)
      (fun r => Q (r, t)) hξ.1
      (fun r hr => (hD2 r (hsubξ r hr)).continuousAt.continuousWithinAt)
      (fun r hr => hD2 r (hsubξ r (Ioo_subset_Icc_self hr)))
    have hQη := hQn η (hsubξ η (Ioo_subset_Icc_self hη))
    simp only [hf0, hf'0] at hξeq hηeq
    have hξ0 : 0 < ξ := hξ.1
    have hd' : fderiv ℝ G (ξ, t) e1 < 0 := by
      rw [hηeq] at hQη
      have h3 : (fderiv ℝ G (ξ, t) e1 - 0) / (ξ - 0) < 0 := hQη
      rw [div_neg_iff] at h3
      rcases h3 with ⟨_, h4⟩ | ⟨h4, _⟩
      · linarith
      · linarith
    rw [hξeq] at hd'
    have h5 : (F s t - 0) / (s - 0) < 0 := hd'
    rw [div_neg_iff] at h5
    rcases h5 with ⟨_, h6⟩ | ⟨h6, _⟩
    · linarith
    · linarith

/-! ### G24: binding to the actual chord slice -/

/-- **Pointwise chart facts** for the chord slice at a parameter whose chord read is in the
chart target (same argument as SG-36 `chordRegularC`, pointwise and without its unused premises). -/
theorem chordSlice_chart (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ)
    (hmem : chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target) :
    chordSlice S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).source ∧
    chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s t) = chordRead S σ ℓ u₀ w b s t ∧
    C1CurveAt (E := E) (chordSlice S σ ℓ u₀ w b s) t ∧
    HasDerivAt (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
      (chordVel S σ ℓ u₀ w b s) t := by
  have hcr : ContinuousAt (chordRead S σ ℓ u₀ w b s) t :=
    (chordRead_contDiffAt S σ ℓ u₀ w b s t).continuousAt
  have hslice : chordSlice S σ ℓ u₀ w b s =
      (chartAt E (σ u₀)).symm ∘ chordRead S σ ℓ u₀ w b s := rfl
  have hsrc : chordSlice S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).source := by
    rw [hslice, Function.comp_apply, ← (chartAt E (σ u₀)).symm_target]
    exact (chartAt E (σ u₀)).symm.map_source hmem
  have hread : chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s t) = chordRead S σ ℓ u₀ w b s t := by
    rw [hslice, Function.comp_apply]; exact (chartAt E (σ u₀)).right_inv hmem
  have hpt : ContinuousAt (chordSlice S σ ℓ u₀ w b s) t := by
    rw [hslice]
    exact ((chartAt E (σ u₀)).continuousAt_symm hmem).comp hcr
  have hev : (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
      =ᶠ[𝓝 t] chordRead S σ ℓ u₀ w b s := by
    have h2 : ∀ᶠ r in 𝓝 t, chordRead S σ ℓ u₀ w b s r ∈ (chartAt E (σ u₀)).target :=
      hcr.preimage_mem_nhds ((chartAt E (σ u₀)).open_target.mem_nhds hmem)
    filter_upwards [h2] with r hr
    show chartAt E (σ u₀) ((chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s r)) = _
    exact (chartAt E (σ u₀)).right_inv hr
  have hmain : ContDiffAt ℝ 1 (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r)) t :=
    (chordRead_contDiffAt S σ ℓ u₀ w b s t).congr_of_eventuallyEq hev
  exact ⟨hsrc, hread, ⟨hpt, contDiffAt_pref_of_chart hpt (chart_mem_atlas E (σ u₀)) hsrc hmain⟩,
    (chordRead_hasDerivAt S σ ℓ u₀ w b s t).congr_of_eventuallyEq hev⟩

/-- **G24.** -/
theorem chordDensityBinding (S : LorentzSpacetimeC2 E X) : ChordDensityBinding S := by
  intro d σ ℓ u₀ w b s t hmem
  obtain ⟨hsrc, hread, hc1, hder⟩ := chordSlice_chart S σ ℓ u₀ w b s t hmem
  have he : chartAt E (σ u₀) ∈ atlas E X := chart_mem_atlas E (σ u₀)
  have hcd : CurveDiffAt (E := E) (chordSlice S σ ℓ u₀ w b s) t :=
    ⟨hc1.1, hc1.2.differentiableAt (by norm_num)⟩
  have hgA : S.gA (chordSlice S σ ℓ u₀ w b s) (vel (chordSlice S σ ℓ u₀ w b s))
      (vel (chordSlice S σ ℓ u₀ w b s)) t = chordDensity S σ ℓ u₀ w b s t := by
    rw [S.gA_vel_chart hcd he hsrc, hder.deriv, hread]; rfl
  refine ⟨hgA, fun hneg => ?_⟩
  have hv : (S.met (chordSlice S σ ℓ u₀ w b s t)).g
      (chartAt E (chordSlice S σ ℓ u₀ w b s t) (chordSlice S σ ℓ u₀ w b s t))
      (vel (chordSlice S σ ℓ u₀ w b s) t) (vel (chordSlice S σ ℓ u₀ w b s) t) < 0 := by
    show S.gA (chordSlice S σ ℓ u₀ w b s) (vel (chordSlice S σ ℓ u₀ w b s))
      (vel (chordSlice S σ ℓ u₀ w b s)) t < 0
    rw [hgA]; exact hneg
  have hv0 : vel (E := E) (chordSlice S σ ℓ u₀ w b s) t ≠ 0 := by
    intro h0; rw [h0] at hv; simp at hv
  rw [S.isFutureVecC2_iff_chart hv.le hv0 he hsrc]
  have htr : trD (chartAt E (chordSlice S σ ℓ u₀ w b s t)) (chartAt E (σ u₀))
      (chordSlice S σ ℓ u₀ w b s t) (vel (chordSlice S σ ℓ u₀ w b s) t) =
      chordVel S σ ℓ u₀ w b s := by
    rw [← hder.deriv, deriv_chart hcd he hsrc]; rfl
  rw [htr, hread]; rfl

/-! ### G25: joint `C²` regularity of the chord density -/

/-- The moved start reading `s ↦ c σ(u₀ + s w)` is `C²` at `0`. -/
theorem surfLine_contDiffAt (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X}
    {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ} (hσ : IsNullNormalSurfaceAt S σ ℓ u₀) (w : Fin d → ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => surfRead (E := E) σ u₀ (u₀ + s • w)) 0 := by
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ => u₀ + s • w) 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (surfRead (E := E) σ u₀) (u₀ + (0 : ℝ) • w) := by
    simpa using hσ.2.1
  exact ContDiffAt.comp (g := surfRead (E := E) σ u₀) (f := fun s : ℝ => u₀ + s • w) (0 : ℝ) h2 h1

/-- The chord read `(s,t) ↦ chordRead s t` is `C²` at `(0,t)`. -/
theorem chordRead_joint (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X}
    {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ} (hσ : IsNullNormalSurfaceAt S σ ℓ u₀) (w : Fin d → ℝ)
    (b t : ℝ) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => chordRead S σ ℓ u₀ w b p.1 p.2) (0, t) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => chordVel S σ ℓ u₀ w b p.1) (0, t) := by
  have hA' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => surfRead (E := E) σ u₀ (u₀ + p.1 • w)) (0, t) :=
    ContDiffAt.comp (g := fun s : ℝ => surfRead (E := E) σ u₀ (u₀ + s • w))
      (f := (Prod.fst : ℝ × ℝ → ℝ)) ((0 : ℝ), t) (surfLine_contDiffAt S hσ w) contDiffAt_fst
  refine ⟨?_, ?_⟩
  · show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => surfRead σ u₀ (u₀ + p.1 • w) +
      (p.2 / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + p.1 • w))) (0, t)
    exact hA'.add ((contDiffAt_snd.div_const b).smul (contDiffAt_const.sub hA'))
  · show ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      (1 / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + p.1 • w))) (0, t)
    exact contDiffAt_const.smul (contDiffAt_const.sub hA')

/-- **G25.** -/
theorem chordDensityC2 (S : LorentzSpacetimeC2 E X) : ChordDensityC2 S := by
  intro d σ ℓ u₀ w b t hσ hmem
  obtain ⟨hy, hv⟩ := chordRead_joint S hσ w b t
  have hU : chordRead S σ ℓ u₀ w b 0 t ∈ (S.met (σ u₀)).U := by
    rw [show (S.met (σ u₀)).U = (chartAt E (σ u₀)).target from S.domain _ _]; exact hmem
  have hg : ContDiffAt ℝ 2 (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b 0 t) :=
    (S.met (σ u₀)).c2.contDiffAt ((S.met (σ u₀)).isOpen_U.mem_nhds hU)
  have hgy : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b p.1 p.2))
      (0, t) := hg.comp ((0 : ℝ), t) hy
  exact (hgy.clm_apply hv).clm_apply hv

/-! ### G26: the uniform second-order chord criterion -/

/-- **G26.**  Scope (review M3): the null-base hypothesis can only hold when the chart chord from
`σ(u₀)` to `γ(b)` is null, e.g. when `γ` is a straight line in the atlas chart `chartAt E (σ u₀)` — an
atlas-dependent condition; otherwise the hypotheses fail and the statement is vacuous.  The proof uses
neither that `γ` is a geodesic nor that `ℓ` is a null normal (only `γ(b) ∈ c.source`, the chart-source
and `C²` parts of `IsNullNormalSurfaceAt`), and `b ∈ normalDom` is not assumed. -/
theorem chordUniformCriterion (S : LorentzSpacetimeC2 E X) : ChordUniformCriterion S := by
  intro d σ ℓ u₀ w b hb hσ hend hbase hnull hfirst hsecond hfut
  have he : chartAt E (σ u₀) ∈ atlas E X := chart_mem_atlas E (σ u₀)
  -- (1) the uniform sign of the density (G23 + G25)
  obtain ⟨δ₁, hδ₁, hD⟩ := uniformSecondOrderSign (fun s t => chordDensity S σ ℓ u₀ w b s t) b
    hb.le (fun t ht => chordDensityC2 S d σ ℓ u₀ w b t hσ (hbase t ht)) hnull hfirst hsecond
  -- (2) uniform chart-target containment of the slices
  have hyc : ∀ t, ContinuousAt (fun p : ℝ × ℝ => chordRead S σ ℓ u₀ w b p.1 p.2) (0, t) :=
    fun t => (chordRead_joint S hσ w b t).1.continuousAt
  set O₂ : Set (ℝ × ℝ) :=
    interior {p : ℝ × ℝ | chordRead S σ ℓ u₀ w b p.1 p.2 ∈ (chartAt E (σ u₀)).target} with hO₂
  have hK₂ : ∀ t ∈ Icc 0 b, ((0 : ℝ), t) ∈ O₂ := fun t ht =>
    mem_interior_iff_mem_nhds.2
      ((hyc t).preimage_mem_nhds ((chartAt E (σ u₀)).open_target.mem_nhds (hbase t ht)))
  obtain ⟨δ₂, hδ₂, hbox₂⟩ := SG35Chart.exists_box isOpen_interior hb.le hK₂
  -- (3) the moved start stays in the chart source
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source := by
    have hc : ContinuousAt (fun s : ℝ => u₀ + s • w) 0 := by fun_prop
    have h0 : ∀ᶠ u in 𝓝 (u₀ + (0 : ℝ) • w), σ u ∈ (chartAt E (σ u₀)).source := by
      simpa using hσ.1
    exact hc.preimage_mem_nhds h0
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.eventually_nhds_iff.1 hsrc
  -- (4) the start pairing stays negative (continuity in `s`, relative to `timeField`)
  have hyr : ContinuousAt (fun s : ℝ => chordRead S σ ℓ u₀ w b s 0) 0 :=
    (hyc 0).comp_of_eq (Continuous.prodMk continuous_id continuous_const).continuousAt rfl
  have hU0 : chordRead S σ ℓ u₀ w b 0 0 ∈ (chartAt E (σ u₀)).target := hbase 0 ⟨le_rfl, hb.le⟩
  have hgc : ContinuousAt (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b 0 0) :=
    (S.met (σ u₀)).c2.continuousOn.continuousAt ((S.met (σ u₀)).isOpen_U.mem_nhds
      (by rw [show (S.met (σ u₀)).U = (chartAt E (σ u₀)).target from S.domain _ _]; exact hU0))
  have hTc : ContinuousAt (S.timeField (chartAt E (σ u₀)) he) (chordRead S σ ℓ u₀ w b 0 0) :=
    (S.timeField_cont _ he).continuousAt ((chartAt E (σ u₀)).open_target.mem_nhds hU0)
  have hvc : ContinuousAt (fun s : ℝ => chordVel S σ ℓ u₀ w b s) 0 :=
    (chordRead_joint S hσ w b 0).2.continuousAt.comp_of_eq
      (Continuous.prodMk continuous_id continuous_const).continuousAt rfl
  have hTP : ContinuousAt (fun s : ℝ => chordTimePair S σ ℓ u₀ w b s 0) 0 :=
    ((hgc.comp_of_eq hyr rfl).clm_apply (hTc.comp_of_eq hyr rfl)).clm_apply hvc
  obtain ⟨δ₄, hδ₄, hball₄⟩ := Metric.eventually_nhds_iff.1 (hTP.eventually (gt_mem_nhds hfut))
  -- assemble with `δ = min (min δ₁ δ₂) (min δ₃ δ₄)`
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), hb, lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    fun s hs hs0 => ?_⟩
  have hsabs : |s| < min (min δ₁ δ₂) (min δ₃ δ₄) := abs_lt.2 ⟨hs.1, hs.2⟩
  have hs1 : |s| < δ₁ := lt_of_lt_of_le hsabs ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s| < δ₂ := lt_of_lt_of_le hsabs ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : |s| < δ₃ := lt_of_lt_of_le hsabs ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : |s| < δ₄ := lt_of_lt_of_le hsabs ((min_le_right _ _).trans (min_le_right _ _))
  have hmem : ∀ t ∈ Icc 0 b, chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target := by
    intro t ht
    have h := interior_subset (hbox₂ s (abs_le.1 hs2.le) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact h
  have hstart : σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source :=
    hball₃ (by rw [Real.dist_eq, sub_zero]; exact hs3)
  have hneg : ∀ t ∈ Icc 0 b, chordDensity S σ ℓ u₀ w b s t < 0 := fun t ht => hD s hs0 hs1 t ht
  have hbind := fun t (ht : t ∈ Icc 0 b) => chordDensityBinding S d σ ℓ u₀ w b s t (hmem t ht)
  have hchart := fun t (ht : t ∈ Icc 0 b) => chordSlice_chart S σ ℓ u₀ w b s t (hmem t ht)
  have htime : IsPointwiseTimelikeOn S (chordSlice S σ ℓ u₀ w b s) 0 b := fun t ht => by
    rw [(hbind t ht).1]; exact hneg t ht
  have h0b : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hfut0 : S.IsFutureVecC2 (chordSlice S σ ℓ u₀ w b s 0) (vel (chordSlice S σ ℓ u₀ w b s) 0) :=
    ((hbind 0 h0b).2 (hneg 0 h0b)).2 (hball₄ (by rw [Real.dist_eq, sub_zero]; exact hs4))
  have hFT : S.IsFutureTimelikeC1On (chordSlice S σ ℓ u₀ w b s) 0 b :=
    chordTimelikeOfDensity S _ b hb (fun t ht => (hchart t ht).2.2.1) htime hfut0
  refine ⟨?_, ?_, ?_, fun t ht => (hchart t ht).2.2.1, htime, hFT, ?_⟩
  · -- start on `σ`
    show (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s 0) = σ (u₀ + s • w)
    rw [show chordRead S σ ℓ u₀ w b s 0 = surfRead (E := E) σ u₀ (u₀ + s • w) from by
      simp [chordRead]]
    exact (chartAt E (σ u₀)).left_inv hstart
  · -- end at `γ(b)`
    show (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s b) = normalGeo S σ ℓ u₀ b
    rw [show chordRead S σ ℓ u₀ w b s b = chordEnd S σ ℓ u₀ b from by
      simp only [chordRead]
      rw [div_self hb.ne', one_smul]
      abel]
    exact (chartAt E (σ u₀)).left_inv hend
  · -- continuity on `[0,b]`
    exact fun t ht => (hchart t ht).2.2.1.1.continuousWithinAt
  · -- negative energy
    have heq : EqOn (fun t => S.gA (chordSlice S σ ℓ u₀ w b s) (vel (chordSlice S σ ℓ u₀ w b s))
        (vel (chordSlice S σ ℓ u₀ w b s)) t) (fun t => chordDensity S σ ℓ u₀ w b s t)
        (uIcc 0 b) := by
      intro t ht
      rw [uIcc_of_le hb.le] at ht
      exact (hbind t ht).1
    have hcontD : ContinuousOn (fun t => chordDensity S σ ℓ u₀ w b s t) (Icc 0 b) := by
      have hyt : ContinuousOn (fun t => chordRead S σ ℓ u₀ w b s t) (Icc 0 b) :=
        (continuous_iff_continuousAt.2 fun t =>
          (chordRead_contDiffAt S σ ℓ u₀ w b s t).continuousAt).continuousOn
      have hgo : ContinuousOn (S.met (σ u₀)).g (S.met (σ u₀)).U := (S.met (σ u₀)).c2.continuousOn
      have hmaps : MapsTo (fun t => chordRead S σ ℓ u₀ w b s t) (Icc 0 b) (S.met (σ u₀)).U := by
        intro t ht
        rw [show (S.met (σ u₀)).U = (chartAt E (σ u₀)).target from S.domain _ _]
        exact hmem t ht
      exact ((hgo.comp hyt hmaps).clm_apply continuousOn_const).clm_apply continuousOn_const
    have hint : ∫ t in (0 : ℝ)..b, chordDensity S σ ℓ u₀ w b s t < 0 := by
      have hpos : 0 < ∫ t in (0 : ℝ)..b, -chordDensity S σ ℓ u₀ w b s t := by
        refine intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hb
        · exact (hcontD.neg).intervalIntegrable_of_Icc hb.le
        · exact neg_pos.2 (hneg t (Ioo_subset_Icc_self ht))
      rw [intervalIntegral.integral_neg] at hpos
      linarith
    show 1 / 2 * ∫ t in (0 : ℝ)..b, _ < 0
    rw [intervalIntegral.integral_congr heq]
    linarith

/-- **SG-37 main root.** -/
theorem sg37MainRoot (S : LorentzSpacetimeC2 E X) : SG37MainRoot S :=
  ⟨chordTimelikeOfDensity S, uniformSecondOrderSign, chordDensityBinding S, chordDensityC2 S,
    chordUniformCriterion S⟩

end General

end SG37Spec

end SingularityLab.Geometry
