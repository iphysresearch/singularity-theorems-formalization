import SingularityLab.Geometry.SG35Head
import SingularityLab.Geometry.C2RadialEnergy
import SingularityLab.Geometry.C2NullCorr
import SingularityLab.Geometry.SG34Bridge
import SingularityLab.Analysis.ParamIntegral

/-!
# SG-35 (V): G13 `SurfaceStartBridge`, G14 `FocalSurfaceVariation`,
# G15 `TrappedSurfaceVariationPackage`, root `sg35MainRoot`

The glued surface-start variation = head piece (G12, `head_aux`) on `[0, τ]` + the frozen SG-23
radial pieces of `V₁` on `[τ, t₁]` and of `V₂` on `[t₁, b]` (`radialSecondVariation`): exact
junctions (the radial `s`-geodesic at `τ`; equal values at `t₁`), fixed end (`V₂(b) = 0`), energy
of the glued slice = sum of the piece energies (the velocity of the glued slice agrees with that of
the piece on each open piece), `E′(0)` telescopes to `g(V₂(b), γ′(b)) − g(∂_wσ, ℓ) = 0`, and
`E″(0) = I(V₁; 0, τ) − II_ℓ(w,w) + I(V₁; τ, t₁) + I(V₂; t₁, b) = surfaceIndex` by interval
additivity and the frozen SG-32 G1 (`χ(w,w) = −II_ℓ(w,w)`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Interval integrals only see the open interval (integrable comparison function). -/
theorem integral_congr_Ioo' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (h : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f MeasureTheory.volume a b ∧ ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have hne : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ b := by
    rw [MeasureTheory.ae_iff]
    have : {a_1 : ℝ | ¬a_1 ≠ b} = {b} := by ext; simp
    rw [this]; exact MeasureTheory.measure_singleton b
  have hae : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ uIoc a b → f t = g t := by
    filter_upwards [hne] with t htb hti
    rw [uIoc_of_le hab] at hti
    exact h t ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩
  refine ⟨?_, intervalIntegral.integral_congr_ae hae⟩
  rw [intervalIntegrable_iff] at hg ⊢
  exact hg.congr_fun_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2
    (hae.mono fun t ht hti => (ht hti).symm))

/-- The energy density of a curve only depends on the curve near `t`. -/
theorem gA_vel_congr (S : LorentzSpacetimeC2 E X) {F G : ℝ → X} {t : ℝ} (h : F =ᶠ[𝓝 t] G) :
    S.gA F (vel F) (vel F) t = S.gA G (vel G) (vel G) t := by
  have ht : F t = G t := h.eq_of_nhds
  have hv : vel (E := E) F t = vel G t := by
    simp only [vel]
    rw [ht]
    exact (h.fun_comp (chartAt E (G t))).deriv_eq
  simp only [LorentzSpacetimeC2.gA]
  rw [hv, ht]

variable {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}

set_option maxHeartbeats 1000000 in
/-- **G13.** -/
theorem surfaceStartBridge (S : LorentzSpacetimeC2 E X) : SurfaceStartBridge S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ t₁ b hV₁ hV₂ ht₁ ht₁b hbD hV10 hV1t hV2b
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  refine ⟨?_, fun τ hτ hτt₁ hsrc => ?_⟩
  · have hte : normalGeo S σ ℓ u₀ 0 ∈ (chartAt E (σ u₀)).source := by
      rw [hγ0]; exact mem_chart_source E _
    obtain ⟨ε, hε, -, hsrcε⟩ := exists_Ioo_chart hγ.1 h0D (hγ.continuousAt S h0D) hte
    exact ⟨ε, hε, fun τ hτ t ht => hsrcε t ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩⟩
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  have hIcc : Icc 0 b ⊆ D := hγ.2.1.Icc_subset h0D hbD
  have hτD : τ ∈ D := hIcc ⟨hτ.le, by linarith⟩
  have ht₁D : t₁ ∈ D := hIcc ⟨by linarith, ht₁b.le⟩
  obtain ⟨δh, hδh, ⟨hhead, hcent, E₀, hE₀, hE₀0, hE₀'⟩, hint₀⟩ :=
    head_aux S σ ℓ u₀ w hσ V₁ τ hV₁ hV10 hτ hτD hsrc
  obtain ⟨η₁, L₁, R₁, hη₁, hL₁, hR₁, -, hF₁, -, hEP₁, -⟩ :=
    radialSecondVariation S γ D V₁ τ t₁ hγ hτt₁
      (fun t ht => hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩) hV₁
  obtain ⟨η₂, L₂, R₂, hη₂, hL₂, hR₂, -, hF₂, -, hEP₂, -⟩ :=
    radialSecondVariation S γ D V₂ t₁ b hγ ht₁b
      (fun t ht => hIcc ⟨by linarith [ht.1], ht.2⟩) hV₂
  obtain ⟨-, -, -, -, -, -, hint₁, δ₁, hδ₁, hδη₁, hE₁, hE₁0, hE₁', -, -⟩ := hEP₁
  obtain ⟨-, -, -, -, -, -, hint₂, δ₂, hδ₂, hδη₂, hE₂, hE₂0, hE₂', -, -⟩ := hEP₂
  obtain ⟨-, -, -, hP₁, -, -⟩ := hF₁
  obtain ⟨-, -, -, hP₂, -, -⟩ := hF₂
  set δ := min (min δh δ₁) δ₂ with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδh hδ₁) hδ₂
  have hsh : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δh) δh := fun s hs =>
    ⟨by linarith [hs.1, min_le_left (min δh δ₁) δ₂, min_le_left δh δ₁],
      by linarith [hs.2, min_le_left (min δh δ₁) δ₂, min_le_left δh δ₁]⟩
  have hs₁ : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δ₁) δ₁ := fun s hs =>
    ⟨by linarith [hs.1, min_le_left (min δh δ₁) δ₂, min_le_right δh δ₁],
      by linarith [hs.2, min_le_left (min δh δ₁) δ₂, min_le_right δh δ₁]⟩
  have hs₂ : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δ₂) δ₂ := fun s hs =>
    ⟨by linarith [hs.1, min_le_right (min δh δ₁) δ₂], by linarith [hs.2, min_le_right (min δh δ₁) δ₂]⟩
  have hη₁' : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-η₁) η₁ := fun s hs =>
    ⟨by linarith [(hs₁ s hs).1], by linarith [(hs₁ s hs).2]⟩
  have hη₂' : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-η₂) η₂ := fun s hs =>
    ⟨by linarith [(hs₂ s hs).1], by linarith [(hs₂ s hs).2]⟩
  set F := surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ with hFdef
  have hF : ∀ s t, F s t = if t ≤ τ then headVar S σ ℓ u₀ w V₁ τ s t
      else if t ≤ t₁ then S.radialVar γ V₁ s t else S.radialVar γ V₂ s t := fun s t => rfl
  have hjunc : ∀ s, S.radialVar γ V₁ s t₁ = S.radialVar γ V₂ s t₁ := fun s => by
    simp only [LorentzSpacetimeC2.radialVar, hV1t]
  have eq0 : ∀ s, EqOn (F s) (headVar S σ ℓ u₀ w V₁ τ s) (Icc 0 τ) := fun s t ht => by
    rw [hF, if_pos ht.2]
  have eq1 : ∀ s ∈ Ioo (-δ) δ, EqOn (F s) (S.radialSlice γ V₁ s) (Icc τ t₁) := fun s hs t ht => by
    rw [hF]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [if_pos le_rfl]; exact ((hhead s (hsh s hs)).2.1)
    · rw [if_neg (not_le.2 h), if_pos ht.2]; rfl
  have eq2 : ∀ s, EqOn (F s) (S.radialSlice γ V₂ s) (Icc t₁ b) := fun s t ht => by
    rw [hF]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [if_neg (not_le.2 hτt₁), if_pos le_rfl]; exact hjunc s
    · rw [if_neg (not_le.2 (lt_trans hτt₁ h)), if_neg (not_le.2 h)]; rfl
  have hIoo₁ : ∀ t ∈ Icc τ t₁, t ∈ Ioo L₁ R₁ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo₂ : ∀ t ∈ Icc t₁ b, t ∈ Ioo L₂ R₂ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have c1₁ : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc τ t₁, C1CurveAt (E := E) (S.radialSlice γ V₁ s) t :=
    fun s hs t ht => hP₁ s (hη₁' s hs) t (hIoo₁ t ht)
  have c1₂ : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc t₁ b, C1CurveAt (E := E) (S.radialSlice γ V₂ s) t :=
    fun s hs t ht => hP₂ s (hη₂' s hs) t (hIoo₂ t ht)
  have cont : ∀ s ∈ Ioo (-δ) δ, ContinuousOn (F s) (Icc 0 b) := fun s hs => by
    have g0 : ContinuousOn (headVar S σ ℓ u₀ w V₁ τ s) (Icc 0 τ) := fun t ht =>
      ((hhead s (hsh s hs)).2.2 t ht).1.continuousWithinAt
    have g1 : ContinuousOn (S.radialSlice γ V₁ s) (Icc τ t₁) := fun t ht =>
      (c1₁ s hs t ht).1.continuousWithinAt
    have g2 : ContinuousOn (S.radialSlice γ V₂ s) (Icc t₁ b) := fun t ht =>
      (c1₂ s hs t ht).1.continuousWithinAt
    have h0 : ContinuousOn (F s) (Icc 0 τ) := g0.congr (eq0 s)
    have h1 : ContinuousOn (F s) (Icc τ t₁) := g1.congr (eq1 s hs)
    have h2 : ContinuousOn (F s) (Icc t₁ b) := g2.congr (eq2 s)
    have hU : Icc 0 b = (Icc 0 τ ∪ Icc τ t₁) ∪ Icc t₁ b := by
      rw [Icc_union_Icc_eq_Icc hτ.le hτt₁.le, Icc_union_Icc_eq_Icc (by linarith) ht₁b.le]
    rw [hU]
    exact (h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc).union_of_isClosed h2
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hdec : ∀ s ∈ Ioo (-δ) δ, surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b s =
      S.curveEnergyC2 (headVar S σ ℓ u₀ w V₁ τ s) 0 τ + S.curveEnergyC2 (S.radialSlice γ V₁ s) τ t₁ +
        S.curveEnergyC2 (S.radialSlice γ V₂ s) t₁ b := fun s hs => by
    obtain ⟨i0, I0⟩ := integral_congr_Ioo' (f := fun t => S.gA (F s) (vel (F s)) (vel (F s)) t)
      hτ.le (hint₀ s (hsh s hs)) fun t ht => gA_vel_congr S (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact eq0 s (Ioo_subset_Icc_self hr))
    obtain ⟨i1, I1⟩ := integral_congr_Ioo' (f := fun t => S.gA (F s) (vel (F s)) (vel (F s)) t)
      hτt₁.le (hint₁ s (hη₁' s hs)) fun t ht => gA_vel_congr S (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact eq1 s hs (Ioo_subset_Icc_self hr))
    obtain ⟨i2, I2⟩ := integral_congr_Ioo' (f := fun t => S.gA (F s) (vel (F s)) (vel (F s)) t)
      ht₁b.le (hint₂ s (hη₂' s hs)) fun t ht => gA_vel_congr S (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact eq2 s (Ioo_subset_Icc_self hr))
    simp only [surfStartEnergy, LorentzSpacetimeC2.curveEnergyC2]
    rw [← intervalIntegral.integral_add_adjacent_intervals i0 (i1.trans i2),
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2, I0, I1, I2]
    simp only [LorentzSpacetimeC2.energyDensity]
    ring
  set E₁t : ℝ → ℝ := fun s => E₀ s + (∫ t in τ..t₁, SG23Spec.gPU S γ V₁ s t) +
    ∫ t in t₁..b, SG23Spec.gPU S γ V₂ s t with hE₁tdef
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  refine ⟨δ, hτ, hτt₁, ht₁b, hδ, fun s hs => ⟨?_, ?_, (hhead s (hsh s hs)).2.1, hjunc s, cont s hs,
    eq0 s, eq1 s hs, eq2 s, (hhead s (hsh s hs)).2.2, c1₁ s hs, c1₂ s hs⟩, ?_, ?_, ?_, ?_, E₁t,
    fun s hs => ?_, ?_, ?_⟩
  · show F s 0 = _
    rw [hF, if_pos hτ.le]; exact (hhead s (hsh s hs)).1
  · show F s b = _
    rw [hF, if_neg (by linarith : ¬ b ≤ τ), if_neg (not_le.2 ht₁b)]
    exact (S.radialVar_of_zero hV2b s).1
  · intro t ht
    show F 0 t = _
    rw [hF]
    split_ifs with h1 h2
    · exact (hcent t ⟨ht.1, h1⟩).1
    · exact (S.maxGeo_spec (γ t) (V₁ t) 0).2.1
    · exact (S.maxGeo_spec (γ t) (V₂ t) 0).2.1
  · intro t ht
    show vel (fun s => F s t) 0 = V₁ t
    by_cases h : t ≤ τ
    · rw [show (fun s => F s t) = fun s => headVar S σ ℓ u₀ w V₁ τ s t from
        funext fun s => if_pos h]
      exact (hcent t ⟨ht.1, h⟩).2
    · rw [show (fun s => F s t) = S.maxGeo (γ t) (V₁ t) 0 from
        funext fun s => by rw [hF, if_neg h, if_pos ht.2]; rfl]
      exact (S.maxGeo_spec (γ t) (V₁ t) 0).2.2.1
  · intro t ht
    show vel (fun s => F s t) 0 = V₂ t
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      rw [show (fun s => F s t₁) = S.maxGeo (γ t₁) (V₁ t₁) 0 from
        funext fun s => by rw [hF, if_neg (not_le.2 hτt₁), if_pos le_rfl]; rfl, ← hV1t]
      exact (S.maxGeo_spec (γ t₁) (V₁ t₁) 0).2.2.1
    · rw [show (fun s => F s t) = S.maxGeo (γ t) (V₂ t) 0 from
        funext fun s => by rw [hF, if_neg (not_le.2 (lt_trans hτt₁ h)), if_neg (not_le.2 h)]; rfl]
      exact (S.maxGeo_spec (γ t) (V₂ t) 0).2.2.1
  · obtain ⟨-, I⟩ := integral_congr_Ioo' (f := fun t => S.gA (F 0) (vel (F 0)) (vel (F 0)) t)
      (g := fun _ => (0 : ℝ)) (a := 0) (b := b) (by linarith) intervalIntegrable_const fun t ht => by
        have hev : F 0 =ᶠ[𝓝 t] γ := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
          rw [hF]
          split_ifs with h1 h2
          · exact (hcent r ⟨hr.1.le, h1⟩).1
          · exact (S.maxGeo_spec (γ r) (V₁ r) 0).2.1
          · exact (S.maxGeo_spec (γ r) (V₂ r) 0).2.1
        rw [gA_vel_congr S hev]
        exact normalGeo_null S hσ (hIcc ⟨ht.1.le, ht.2.le⟩)
    show (1 / 2) * ∫ t in (0 : ℝ)..b, S.gA (F 0) (vel (F 0)) (vel (F 0)) t = 0
    rw [I]; simp
  · have hsum := ((hE₀ s (hsh s hs)).add (hE₁ s (hs₁ s hs))).add (hE₂ s (hs₂ s hs))
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact hdec r hr
  · have hg1 : S.gA γ V₁ (vel γ) t₁ = S.gA γ V₂ (vel γ) t₁ := by
      simp only [LorentzSpacetimeC2.gA, hV1t]
    have hg2 : S.gA γ V₂ (vel γ) b = 0 := by
      simp only [LorentzSpacetimeC2.gA, hV2b, map_zero, zero_apply]
    have hg3 : S.gA γ V₁ (vel γ) 0 = 0 := by
      rw [gA_zero, hV10, hv0, gBase_symm]; exact gBase_ell_tan S hσ w
    simp only [hE₁tdef]
    rw [hE₀0, hE₁0, hE₂0, hg1, hg2, hg3]
    ring
  · have hcD := S.indexDensity_continuousOn hγ hV₁
    have hadd : S.indexForm γ V₁ 0 τ + S.indexForm γ V₁ τ t₁ = S.indexForm γ V₁ 0 t₁ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hcD.mono fun t ht => hIcc ⟨ht.1, by linarith [ht.2]⟩).intervalIntegrable_of_Icc hτ.le)
        ((hcD.mono fun t ht => hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩).intervalIntegrable_of_Icc
          hτt₁.le)
    have hχ : chiForm S σ ℓ u₀ w w = -nullSecondFF S σ ℓ u₀ w w :=
      ((weingartenBridge S) d σ ℓ u₀ hσ).1 w w
    refine ((hE₀'.add hE₁').add hE₂').congr_deriv ?_
    unfold surfaceIndex
    rw [← hadd, hχ]
    ring

/-- Negative second derivative of the actual energy ⇒ negative-energy slices for small `s ≠ 0`. -/
theorem neg_energy_of {S : LorentzSpacetimeC2 E X} {w : Fin d → ℝ} {V₁ V₂ : ℝ → E}
    {τ t₁ b δ Q : ℝ} (h : IsSurfaceStartVariation S σ ℓ u₀ w V₁ V₂ τ t₁ b δ Q) (hQ : Q < 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
      surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b s < 0 := by
  obtain ⟨-, -, -, hδ, -, -, -, -, hE0, E₁, hE₁, hE₁0, hE₁'⟩ := h
  obtain ⟨ε, hε, hlt⟩ := Analysis.lt_of_deriv2_pos
    (L := fun s => -surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b s) (L₁ := fun s => -E₁ s) hδ
    (fun s hs => (hE₁ s hs).neg) (by simp [hE₁0]) (by linarith : 0 < -Q) hE₁'.neg
  refine ⟨ε, hε, fun s hs hs' => ?_⟩
  have := hlt s hs hs'
  linarith [hE0]

/-- **G14.** -/
theorem focalSurfaceVariation (S : LorentzSpacetimeC2 E X) : FocalSurfaceVariation S := by
  intro d hdim σ ℓ u₀ u hσ hu J hJ c t₁ β b hc ht₁D ht₁ hfoc hbD ht₁b
  obtain ⟨P, hP, hPt₁, hY1, hW1, -, -, hWb, -, -, hall⟩ :=
    (surfaceFocalIndex S) d hdim σ ℓ u₀ u hσ hu J hJ c t₁ β b hc ht₁D ht₁ hfoc hbD ht₁b
  set ε := conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) with hεdef
  obtain ⟨hstart, hjunc, hformula, hneg, -⟩ := hall ε
  have hC1₁ : C1Along (normalGeo S σ ℓ u₀) (focalBroken₁ S σ ℓ u₀ J c β t₁ P b ε)
      (normalDom S σ ℓ u₀) := c1Along_add_smul hY1 hW1 ε
  have hC1₂ : C1Along (normalGeo S σ ℓ u₀) (focalBroken₂ P t₁ b ε) (normalDom S σ ℓ u₀) :=
    c1Along_smul hW1 ε
  have hb0 : focalBroken₂ P t₁ b ε b = 0 := by simp only [focalBroken₂, hWb, smul_zero]
  have hQ := hneg rfl
  obtain ⟨⟨τ₀, hτ₀, hsrc⟩, hmain⟩ := (surfaceStartBridge S) d σ ℓ u₀ (∑ a, c a • u a) hσ
    (focalBroken₁ S σ ℓ u₀ J c β t₁ P b ε) (focalBroken₂ P t₁ b ε) t₁ b hC1₁ hC1₂ ht₁ ht₁b hbD
    hstart hjunc hb0
  have hfm : surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) (focalBroken₁ S σ ℓ u₀ J c β t₁ P b ε)
      (focalBroken₂ P t₁ b ε) t₁ b =
      -2 * ε * focalAlpha S σ ℓ u₀ J c β t₁ + ε ^ 2 * focalBetaP S σ ℓ u₀ P t₁ b := hformula
  have hQ' : -2 * ε * focalAlpha S σ ℓ u₀ J c β t₁ + ε ^ 2 * focalBetaP S σ ℓ u₀ P t₁ b < 0 :=
    hfm ▸ hQ
  refine ⟨P, hP, hPt₁, hfm, hQ', min τ₀ t₁, lt_min hτ₀ ht₁, fun τ hτ => ?_⟩
  obtain ⟨δ, hδ⟩ := hmain τ hτ.1 (lt_of_lt_of_le hτ.2 (min_le_right _ _))
    (hsrc τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
  rw [hfm] at hδ
  exact ⟨δ, hδ, neg_energy_of hδ hQ'⟩

/-- **G15.** -/
theorem trappedSurfaceVariationPackage (S : LorentzSpacetimeC2 E X) :
    TrappedSurfaceVariationPackage S := by
  intro d hdim hd σ ℓ u₀ u hσ hu hθ hric J hJ
  obtain ⟨n, e, hframe, he0, hbranch⟩ :=
    (trappedFocalIndexPackage S) d hdim hd σ ℓ u₀ u hσ hu hθ hric J hJ
  refine ⟨n, e, hframe, he0, ?_⟩
  rcases hbranch with ⟨t₁, ht₁D, ht₁, ht₁le, hIcc, hfocal, c, hc, β, hfoc, -, hexb, hall⟩ | hinc
  · left
    refine ⟨t₁, ht₁D, ht₁, ht₁le, hIcc, hfocal, c, hc, β, hfoc, hexb, fun b hbD htb => ?_⟩
    obtain ⟨V₁, V₂, hC1₁, hC1₂, hperp, h0, hj, hb, hneg⟩ := hall b hbD htb
    obtain ⟨⟨τ₀, hτ₀, hsrc⟩, hmain⟩ := (surfaceStartBridge S) d σ ℓ u₀ (∑ a, c a • u a) hσ
      V₁ V₂ t₁ b hC1₁ hC1₂ ht₁ htb hbD h0 hj hb
    refine ⟨V₁, V₂, _, hC1₁, hC1₂, hperp, h0, hj, hb, rfl, hneg, min τ₀ t₁, lt_min hτ₀ ht₁,
      fun τ hτ => ?_⟩
    obtain ⟨δ, hδ⟩ := hmain τ hτ.1 (lt_of_lt_of_le hτ.2 (min_le_right _ _))
      (hsrc τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
    exact ⟨δ, hδ, neg_energy_of hδ hneg⟩
  · exact Or.inr hinc

/-- **SG-35 main root.** -/
theorem sg35MainRoot (S : LorentzSpacetimeC2 E X) : SG35MainRoot S :=
  ⟨headSecondVariation S, surfaceStartBridge S, focalSurfaceVariation S,
    trappedSurfaceVariationPackage S⟩

end SG35Spec

end SingularityLab.Geometry
