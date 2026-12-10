import SingularityLab.Geometry.C2LinearRepairTimelike

/-!
Actual ambient continuity is recovered by actual chart inversion;
compact-interval overlap shrinking then gives actual mismatch C⁰ on a closed parameter box.
The little-o junction helper derives all source/target events from ordinary actual continuity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

/-- A continuous fixed-chart reading and ACTUAL source membership give actual ambient C⁰.
This applies to the entire closed phase strip, including both time endpoints. -/
theorem c2_continuousOn_actual_of_chart_read {Y : Type*} [TopologicalSpace Y]
    {F : Y → X} {K : Set Y} {e : OpenPartialHomeomorph X E}
    (hsrc : ∀ y ∈ K, F y ∈ e.source)
    (hread : ContinuousOn (fun y => e (F y)) K) : ContinuousOn F K := by
  have hc : ContinuousOn (fun y => e.symm (e (F y))) K :=
    e.symm.continuousOn.comp hread (fun y hy => e.map_source (hsrc y hy))
  exact hc.congr (fun y hy => (e.left_inv (hsrc y hy)).symm)

/-- Actual ambient endpoint continuity constructs a smaller closed parameter strip lying
in the junction's right chart. On that strip the ACTUAL mismatch is continuous. -/
theorem c2_junctionMismatch_continuousOn_shrink
    {L R : ℝ → ℝ → X} {e : OpenPartialHomeomorph X E} {a ρ : ℝ}
    (hρ : 0 < ρ)
    (hL : ContinuousOn (fun s => L s a) (Icc (-ρ) ρ))
    (hR : ContinuousOn (fun s => R s a) (Icc (-ρ) ρ))
    (hjoin0 : L 0 a = R 0 a) (hsrc0 : R 0 a ∈ e.source) :
    ∃ δ > 0, δ ≤ ρ ∧
      (∀ s : ℝ, |s| ≤ δ → L s a ∈ e.source ∧ R s a ∈ e.source) ∧
      ContinuousOn (c2JunctionMismatch e L R a) (Icc (-δ) δ) := by
  have h0 : Icc (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hρ
  have hLc := hL.continuousAt h0
  have hRc := hR.continuousAt h0
  have hL0 : L 0 a ∈ e.source := by rw [hjoin0]; exact hsrc0
  have hLs : ∀ᶠ s in 𝓝 (0 : ℝ), L s a ∈ e.source :=
    hLc.preimage_mem_nhds (e.open_source.mem_nhds hL0)
  have hRs : ∀ᶠ s in 𝓝 (0 : ℝ), R s a ∈ e.source :=
    hRc.preimage_mem_nhds (e.open_source.mem_nhds hsrc0)
  have hsource : ∀ᶠ s in 𝓝 (0 : ℝ), L s a ∈ e.source ∧ R s a ∈ e.source :=
    hLs.and hRs
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 hsource
  let δ : ℝ := min ρ (ε / 2)
  have hδ : 0 < δ := lt_min hρ (half_pos hε)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hsub : Icc (-δ) δ ⊆ Icc (-ρ) ρ :=
    Icc_subset_Icc (neg_le_neg hδρ) hδρ
  have hsrc : ∀ s : ℝ, |s| ≤ δ → L s a ∈ e.source ∧ R s a ∈ e.source := by
    intro s hs
    apply hεball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hs.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ, hδρ, hsrc, ?_⟩
  exact (e.continuousOn.comp (hL.mono hsub) (fun s hs => (hsrc s (abs_le.mpr hs)).1)).sub
    (e.continuousOn.comp (hR.mono hsub) (fun s hs => (hsrc s (abs_le.mpr hs)).2))

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual raw branches need only agree at the moving junction for s near zero. All
chart-source and corrected-target events are DERIVED here from actual endpoint continuity.
The physical tangent correspondence is the checked derivative of the actual transition. -/
theorem c2_raw_chartCorr_junction_isLittleO
    {eL eR : OpenPartialHomeomorph X E} (heL : eL ∈ atlas E X) (heR : eR ∈ atlas E X)
    {FL FR : ℝ → ℝ → X} {νL νR : ℝ → ℝ} {VL VR : ℝ → E} {x : X} {a : ℝ}
    (hxL : x ∈ eL.source) (hxR : x ∈ eR.source)
    (hFL : ContinuousAt (fun s => FL s a) 0) (hFL0 : FL 0 a = x)
    (hjoin : ∀ᶠ s in 𝓝 (0 : ℝ), FL s a = FR s a)
    (hν : νL a = νR a) (hvec : VR a = trD eL eR x (VL a)) :
    c2JunctionMismatch eR (SG40Spec.chartCorr eL FL νL VL)
      (SG40Spec.chartCorr eR FR νR VR) a =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2) := by
  have hL0 : FL 0 a ∈ eL.source := by rw [hFL0]; exact hxL
  have hjoinEq : (fun s : ℝ => FL s a) =ᶠ[𝓝 (0 : ℝ)] (fun s => FR s a) := hjoin
  have hR0 : FR 0 a = x := hjoinEq.self_of_nhds.symm.trans hFL0
  have hFR : ContinuousAt (fun s => FR s a) 0 := hFL.congr_of_eventuallyEq hjoinEq.symm
  have hreadL : ContinuousAt (fun s => eL (FL s a)) 0 :=
    ContinuousAt.comp (g := eL) (f := fun s : ℝ => FL s a) (eL.continuousAt hL0) hFL
  have hreadR : ContinuousAt (fun s => eR (FR s a)) 0 :=
    ContinuousAt.comp (g := eR) (f := fun s : ℝ => FR s a)
      (eR.continuousAt (by rw [hR0]; exact hxR)) hFR
  have hbase : ∀ᶠ s in 𝓝 (0 : ℝ), FL s a ∈ eL.source :=
    hFL.preimage_mem_nhds (eL.open_source.mem_nhds hL0)
  have htarget : ∀ᶠ s in 𝓝 (0 : ℝ),
      eR (FR s a) + (s ^ 2 * νR a) • VR a ∈ eR.target := by
    have hc : ContinuousAt (fun s : ℝ => eR (FR s a) + (s ^ 2 * νR a) • VR a) 0 :=
      hreadR.add (by fun_prop)
    apply hc.preimage_mem_nhds
    apply eR.open_target.mem_nhds
    simpa only [hR0, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero] using eR.map_source hxR
  exact c2JunctionMismatch_chartCorr_isLittleO_of_join heL heR hxL hxR hreadL hFL0
    hjoin hν hvec hbase htarget

end SingularityLab.Geometry
