import SingularityLab.Geometry.RadialWarpRestrictedNullLine

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Matrix MatrixODE ControlProfile
open Minkowski (E4)

private theorem parentCarrierNonempty : Nonempty (OpenMetric.Carrier metric) := ⟨nullLine 0⟩
attribute [local instance] parentCarrierNonempty

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]
variable (hmem : ∀ s, nullCircleCoords collarWarp collarWarp_contDiff warpLower s ∈ V)

/-- Both sides evaluate the same actual ambient metric, on different carriers. -/
theorem restrictedNullLine_gA (Z W : ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).gA (restrictedNullLine V hV hVG hmem) Z W s =
      spacetime.gA nullLine Z W s := rfl

theorem restrictedNullLine_vel :
    vel (E := E4) (restrictedNullLine V hV hVG hmem) = vel nullLine := rfl

/-- Use genuine whole-function rep_chart_id before differentiating the field. -/
theorem restrictedNullLine_covDA (Z : ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).covDA (restrictedNullLine V hV hVG hmem) Z s =
      spacetime.covDA nullLine Z s := by
  have hn := OpenMetric.spacetime_covDA (restrictedMetric V hV hVG) timeVector
    (restrictedMetric_time_cont V hV hVG)
    (fun _ hz => restrictedMetric_time_timelike V hV hVG hz)
    (restrictedNullLine V hV hVG hmem) Z s
  have ho := OpenMetric.spacetime_covDA metric timeVector
    (Tube.metric_time_cont collarWarp collarWarp_contDiff collarWarp_pos Q L Q_contDiff L_contDiff)
    (fun _ hz => Tube.metric_time_timelike collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff hz)
    nullLine Z s
  have hΓ : (restrictedMetric V hV hVG).Γ = metric.Γ := rfl
  rw [hΓ] at hn
  exact hn.trans ho.symm


theorem restrictedNullLine_parallelAt_iff (Z : ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).ParallelAt (restrictedNullLine V hV hVG hmem) Z s ↔
      spacetime.ParallelAt nullLine Z s := by
  have hn := OpenMetric.spacetime_parallelAt_iff (restrictedMetric V hV hVG) timeVector
    (restrictedMetric_time_cont V hV hVG)
    (fun _ hz => restrictedMetric_time_timelike V hV hVG hz)
    (restrictedNullLine V hV hVG hmem) Z s
  have ho := OpenMetric.spacetime_parallelAt_iff metric timeVector
    (Tube.metric_time_cont collarWarp collarWarp_contDiff collarWarp_pos Q L Q_contDiff L_contDiff)
    (fun _ hz => Tube.metric_time_timelike collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff hz)
    nullLine Z s
  have hΓ : (restrictedMetric V hV hVG).Γ = metric.Γ := rfl
  rw [hΓ] at hn
  exact hn.trans ho.symm


theorem restrictedNullLine_riemA (Z W Y : ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).riemA (restrictedNullLine V hV hVG hmem) Z W Y s =
      spacetime.riemA nullLine Z W Y s := rfl

/-- Construct a new smooth frame on the actual new curve and actual new S. -/
theorem restrictedNullLine_nullFrame :
    (restrictedSpacetime V hV hVG).IsNullFrameAlong (restrictedNullLine V hV hVG hmem)
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ := by
  have hF : spacetime.IsNullFrameAlong nullLine
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ :=
    Tube.completeNull_nullFrame collarWarp_contDiff warpLower Q_contDiff L_contDiff
  have hv := restrictedNullLine_vel V hV hVG hmem
  refine ⟨restrictedNullLine_geodesic V hV hVG hmem,
    fun s hs => (restrictedNullLine_parallelAt_iff V hV hVG hmem _ s).mpr
      (hF.parallel_l s hs),
    fun i s hs => (restrictedNullLine_parallelAt_iff V hV hVG hmem _ s).mpr
      (hF.parallel i s hs), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [restrictedNullLine_gA, hv]
    exact hF.null s hs
  · intro s hs
    rw [restrictedNullLine_gA]
    exact hF.null_l s hs
  · intro s hs
    rw [restrictedNullLine_gA, hv]
    exact hF.cross s hs
  · intro s hs i
    rw [restrictedNullLine_gA, hv]
    exact hF.perp_k s hs i
  · intro s hs i
    rw [restrictedNullLine_gA]
    exact hF.perp_l s hs i
  · intro s hs i j
    rw [restrictedNullLine_gA]
    exact hF.orthonormal s hs i j

theorem restrictedNullLine_c2_nullFrame :
    (restrictedSpacetime V hV hVG).toC2.IsNullFrameAlong
      (restrictedNullLine V hV hVG hmem)
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ :=
  ((restrictedSpacetime V hV hVG).toC2_nullFrame_iff _ _ _ _).mpr
    (restrictedNullLine_nullFrame V hV hVG hmem)

/-- No curvature field is supplied: actual restriction keeps the actual Riemann. -/
theorem restrictedNullLine_c2_tidalA (e : Fin 2 → ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).toC2.tidalA
      (restrictedNullLine V hV hVG hmem) e s = spacetime.toC2.tidalA nullLine e s := by
  ext i j
  have hr : (restrictedSpacetime V hV hVG).toC2.riemA
      (restrictedNullLine V hV hVG hmem) (e j)
      (vel (restrictedNullLine V hV hVG hmem)) (vel (restrictedNullLine V hV hVG hmem)) =
      spacetime.toC2.riemA nullLine (e j) (vel nullLine) (vel nullLine) := by
    funext r
    simp only [LorentzSpacetime.toC2_riemA, restrictedNullLine_riemA, restrictedNullLine_vel]
    exact (spacetime.toC2_riemA nullLine (e j) (vel nullLine) (vel nullLine) r).symm
  simp only [LorentzSpacetimeC2.tidalA, LorentzSpacetime.toC2_gA]
  rw [hr, restrictedNullLine_gA]
  exact (spacetime.toC2_gA nullLine (e i)
    (spacetime.toC2.riemA nullLine (e j) (vel nullLine) (vel nullLine)) s).symm

/-- Equality of the original actual finite interval integrals, not a redefinition. -/
theorem restrictedNullLine_sixMatrix_eq_target :
    tidalSixMatrix ((restrictedSpacetime V hV hVG).toC2.tidalA
      (restrictedNullLine V hV hVG hmem)
      (nullScreenField collarWarp collarWarp_contDiff warpLower))
      (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) =
    tidalSixMatrix targetK (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2)) := by
  have hK := funext (restrictedNullLine_c2_tidalA V hV hVG hmem
    (nullScreenField collarWarp collarWarp_contDiff warpLower))
  rw [hK]
  exact nullLine_sixMatrix_eq_target

theorem restrictedNullLine_sixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix ((restrictedSpacetime V hV hVG).toC2.tidalA
        (restrictedNullLine V hV hVG hmem)
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ
        rotatingSixCoefficients) < 0 := by
  rw [restrictedNullLine_sixMatrix_eq_target]
  exact targetSixMatrix_negative

/-- Re-run the general actual criterion on new S; no old Jacobi conclusion used. -/
theorem restrictedNullLine_conjugate_target_window :
    ∃ t ∈ Ioc (9:ℝ) (pulseLength+11),
      (restrictedSpacetime V hV hVG).toC2.IsConjugateAlong
        (restrictedNullLine V hV hVG hmem) univ 9 t := by
  refine LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
    (S := (restrictedSpacetime V hV hVG).toC2) Minkowski.finrank_E4
    (restrictedNullLine_c2_nullFrame V hV hVG hmem)
    (a := (9:ℝ)) (b := pulseLength+11)
    (by unfold pulseLength; nlinarith [Real.pi_pos]) (subset_univ _)
    (tidalUnitRampCutoff_contDiff pulseLength) (tidalUnitRampCutoff_zero pulseLength)
    (tidalUnitRampCutoff_one pulseLength) (2*(pulseLength+2)) ?_
  exact ⟨rotatingSixCoefficients, restrictedNullLine_sixMatrix_negative V hV hVG hmem⟩

theorem negativeRegionNullLine_c2_nullFrame :
    negativeRegionSpacetime.toC2.IsNullFrameAlong negativeRegionNullLine
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ :=
  restrictedNullLine_c2_nullFrame good isOpen_good subset_rfl nullCircleCoords_mem_good

theorem negativeRegionNullLine_conjugate_target_window :
    ∃ t ∈ Ioc (9:ℝ) (pulseLength+11),
      negativeRegionSpacetime.toC2.IsConjugateAlong negativeRegionNullLine univ 9 t :=
  restrictedNullLine_conjugate_target_window good isOpen_good subset_rfl nullCircleCoords_mem_good

theorem negativeRegionNullLine_sixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix (negativeRegionSpacetime.toC2.tidalA negativeRegionNullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ
        rotatingSixCoefficients) < 0 :=
  restrictedNullLine_sixMatrix_negative good isOpen_good subset_rfl nullCircleCoords_mem_good

/-- A single specified complete line carries every displayed analytic certificate. -/
theorem negativeRegion_nullLine_certificate :
    P07PlusSpec.IsCompleteNullLine negativeRegionSpacetime negativeRegionNullLine ∧
    MeasureTheory.Integrable (negativeRegionSpacetime.ricA negativeRegionNullLine) ∧
    (∫ s : ℝ, negativeRegionSpacetime.ricA negativeRegionNullLine s) < 0 ∧
    ∃ t ∈ Ioc (9:ℝ) (pulseLength+11),
      negativeRegionSpacetime.toC2.IsConjugateAlong negativeRegionNullLine univ 9 t :=
  ⟨negativeRegionNullLine_test, negativeRegionNullLine_ricA_integrable,
    negativeRegionNullLine_ricA_total_neg, negativeRegionNullLine_conjugate_target_window⟩

end SingularityLab.Geometry.RadialWarp.ControlledTube
