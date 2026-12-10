import SingularityLab.Geometry.RadialWarpGateComponent
import SingularityLab.Geometry.C2HP1970PrimaryCurves

/-! Actual same-spacetime connected restriction, compact embedded sphere, chronology, genericity and nonempty canonical null family; timelike gate controls are explicit. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Metric Filter Topology MeasureTheory Matrix MatrixODE ControlProfile
open Minkowski (E4 ev)

/-- Actual cosmic-time representatives of the already constructed unit timelike curve. -/
noncomputable def timelikeCosmicPoint (p t : ℝ) : E4 :=
  nullCirclePoint t (timelikeAngularClock collarWarp p t)

theorem fastTimelikeCoords_at_affineClock (p t : ℝ) :
    fastTimelikeCoords p
      (timelikeAffineClock collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper t) =
      timelikeCosmicPoint p t := by
  have ht : timelikeTime collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper
      (timelikeAffineClock collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper t) = t :=
    (timelikeAffineClock collarWarp p collarWarp_contDiff warpLower
      fastTimelikeWarpUpper).symm_apply_apply t
  simp only [fastTimelikeCoords, timelikeCircleCoords, timelikeAngle, ht, timelikeCosmicPoint]

theorem fastTimelikeCoords_eq_cosmic (p s : ℝ) :
    fastTimelikeCoords p s = timelikeCosmicPoint p (cosmicTime (fastTimelikeCoords p s)) := by
  change timelikeCircleCoords collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper s =
    nullCirclePoint
      (cosmicTime (timelikeCircleCoords collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper s))
      (timelikeAngularClock collarWarp p
        (cosmicTime (timelikeCircleCoords collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper s)))
  rw [timelikeCircleCoords_cosmicTime]
  rfl

theorem fastTimelikeCoords_zero (p : ℝ) : fastTimelikeCoords p 0 = anchor :=
  timelikeCircleCoords_zero collarWarp_contDiff warpLower fastTimelikeWarpUpper p

theorem continuous_fastTimelikeCoords (p : ℝ) : Continuous (fastTimelikeCoords p) :=
  continuous_iff_continuousAt.mpr fun s =>
    (timelikeCircleCoords_hasDerivAt collarWarp_contDiff warpLower fastTimelikeWarpUpper p s).continuousAt

/-- OPEN control: actual BOTH prescribed cosmic gate hits, no arbitrary fake points.
NO theorem here proves its eventual validity for large p. -/
def FastTimelikeGateControl (ε p : ℝ) : Prop :=
  dist (timelikeCosmicPoint p height) pointPlus < ε ∧
    dist (timelikeCosmicPoint p (-height)) pointMinus < ε

theorem fastTimelikeCoords_mem_carrierSet {ε p : ℝ} (hgate : FastTimelikeGateControl ε p)
    (s : ℝ) : fastTimelikeCoords p s ∈ carrierSet ε := by
  apply curve_image_subset_carrierSet_of_gate_hits ε
    (continuous_fastTimelikeCoords p) (fastTimelikeCoords_zero p)
    (fastTimelikeCoords_mem_good p)
  · intro r ht
    rw [fastTimelikeCoords_eq_cosmic p r, ht]
    exact hgate.1
  · intro r ht
    rw [fastTimelikeCoords_eq_cosmic p r, ht]
    exact hgate.2

noncomputable def gateMetric (ε : ℝ) : LorentzMetric E4 :=
  restrictedMetric (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)

abbrev GateCarrier (ε : ℝ) := OpenMetric.Carrier (gateMetric ε)

/-- Actual anchor point proves Nonempty BEFORE chart/spacetime elaboration. -/
theorem gateCarrier_nonempty (ε : ℝ) : Nonempty (GateCarrier ε) :=
  restrictedCarrier_nonempty (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (carrierSet_nonempty ε)

/-- The actual open subtype carrier is connected, proved from its anchor component. -/
theorem gateCarrier_connected (ε : ℝ) : ConnectedSpace (GateCarrier ε) := by
  change ConnectedSpace (carrierSet ε)
  exact Subtype.connectedSpace (isConnected_carrierSet ε)

attribute [local instance] gateCarrier_nonempty

-- Match the actual factory carrier syntactically; the witness is the proved anchor.
private theorem actualRestrictedGateNonempty (ε : ℝ) :
    Nonempty (OpenMetric.Carrier (restrictedMetric (carrierSet ε)
      (isOpen_carrierSet ε) (carrierSet_subset_good ε))) :=
  restrictedCarrier_nonempty (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (carrierSet_nonempty ε)
attribute [local instance] actualRestrictedGateNonempty

noncomputable def gateSpacetime (ε : ℝ) : LorentzSpacetime E4 (GateCarrier ε) :=
  restrictedSpacetime (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)

/-- Whole actual S³, including the W=0 circle, in the SAME new carrier. -/
noncomputable def gateEmbeddedUnitSlice (ε : ℝ) :
    (gateSpacetime ε).toC2.C2EmbeddedCompactSpacelikeHypersurface :=
  RestrictedSlice.embeddedUnitSlice (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (slice_subset_carrierSet ε)

theorem gateSpacetime_HPInitial (ε : ℝ) : (gateSpacetime ε).toC2.C2HP1970Initial :=
  Or.inr (Or.inr ⟨gateEmbeddedUnitSlice ε⟩)

theorem gateSpacetime_chronological (ε : ℝ) : (gateSpacetime ε).toC2.C2IsChronological :=
  restrictedSpacetime_c2_isChronological (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε)

theorem gateSpacetime_primaryChronological (ε : ℝ) :
    (gateSpacetime ε).toC2.C2HPIsChronological :=
  LorentzSpacetimeC2.c2_hpIsChronological_iff.mpr (gateSpacetime_chronological ε)

/-- ALL actual maximal causal geodesics, on their own actual maximal domains, have
original HP normalized antisymmetric curvature genericity; actual Good Ricci supplies it. -/
theorem gateSpacetime_HPGeneric (ε : ℝ) :
    (gateSpacetime ε).toC2.C2HPCausalGenericAntisym :=
  restrictedSpacetime_c2_hpCausalGenericAntisym (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε)

/-- The canonical null line actually survives on this SAME connected gated carrier. -/
noncomputable def gateNullLine (ε : ℝ) (hε : 0 < ε) : ℝ → GateCarrier ε :=
  restrictedNullLine (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (nullCoords_mem_carrierSet hε)

theorem gateNullLine_test (ε : ℝ) (hε : 0 < ε) :
    P07PlusSpec.IsCompleteNullLine (gateSpacetime ε) (gateNullLine ε hε) :=
  restrictedNullLine_test (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (nullCoords_mem_carrierSet hε)

theorem gateNullLine_isMaximal (ε : ℝ) (hε : 0 < ε) :
    (gateSpacetime ε).IsMaximalSpacetimeGeodesic (gateNullLine ε hε) univ :=
  restrictedNullLine_isMaximal (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (nullCoords_mem_carrierSet hε)

theorem gateSpacetime_nonemptyNull (ε : ℝ) (hε : 0 < ε) :
    P07PlusSpec.P07PlusNonemptyNull (gateSpacetime ε) :=
  ⟨gateNullLine ε hε, gateNullLine_test ε hε⟩

theorem gateNullLine_ricA_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable ((gateSpacetime ε).ricA (gateNullLine ε hε)) :=
  restrictedNullLine_ricA_integrable (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

theorem gateNullLine_ricA_total_neg (ε : ℝ) (hε : 0 < ε) :
    (∫ s : ℝ, (gateSpacetime ε).ricA (gateNullLine ε hε) s) < 0 :=
  restrictedNullLine_ricA_total_neg (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

theorem gateSpacetime_not_NewFixed (ε : ℝ) (hε : 0 < ε) :
    ¬ P07PlusSpec.NewFixed (gateSpacetime ε) :=
  restrictedSpacetime_not_NewFixed (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

theorem gateSpacetime_not_OldFixed (ε : ℝ) (hε : 0 < ε) :
    ¬ P07PlusSpec.OldFixed (gateSpacetime ε) :=
  restrictedSpacetime_not_OldFixed (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

/-- Same actual six-matrix path on the NEW carrier's actual Riemann and full frame. -/
theorem gateNullLine_sixMatrix_negative (ε : ℝ) (hε : 0 < ε) :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix ((gateSpacetime ε).toC2.tidalA (gateNullLine ε hε)
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ
        rotatingSixCoefficients) < 0 :=
  restrictedNullLine_sixMatrix_negative (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

/-- This invokes the actual criterion on the new S through the proved generic consumer. -/
theorem gateNullLine_conjugate_target_window (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioc (9 : ℝ) (pulseLength+11),
      (gateSpacetime ε).toC2.IsConjugateAlong (gateNullLine ε hε) univ 9 t :=
  restrictedNullLine_conjugate_target_window (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (nullCoords_mem_carrierSet hε)

/-- CONDITIONAL whole-line image transfer: the two actual gate-distance controls
must first be proved for this p on this SAME ε. No control is silently discharged. -/
noncomputable def gateTimelikeLine (ε p : ℝ) (hgate : FastTimelikeGateControl ε p) :
    ℝ → GateCarrier ε :=
  restrictedTimelikeCircleLine (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) p (fastTimelikeCoords_mem_carrierSet hgate)

theorem gateTimelikeLine_test (ε p : ℝ) (hgate : FastTimelikeGateControl ε p) :
    P07PlusSpec.IsCompleteTimelikeLine (gateSpacetime ε) (gateTimelikeLine ε p hgate) :=
  restrictedTimelikeCircleLine_test (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) p (fastTimelikeCoords_mem_carrierSet hgate)

theorem gateTimelikeLine_isMaximal (ε p : ℝ) (hgate : FastTimelikeGateControl ε p) :
    (gateSpacetime ε).IsMaximalSpacetimeGeodesic (gateTimelikeLine ε p hgate) univ :=
  restrictedTimelikeCircleLine_isMaximal (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) p (fastTimelikeCoords_mem_carrierSet hgate)

theorem gateSpacetime_nonemptyTimelike_of_control (ε p : ℝ)
    (hgate : FastTimelikeGateControl ε p) :
    P07PlusSpec.P07PlusNonemptyTimelike (gateSpacetime ε) :=
  ⟨gateTimelikeLine ε p hgate, gateTimelikeLine_test ε p hgate⟩

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
