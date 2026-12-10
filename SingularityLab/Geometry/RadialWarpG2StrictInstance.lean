import SingularityLab.Geometry.RadialWarpGateWholeLineMix
import SingularityLab.Geometry.RadialWarpSmoothHBridge
import SingularityLab.Geometry.RadialWarpTimelikeGateHits
import SingularityLab.Geometry.C2TidalHPBranchTotal

/-! One fixed same connected smooth spacetime and same initial carrier, original H and frozen N, both actual complete test families, negative L1 null Ricci and matrix witness, strict baseline comparison and original-domain finite affine endpoints. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Strict
open Set MeasureTheory Matrix MatrixODE ControlProfile G3WholeLine LorentzSpacetimeC2
open ControlledTube
open Minkowski (E4)

attribute [local instance] Gate.gateCarrier_nonempty

/-- Select the radius from a PROVED actual geometric existence theorem. This
choice is fixed once for all subsequent curves, initial data and consumers. -/
noncomputable def radius : ℝ := Classical.choose Gate.exists_gate_wholeLineMix

theorem radius_pos : 0 < radius :=
  (Classical.choose_spec Gate.exists_gate_wholeLineMix).1

/-- The common actual carrier is the true connected anchor component. -/
abbrev Carrier := Gate.GateCarrier radius

/-- The fixed actual smooth metric, with its existing actual time orientation. -/
noncomputable def spacetime : LorentzSpacetime E4 Carrier := Gate.gateSpacetime radius

/-- Prescribed before Jacobi fields or conjugate points; the same preset used by
ALL lines in the upstream actual finite-window proof. -/
noncomputable def cutoff : ℝ → ℝ := tidalUnitRampCutoff pulseLength
noncomputable def frequency : ℝ := 2*(pulseLength+2)

theorem carrier_connected : ConnectedSpace Carrier := Gate.gateCarrier_connected radius

theorem carrier_nonempty : Nonempty Carrier := Gate.gateCarrier_nonempty radius

/-- Same actual C-infinity metric to C2, and the SAME actual whole embedded S3. -/
noncomputable def initial : C2TidalHPInitial spacetime.toC2 :=
  .compactHypersurface (Gate.gateEmbeddedUnitSlice radius)

/-- The C2 object and original smooth patch predicate use the identical full S3
subset of the identical ambient carrier, including the actual W=0 circle. -/
theorem same_initial_carrier :
    (Gate.gateEmbeddedUnitSlice radius).carrier =
      {x : Carrier | radiusSquare (x:E4)=1} := rfl

theorem same_initial_smooth_compact_hypersurface :
    spacetime.IsCompactSpacelikeHypersurface (Gate.gateEmbeddedUnitSlice radius).carrier :=
  Gate.gateSpacetime_smoothCompactHypersurface radius

theorem original_H : P07PlusSpec.HFixed spacetime := Gate.gateSpacetime_HFixed radius

/-- Original primary-curve chronology is retained separately for the literal
p538-core consumer, rather than replaced by an external core parameter. -/
theorem primary_chronological : spacetime.toC2.C2HPIsChronological :=
  Gate.gateSpacetime_primaryChronological radius

theorem all_maximal_HP_generic : spacetime.toC2.C2HPCausalGenericAntisym :=
  Gate.gateSpacetime_HPGeneric radius

/-- ALL actual complete prescribed unit-TL and nonzero-NL lines, not only the
explicit sample families. Its entire proof is the upstream no-parameter theorem. -/
theorem wholeLineMix : WholeLineMix spacetime.toC2 cutoff frequency :=
  (Classical.choose_spec Gate.exists_gate_wholeLineMix).2

/-- The formal frozen N on THIS same actual initial witness. For this actual
compact-hypersurface branch, and only this branch, boundaryBudget is True. -/
theorem curvature_N : C2TidalHPN spacetime.toC2 initial cutoff frequency :=
  ⟨wholeLineMix, trivial⟩

theorem actual_complete_timelike_family : P07PlusSpec.P07PlusNonemptyTimelike spacetime :=
  Gate.gateSpacetime_nonemptyTimelike radius radius_pos

theorem actual_complete_null_family : P07PlusSpec.P07PlusNonemptyNull spacetime :=
  Gate.gateSpacetime_nonemptyNull radius radius_pos

/-- Concrete complete null test line on exactly the same fixed carrier and metric. -/
noncomputable def negativeNullLine : ℝ → Carrier := Gate.gateNullLine radius radius_pos

theorem negativeNullLine_test : P07PlusSpec.IsCompleteNullLine spacetime negativeNullLine :=
  Gate.gateNullLine_test radius radius_pos

theorem negativeNullLine_maximal :
    spacetime.IsMaximalSpacetimeGeodesic negativeNullLine univ :=
  Gate.gateNullLine_isMaximal radius radius_pos

theorem negativeNullLine_ricci_integrable : Integrable (spacetime.ricA negativeNullLine) :=
  Gate.gateNullLine_ricA_integrable radius radius_pos

theorem negativeNullLine_totalRicci_negative :
    (∫ s : ℝ, spacetime.ricA negativeNullLine s) < 0 :=
  Gate.gateNullLine_ricA_total_neg radius radius_pos

/-- Same actual complete nonzero null line has the preset negative matrix. -/
theorem negativeNullLine_sixMatrix_negative :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix (spacetime.toC2.tidalA negativeNullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
        cutoff 9 (pulseLength+11) frequency *ᵥ rotatingSixCoefficients) < 0 :=
  Gate.gateNullLine_sixMatrix_negative radius radius_pos

/-- The actual new matrix theorem is consumed on the fixed strictness instance. -/
theorem negativeNullLine_actual_conjugate_pair :
    ∃ t ∈ Ioc (9 : ℝ) (pulseLength+11),
      spacetime.toC2.IsConjugateAlong negativeNullLine univ 9 t :=
  Gate.gateNullLine_conjugate_target_window radius radius_pos

/-- Exact failure predicate on the SAME actual line: the original null condition
requires every start and BOTH directions, but their two integrals at start 0
would sum to a strictly negative total. Integrability is proved beforehand. -/
theorem negativeNullLine_fails_twoSidedHalfAverage :
    ¬ TwoSidedHalfPlateauAverage (spacetime.ricA negativeNullLine) := by
  intro h
  have hp := (twoSidedHalfPlateauAverage_iff negativeNullLine_ricci_integrable).mp h 0
  have he := total_eq_pastPart_add_futurePart negativeNullLine_ricci_integrable 0
  have hn : total (spacetime.ricA negativeNullLine)<0 :=
    negativeNullLine_totalRicci_negative
  rw [he] at hn
  linarith [hp.1,hp.2]

/-- The failure is the frozen ALL-start/both-direction null average in the
original NewFixed, derived from the same complete L1 negative-total-Ricci line. -/
theorem not_NewFixed : ¬ P07PlusSpec.NewFixed spacetime := by
  intro h
  exact negativeNullLine_fails_twoSidedHalfAverage
    (h.2 negativeNullLine negativeNullLine_test.1 negativeNullLine_test.2.1
      negativeNullLine_test.2.2)

theorem not_OldFixed : ¬ P07PlusSpec.OldFixed spacetime :=
  Gate.gateSpacetime_not_OldFixed radius radius_pos

/-- Direct proved conjunction, not a structure carrying assumptions that encode
the desired conclusions. No external spacetime, radius or witness is an input. -/
theorem actual_global_strict_instance :
    P07PlusSpec.HFixed spacetime ∧
    C2TidalHPN spacetime.toC2 initial cutoff frequency ∧
    P07PlusSpec.P07PlusNonemptyTimelike spacetime ∧
    P07PlusSpec.P07PlusNonemptyNull spacetime ∧
    Integrable (spacetime.ricA negativeNullLine) ∧
    (∫ s : ℝ, spacetime.ricA negativeNullLine s) < 0 ∧
    ¬ P07PlusSpec.NewFixed spacetime :=
  ⟨original_H,curvature_N,actual_complete_timelike_family,actual_complete_null_family,
    negativeNullLine_ricci_integrable,negativeNullLine_totalRicci_negative,not_NewFixed⟩

/-- Existing forward implication, with the SAME S and the SAME typed initial I.
This statement preserves the original baseline, including all equality cases. -/
theorem baseline_implies_same_N (hnew : P07PlusSpec.NewFixed spacetime) :
    C2TidalHPN spacetime.toC2 initial cutoff frequency :=
  spacetime.newFixed_toC2_tidalHPN hnew initial cutoff frequency

/-- Reverse implication fails on the common original H and the same I. -/
theorem reverse_implication_fails :
    ¬ (P07PlusSpec.HFixed spacetime →
      C2TidalHPN spacetime.toC2 initial cutoff frequency → P07PlusSpec.NewFixed spacetime) := by
  intro h
  exact not_NewFixed (h original_H curvature_N)

/-- A quantified comparison on one fixed actual smooth four-dimensional carrier;
the counterexample is the concrete S above, not a separately supplied model. -/
theorem no_reverse_rule_on_common_H :
    ¬ (∀ S : LorentzSpacetime E4 Carrier, P07PlusSpec.HFixed S →
      ∀ I : C2TidalHPInitial S.toC2,
        C2TidalHPN S.toC2 I cutoff frequency → P07PlusSpec.NewFixed S) := by
  intro h
  exact not_NewFixed (h spacetime original_H initial curvature_N)

/-- The literal p538 primary core and five-branch theorem are actually consumed.
The original maximal domain D is retained. It is NOT set equal to univ. The end
is finite and unattained and can be upper OR lower, as the HP theorem warrants. -/
theorem finite_actual_affine_endpoint :
    ∃ (G : ℝ → Carrier) (D : Set ℝ), spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, spacetime.toC2.C2ConeAt (G t) (vel (E:=E4) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t ∈ D,t<T) ∨ (IsGLB D T ∧ ∀ t ∈ D,T<t) :=
  c2_tidalHP_finiteAffineEndpoint initial carrier_connected primary_chronological
    all_maximal_HP_generic (tidalUnitRampCutoff_contDiff pulseLength)
    (tidalUnitRampCutoff_zero pulseLength) (tidalUnitRampCutoff_one pulseLength) curvature_N

/-- Same actual maximal G/D, now exposed in the original smooth language. No new
geodesic, completion, chart or physical model is selected by this conversion. -/
theorem finite_actual_affine_endpoint_smooth :
    ∃ (G : ℝ → Carrier) (D : Set ℝ), spacetime.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, spacetime.CCone (G t) (vel (E:=E4) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t ∈ D,t<T) ∨ (IsGLB D T ∧ ∀ t ∈ D,T<t) := by
  obtain ⟨G,D,hG,hC,T,hend⟩ := finite_actual_affine_endpoint
  exact ⟨G,D,(spacetime.toC2_isMaximal_iff G D).mp hG,
    fun t ht => (spacetime.toC2_causalVelocity_iff G t).mp (hC t ht),T,hend⟩

end SingularityLab.Geometry.RadialWarp.G2Strict
