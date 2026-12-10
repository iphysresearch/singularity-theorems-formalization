import SingularityLab

/-!
Runtime proof-dependency audit of the new C2 tidal criteria, five geometric
branches and their time duals, literal HP primary causal core, same-spacetime
strict G2 instance and the original positive BounceWindow witness.

The only import is the production root. Declaring-module traversal expands
project TYPE and actual VALUE dependencies, including private/off-prefix names;
external Lean/Mathlib constants are terminal frontier nodes. Direct VALUE-edge
controls additionally reject mere appearances of engines in theorem types.
Historical obsolete-provider refutations and the private/off-prefix positive
control remain genuine regression controls. No production theorem is defined.

Concrete G2 closures must contain the actual Gate geometry and must not contain
PlaneWave/Brinkmann spacetime constructors. Their generic form algebra and the
Minkowski coordinate type remain allowed. G1's separate rotating-wave example
is intentionally outside this concrete-model exclusion.

Every PASS below is emitted only after its runtime checks have executed.
This audit is one input to the separate full build/fresh/axiom/integrity V gate.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.TidalFinalDependencies

/-- Actual declaring module, independent of the declaration's namespace. -/
def moduleOfConst (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Same project test as SG28Audit: private/off-prefix declarations are included. -/
def sgProjConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`SingularityLab).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => (env.find? n).isSome

/-- SG28's transitive type+value closure, with actual module membership. -/
def sgDepsMod (env : Environment) (root : Name) : NameSet × Nat × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut offPrefix := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if sgProjConst env n then
        if let some ci := env.find? n then
          own := own + 1
          unless (`SingularityLab).isPrefixOf n do offPrefix := offPrefix + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own, offPrefix)

/-- Deliberately inadequate name-prefix traversal, ONLY as a negative comparator
for the established private-constant positive control from SG28Audit. -/
def sgDepsPrefix (env : Environment) (root : Name) : NameSet × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if (`SingularityLab).isPrefixOf n then
        if let some ci := env.find? n then
          own := own + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own)

def forbiddenStructPrefixes : List Name :=
  [``C2WeakPenroseData,
   ``C2WeakPenroseConclusion,
   ``C2Q4CauchyProjectionData,
   ``C2HPGlobalCore,
   ``C2HPGlobalCoreComplete,
   ``C2HPGlobalBridge,
   ``C2HPGlobalWitnessBridge]

def forbiddenExact : List Name :=
  [``c2_legacy_universal_future_false,
   ``c2_legacy_weak_penrose_data_false,
   ``c2_weak_penrose_conditional,
   ``C2Q4CauchyProjectionData.false,
   ``c2_cauchyDoubleMeet_false,
   ``C2CauchySurface,
   ``C2CauchyProjectionObligation,
   ``C2Q3GlobalCausality,
   ``C2GlobalHyperbolic,
   ``C2OrientedControl.selected_future_trapped_point_nonempty,
   ``C2OrientedControl.bowl_focal_certificate]

/-- These modules contain the obsolete provider consumers, not the actual new
core. The two mixed modules retain ONLY their independently meaningful abstract
definitions. Generic causal-disconnection and spacelike predicates remain legal.
The bowl-control module is concrete Minkowski control geometry; this does NOT
ban Minkowski.E4 or generic Lorentz/Minkowski-form linear algebra. -/
def forbiddenByModule (env : Environment) (n : Name) : Bool :=
  match moduleOfConst env n with
  | none => false
  | some m =>
    if m == `SingularityLab.Geometry.C2HPGlobalCore then true
    else if m == `SingularityLab.Geometry.C2HPComplete then
      !([``C2SpacelikeHypersurfaceAt, ``C2CompactSpacelikeHypersurfaceLocal,
         ``C2HPTrappingDataComplete,
         ``C2SpacelikeHypersurfaceAt._proof_1,
         ``C2SpacelikeHypersurfaceAt._proof_2,
         ``C2SpacelikeHypersurfaceAt._proof_3,
         ``C2SpacelikeHypersurfaceAt._proof_4] : List Name).contains n
    else if m == `SingularityLab.Geometry.C2HPGlobalBridge then
      !([``C2CausalDisconnectionBy, ``C2NoCompactCausalDisconnection] : List Name).contains n
    else
      ([`SingularityLab.Geometry.C2HPWitnessBridge,
        `SingularityLab.Geometry.C2TrappedHPBridge,
        `SingularityLab.Geometry.C2Q4Q5Projection,
        `SingularityLab.Geometry.C2OrientedTrappedControl] : List Name).contains m

def forbidden (env : Environment) (n : Name) : Bool :=
  forbiddenStructPrefixes.any (fun p => p.isPrefixOf n) ||
    forbiddenExact.contains n || forbiddenByModule env n

/-- Every advertised target is itself checked, not just a shared ancestor. -/
def legacyTargets : List Name :=
  [``c2_hp1970_causalCore_primaryCurves,
   ``c2_hp1970_geometric_primaryCurves,
   ``c2_hp1970_closedTrappedSurface_primaryCurves,
   ``c2_hp1970_pastCone_primaryCurves,
   ``c2_hp1970_compactSpacelikeHypersurface_primaryCurves,
   ``c2_hp1970_pastTrappedSurface_primaryCurves,
   ``c2_hp1970_futureCone_primaryCurves,
   ``c2_hp_noCompactCausalDisconnection,
   ``c2_hp1970_ricci,
   ``c2_hp1970_causalCore,
   ``c2_noCompactCausalDisconnection_of_HP,
   ``BounceWindow.actual_goalWitness,
   ``BounceWindow.spacetime_goalPackage,
   ``BounceWindow.spacetime_incomplete_endpoint,
   ``p07Plus_old_to_new,
   ``p07Plus_goal_finite_endpoint]

/-- Concrete mathematical engines that must really occur in the combined
type+value closure. These guards prevent an empty/namespace-truncated traversal
from producing a vacuous forbidden-zero result. -/
def legacyPositiveClosureGuards : List (Name × List Name) :=
  [( ``c2_hp1970_causalCore_primaryCurves,
      [``c2_noCompactCausalDisconnection_of_HP,
       ``c2_twoSided_vertex_maximum_of_disconnection] ),
   ( ``c2_hp1970_geometric_primaryCurves,
      [``c2_noCompactCausalDisconnection_of_HP,
       ``c2_twoSided_vertex_maximum_of_disconnection,
       ``c2_exists_incomplete_end] ),
   ( ``c2_hp1970_ricci,
      [``c2_noCompactCausalDisconnection_of_HP,
       ``c2_twoSided_vertex_maximum_of_disconnection,
       ``c2_exists_incomplete_end] ),
   ( ``c2_noCompactCausalDisconnection_of_HP,
      [``c2_twoSided_vertex_maximum_of_disconnection] ),
   ( ``BounceWindow.actual_goalWitness,
      [``BounceWindow.spacetime_goalPackage,
       ``BounceWindow.spacetime_hFixed,
       ``BounceWindow.spacetime_newFixed,
       ``BounceWindow.completeTimelikeCircle_compensation] ),
   ( ``BounceWindow.spacetime_incomplete_endpoint,
      [``BounceWindow.spacetime_goalPackage,
       ``p07Plus_goal_finite_endpoint,
       ``LorentzSpacetime.exists_incomplete_end] ),
   ( ``p07Plus_goal_finite_endpoint,
      [``p07Plus_goal_incomplete,
       ``LorentzSpacetime.hawking_penrose_halfline,
       ``LorentzSpacetime.exists_incomplete_end] )]

/-- Stronger direct VALUE-edge controls: a mere appearance in a target's type
does not satisfy any of these. Real theorem/opaque bodies are read explicitly. -/
def legacyDirectValueGuards : List (Name × Name) :=
  [( ``c2_hp1970_causalCore_primaryCurves, ``c2_hp1970_causalCore ),
   ( ``c2_hp1970_geometric_primaryCurves, ``c2_hp1970_geometric_ricci ),
   ( ``c2_hp_noCompactCausalDisconnection, ``c2_noCompactCausalDisconnection_of_HP ),
   ( ``c2_noCompactCausalDisconnection_of_HP,
      ``c2_twoSided_vertex_maximum_of_disconnection ),
   ( ``BounceWindow.actual_goalWitness, ``BounceWindow.spacetime_goalPackage ),
   ( ``BounceWindow.spacetime_goalPackage, ``BounceWindow.spacetime_hFixed ),
   ( ``BounceWindow.spacetime_goalPackage, ``BounceWindow.spacetime_newFixed ),
   ( ``BounceWindow.spacetime_goalPackage,
      ``BounceWindow.completeTimelikeCircle_compensation ),
   ( ``BounceWindow.spacetime_incomplete_endpoint, ``p07Plus_goal_finite_endpoint ),
   ( ``p07Plus_goal_finite_endpoint, ``p07Plus_goal_incomplete ),
   ( ``p07Plus_goal_finite_endpoint, ``LorentzSpacetime.exists_incomplete_end ),
   ( ``p07Plus_old_to_new, ``LorentzSpacetime.RicciConvergence.timelikePlateauAverage ),
   ( ``p07Plus_old_to_new,
      ``LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage ),
   -- Actual OLD refutation bodies, not the nonexistent weak->universal edge.
   ( ``c2_legacy_weak_penrose_data_false, ``C2Q4CauchyProjectionData.false ),
   ( ``C2Q4CauchyProjectionData.false, ``c2_cauchyDoubleMeet_false ),
   ( ``c2_legacy_universal_future_false, ``c2_not_future_and_neg_future )]

/-- Every new advertised mathematical target is traversed separately. -/
def newTargets : List Name :=
  [``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg ,
   ``SingularityLab.Geometry.BrinkmannWave.rotatingPulse_axis_conjugate ,
   ``SingularityLab.Geometry.BrinkmannWave.rotatingPulse_axis_all_parallel_fixed_nonneg ,
   ``SingularityLab.Geometry.BrinkmannWave.rotatingPulse_not_causalGeneric ,
   ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete ,
   ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint ,
   ``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_tidalHPN ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.wholeLineMix ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.finite_actual_affine_endpoint ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_actual_conjugate_pair ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.baseline_implies_same_N]

def targets : List Name := legacyTargets ++ newTargets

/-- Actual matrix, ALL-Mix, initial-lift, reference-family, frame and affine paths. -/
def newPositiveClosureGuards : List (Name × List Name) :=
  [( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete,
      [``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore ,
       ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix ,
       ``SingularityLab.Geometry.G3WholeLine.negSixNull_pair ,
       ``SingularityLab.Geometry.G3WholeLine.negSixTimelike_pair ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_twoSided_vertex_maximum_of_disconnection] ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint,
      [``SingularityLab.Geometry.LorentzSpacetimeC2.c2_exists_incomplete_end ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore ,
       ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix ,
       ``SingularityLab.Geometry.G3WholeLine.negSixNull_pair ,
       ``SingularityLab.Geometry.G3WholeLine.negSixTimelike_pair ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_twoSided_vertex_maximum_of_disconnection] ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.wholeLineMix,
      [``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial.exists_actual_negative_screen_lift ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_common_window_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.reference_axis_joint_continuous ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_local_joint_flow ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_family_reference_margin ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.indexForm_continuousAt_of_reference_axis ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.compact_reference_uniform ,
       ``SingularityLab.Geometry.RadialWarp.GateEndpointIdentification.gate_complete_line_initial_state_in_neighborhood ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.exists_actual_parallel_pair ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_pack_matches_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.solution_eq_actual_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_tidalA_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.sixMatrix_congr_window ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_unit_timelike_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_null_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original ,
       ``SingularityLab.Geometry.G2FrameCompletion.six_matrix_normalized ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalSixMatrix_comp_affine_pos ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateSpacetime ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateMetric ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.carrierSet] ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance,
      [``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial.exists_actual_negative_screen_lift ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_common_window_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.reference_axis_joint_continuous ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_local_joint_flow ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_family_reference_margin ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.indexForm_continuousAt_of_reference_axis ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.compact_reference_uniform ,
       ``SingularityLab.Geometry.RadialWarp.GateEndpointIdentification.gate_complete_line_initial_state_in_neighborhood ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.exists_actual_parallel_pair ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_pack_matches_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.solution_eq_actual_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_tidalA_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.sixMatrix_congr_window ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_unit_timelike_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_null_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original ,
       ``SingularityLab.Geometry.G2FrameCompletion.six_matrix_normalized ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalSixMatrix_comp_affine_pos ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateSpacetime ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateMetric ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.carrierSet ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.original_H ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.curvature_N ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_complete_timelike_family ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_complete_null_family ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_ricci_integrable ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_totalRicci_negative ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.not_NewFixed] ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.finite_actual_affine_endpoint,
      [``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial.exists_actual_negative_screen_lift ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_common_window_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.reference_axis_joint_continuous ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_local_joint_flow ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_family_reference_margin ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.indexForm_continuousAt_of_reference_axis ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.compact_reference_uniform ,
       ``SingularityLab.Geometry.RadialWarp.GateEndpointIdentification.gate_complete_line_initial_state_in_neighborhood ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.exists_actual_parallel_pair ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_pack_matches_family ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.solution_eq_actual_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_tidalA_pack ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.sixMatrix_congr_window ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_unit_timelike_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.complete_null_preserving_two ,
       ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original ,
       ``SingularityLab.Geometry.G2FrameCompletion.six_matrix_normalized ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalSixMatrix_comp_affine_pos ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateSpacetime ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateMetric ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.carrierSet ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.initial ,
       ``SingularityLab.Geometry.RadialWarp.G2Strict.curvature_N ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_exists_incomplete_end ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore ,
       ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix ,
       ``SingularityLab.Geometry.G3WholeLine.negSixNull_pair ,
       ``SingularityLab.Geometry.G3WholeLine.negSixTimelike_pair ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_twoSided_vertex_maximum_of_disconnection] ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.baseline_implies_same_N,
      [``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_tidalHPN] ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_actual_conjugate_pair,
      [``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateNullLine_conjugate_target_window ,
       ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateSpacetime ,
       ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateMetric] ),
   ( ``SingularityLab.Geometry.BrinkmannWave.rotatingPulse_axis_conjugate,
      [``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg] )]

def positiveClosureGuards : List (Name × List Name) :=
  legacyPositiveClosureGuards ++ newPositiveClosureGuards

/-- Every edge is checked in theorem VALUE, not merely TYPE or source text. -/
def newDirectValueGuards : List (Name × Name) :=
  [( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_finiteTidalMatrix_neg ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_finiteTidalMatrix_neg ),
   ( ``SingularityLab.Geometry.G3WholeLine.negSixNull_pair, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ),
   ( ``SingularityLab.Geometry.G3WholeLine.negSixTimelike_pair, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg ),
   ( ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix, ``SingularityLab.Geometry.G3WholeLine.negSixNull_pair ),
   ( ``SingularityLab.Geometry.G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix, ``SingularityLab.Geometry.G3WholeLine.negSixTimelike_pair ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_exists_incomplete_end ),
   ( ``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_tidalHPN, ``SingularityLab.Geometry.G3WholeLine.newFixed_toC2_wholeLineMix ),
   ( ``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_tidalHPN, ``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_bothFutureNullPlateauBudgets ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.wholeLineMix, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix, ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_wholeLineMix, ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial.exists_actual_negative_screen_lift ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative, ``SingularityLab.Geometry.RadialWarp.GateEndpointIdentification.gate_complete_line_initial_state_in_neighborhood ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.exists_actual_parallel_pair ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.exists_gate_two_screen_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial.exists_actual_negative_screen_lift, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_common_window_family ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.reference_axis_joint_continuous ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.canonical_family_reference_margin ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.indexForm_continuousAt_of_reference_axis ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_canonical_stable_six_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.compact_reference_uniform ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.reference_axis_joint_continuous, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.exists_local_joint_flow ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_pack_matches_family ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_tidalA_pack ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_normalized_matrix_negative, ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.sixMatrix_congr_window ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow.actual_pack_matches_family, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented.solution_eq_actual_pack ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two, ``SingularityLab.Geometry.G2FrameCompletion.complete_unit_timelike_preserving_two ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two, ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two, ``SingularityLab.Geometry.G2FrameCompletion.complete_null_preserving_two ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.original_null_NegSix_of_normalized_two, ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.same_coefficients_negative_original, ``SingularityLab.Geometry.G2FrameCompletion.six_matrix_normalized ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.curvature_N, ``SingularityLab.Geometry.RadialWarp.G2Strict.wholeLineMix ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.finite_actual_affine_endpoint, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_finiteAffineEndpoint ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.finite_actual_affine_endpoint, ``SingularityLab.Geometry.RadialWarp.G2Strict.curvature_N ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.baseline_implies_same_N, ``SingularityLab.Geometry.LorentzSpacetime.newFixed_toC2_tidalHPN ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_actual_conjugate_pair, ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateNullLine_conjugate_target_window ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateNullLine_conjugate_target_window, ``SingularityLab.Geometry.RadialWarp.ControlledTube.restrictedNullLine_conjugate_target_window ),
   ( ``SingularityLab.Geometry.RadialWarp.ControlledTube.restrictedNullLine_conjugate_target_window, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ),
   ( ``SingularityLab.Geometry.BrinkmannWave.rotatingPulse_axis_conjugate, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete, ``SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_pastSurface_notComplete_of_mix_budget_primaryCurves ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete, ``SingularityLab.Geometry.LorentzSpacetimeC2.C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete, ``SingularityLab.Geometry.LorentzSpacetimeC2.C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau ),
   ( ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_notComplete, ``SingularityLab.Geometry.LorentzSpacetimeC2.c2_compactHyp_notComplete_mix_primaryCore ),
   ( ``SingularityLab.Geometry.G2FrameCompletion.six_matrix_normalized, ``SingularityLab.Geometry.LorentzSpacetimeC2.tidalSixMatrix_comp_affine_pos ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.original_H ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.curvature_N ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_complete_timelike_family ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_complete_null_family ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_ricci_integrable ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_totalRicci_negative ),
   ( ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance, ``SingularityLab.Geometry.RadialWarp.G2Strict.not_NewFixed )]

def directValueGuards : List (Name × Name) :=
  legacyDirectValueGuards ++ newDirectValueGuards

/-- Concrete G2 excludes spacetime constructors, not their generic form algebra. -/
def forbiddenG2SpacetimePrefixes : List Name :=
  [`SingularityLab.Geometry.PlaneWave.spacetime,
   `SingularityLab.Geometry.BrinkmannWave.spacetime,
   `SingularityLab.Geometry.BrinkmannWave.anisotropicSpacetime,
   `SingularityLab.Geometry.BrinkmannWave.rotatingPulseSpacetime,
   `SingularityLab.Geometry.BrinkmannWave.rotatingProfileSpacetime]

def forbiddenG2Spacetime (n : Name) : Bool :=
  forbiddenG2SpacetimePrefixes.any (fun p => p.isPrefixOf n)

def concreteG2Targets : List Name :=
  [``SingularityLab.Geometry.RadialWarp.G2Strict.wholeLineMix ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.actual_global_strict_instance ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.finite_actual_affine_endpoint ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_actual_conjugate_pair ,
   ``SingularityLab.Geometry.RadialWarp.G2Strict.baseline_implies_same_N]

elab "#tidal_final_dependency_check" : command => do
  let env ← getEnv
  -- Existence/classifier controls: the forbidden list cannot silently miss a
  -- nonexistent or renamed historical declaration.
  for n in forbiddenStructPrefixes ++ forbiddenExact do
    unless (env.find? n).isSome do
      throwError m!"TIDAL-FINAL-DEP FAIL: forbidden anchor missing: {n}"
    unless forbidden env n do
      throwError m!"TIDAL-FINAL-DEP FAIL: forbidden anchor not classified: {n}"
  let legal : List Name := [``c2_not_future_and_neg_future, ``Minkowski.E4,
    ``C2CausalDisconnectionBy, ``C2NoCompactCausalDisconnection,
    ``C2SpacelikeHypersurfaceAt, ``C2CompactSpacelikeHypersurfaceLocal]
  for n in legal do
    unless (env.find? n).isSome do
      throwError m!"TIDAL-FINAL-DEP FAIL: legal anchor missing: {n}"
    if forbidden env n then
      throwError m!"TIDAL-FINAL-DEP FAIL: legal algebra/definition wrongly forbidden: {n}"
  -- These four compiler-generated certificates belong to the allowed pure
  -- spacelike predicate itself. Print their actual types/axioms and keep
  -- traversing their values; no obsolete core/provider projection is allowed.
  for n in [``C2SpacelikeHypersurfaceAt._proof_1,
      ``C2SpacelikeHypersurfaceAt._proof_2,
      ``C2SpacelikeHypersurfaceAt._proof_3,
      ``C2SpacelikeHypersurfaceAt._proof_4] do
    let some ci := env.find? n |
      throwError m!"TIDAL-FINAL-DEP FAIL: expected abstract-definition certificate missing {n}"
    if forbidden env n then
      throwError m!"TIDAL-FINAL-DEP FAIL: abstract-definition certificate wrongly classified {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"TIDAL-FINAL-DEP-ABSTRACT-HELPER: {n} : {ty}; axioms={axs.toList}"
  logInfo m!"TIDAL-FINAL-DEP-CLASSIFIER PASS: {forbiddenStructPrefixes.length} structure prefixes, {forbiddenExact.length} exact anchors; {legal.length} legal-algebra/abstract-definition controls"

  -- Existence controls keep the concrete-model exclusion non-vacuous.
  for n in forbiddenG2SpacetimePrefixes do
    unless (env.find? n).isSome do
      throwError m!"TIDAL-FINAL-DEP FAIL: concrete G2 forbidden spacetime anchor missing: {n}"
    unless forbiddenG2Spacetime n do
      throwError m!"TIDAL-FINAL-DEP FAIL: concrete G2 forbidden spacetime anchor unclassified: {n}"
  if forbiddenG2Spacetime ``Minkowski.E4 then
    throwError "TIDAL-FINAL-DEP FAIL: actual coordinate type wrongly excluded"

  for r in targets do
    let some ci := env.find? r |
      throwError m!"TIDAL-FINAL-DEP FAIL: target missing: {r}"
    unless sgProjConst env r do
      throwError m!"TIDAL-FINAL-DEP FAIL: target not declared in project module: {r}"
    let some v := ci.value? (allowOpaque := true) |
      throwError m!"TIDAL-FINAL-DEP FAIL: target has no actual value: {r}"
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless hits.isEmpty do
      throwError m!"TIDAL-FINAL-DEP FAIL: {r} reaches forbidden constants: {hits.map (fun n => (n, moduleOfConst env n))}"
    if concreteG2Targets.contains r then
      let modelHits := ds.toList.filter forbiddenG2Spacetime
      unless modelHits.isEmpty do
        throwError m!"TIDAL-FINAL-DEP FAIL: concrete G2 {r} substitutes wave spacetime constructors: {modelHits}"
      unless ds.contains ``SingularityLab.Geometry.RadialWarp.ControlledTube.Gate.gateSpacetime do
        throwError m!"TIDAL-FINAL-DEP FAIL: concrete G2 {r} misses its actual Gate spacetime"
      logInfo m!"TIDAL-FINAL-DEP-G2-MODEL PASS: {r}; actualGateSpacetime=true; waveSpacetimeHits=0"
    let priv := ds.toList.filter fun n => isPrivateName n && sgProjConst env n
    let mut guardCount : Nat := 0
    for (a, required) in positiveClosureGuards do
      if a == r then
        for b in required do
          unless ds.contains b do
            throwError m!"TIDAL-FINAL-DEP FAIL: {r} misses actual positive closure guard {b}"
          guardCount := guardCount + 1
    logInfo m!"TIDAL-FINAL-DEP TARGET PASS: {r}; declaringModule={moduleOfConst env r}; visited={ds.toList.length}; projectTypeValue={own}; private={priv.length}; offPrefix={off}; directType={ci.type.getUsedConstantsAsSet.toList.length}; directValue={v.getUsedConstantsAsSet.toList.length}; forbiddenHits=0; positiveClosureGuards={guardCount}"

  for (a, b) in directValueGuards do
    let some ci := env.find? a |
      throwError m!"TIDAL-FINAL-DEP FAIL: direct-value guard root missing {a}"
    let some v := ci.value? (allowOpaque := true) |
      throwError m!"TIDAL-FINAL-DEP FAIL: direct-value guard has no value {a}"
    unless v.getUsedConstantsAsSet.contains b do
      throwError m!"TIDAL-FINAL-DEP FAIL: actual VALUE edge absent: {a} -> {b}"
    logInfo m!"TIDAL-FINAL-DEP-VALUE PASS: {a} -> {b}"

  -- These deliberately forbidden roots must be DETECTED in their own genuine
  -- old proof closures. They are NOT advertised mathematical targets above.
  let regressionGuards : List (Name × List Name) :=
    [( ``c2_legacy_weak_penrose_data_false,
       [``C2Q4CauchyProjectionData.false, ``c2_cauchyDoubleMeet_false] ),
     ( ``c2_legacy_universal_future_false,
       [``c2_not_future_and_neg_future] )]
  for (r, required) in regressionGuards do
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless !hits.isEmpty && hits.contains r do
      throwError m!"TIDAL-FINAL-DEP FAIL: old regression positive forbidden-detection control {r}"
    for b in required do
      unless ds.contains b do
        throwError m!"TIDAL-FINAL-DEP FAIL: actual regression chain missing: {r} -> {b}"
    logInfo m!"TIDAL-FINAL-DEP-REGRESSION PASS: {r}; projectTypeValue={own}; offPrefix={off}; forbiddenDetected={hits.length}; actualRequired={required}"

  -- The same private positive control as SG28Audit, independently checking that
  -- declaring-module traversal genuinely goes beyond the namespace prefix.
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"TIDAL-FINAL-DEP FAIL: private/off-prefix traversal positive control"
  logInfo m!"TIDAL-FINAL-DEP-PRIVATE PASS: {rW}; moduleProject={ownW}; namePrefixProject={ownP}; private={priv.length}; offPrefix={offW}"
  logInfo m!"TIDAL-FINAL-DEP PASS: {targets.length} advertised actual primary/G1/G2/G3/B targets; forbiddenHits=0 in every transitive project TYPE+VALUE closure; {directValueGuards.length} actual VALUE edges PASS; genuine old-refutation and private/off-prefix controls PASS. Historical imports are allowed; no proof dependency on the prohibited false/provider/Cauchy/bowl-control constants. Concrete G2 model-constructor controls also passed. This is dependency evidence, not final V or a replacement for the separate axiom/kernel/source audit."

end SingularityLabAudit.TidalFinalDependencies

#tidal_final_dependency_check
