import SingularityLab

/-! Root-only actual TYPE+VALUE closure audit of the same-normal literature
consumers and explicit smooth-QEI analytic proof chain. Six concrete Gate
and seven generic analytic targets, with twenty-two actual direct VALUE edges.
The accepted module/private-name traversal and old-provider classifier remain
unchanged. This scoped audit is not final V. -/

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.NormalLiteratureDependencies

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

def forbiddenG2SpacetimePrefixes : List Name :=
  [`SingularityLab.Geometry.PlaneWave.spacetime,
   `SingularityLab.Geometry.BrinkmannWave.spacetime,
   `SingularityLab.Geometry.BrinkmannWave.anisotropicSpacetime,
   `SingularityLab.Geometry.BrinkmannWave.rotatingPulseSpacetime,
   `SingularityLab.Geometry.BrinkmannWave.rotatingProfileSpacetime]

def forbiddenG2Spacetime (n : Name) : Bool :=
  forbiddenG2SpacetimePrefixes.any (fun p => p.isPrefixOf n)


def gateTargets : List Name :=
  [``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons,
   ``RadialWarp.G2Strict.LiteratureNormal.original_past_extension_FK44_trigger_impossible,
   ``RadialWarp.G2Strict.LiteratureNormal.same_maximal_actual_past_FK44_trigger_impossible,
   ``RadialWarp.G2Strict.LiteratureNormal.GS_fullScreen_exists_on_actual_maximal,
   ``RadialWarp.G2Strict.LiteratureNormal.not_FG51MaximalNormalNecessary,
   ``RadialWarp.G2Strict.LiteratureNormal.FK46_initial_square_bound_impossible]

def newTargets : List Name := gateTargets ++
  [``SingularityLab.FK20Beta.Smooth.original_smooth_qei_no_zero_mean_trigger,
   ``SingularityLab.FK20Beta.Smooth.original_smooth_qei_threshold_ge_sharp,
   ``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei,
   ``SingularityLab.FK20Beta.Smooth.density_jet_uniform_bound,
   ``SingularityLab.FK20Beta.Smooth.smoothProfile_jet_square_integral_limit,
   ``SingularityLab.FK20Scalar.boundary_J_ge_three_div_length,
   ``SingularityLab.LiteratureNormalScalar.prefix_tendsto_actualHalfImproperValue]

def newValueEdges : List (Name × Name) :=
  [(``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons, ``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_literature_failures),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_AC_locLip_distance),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons, ``RadialWarp.G2Strict.LiteratureNormal.not_FK44ActualPastTrigger),
   (``RadialWarp.G2Strict.LiteratureNormal.original_past_extension_FK44_trigger_impossible, ``RadialWarp.G2Strict.LiteratureNormal.genuine_past_extension_into_same_maximal_domain),
   (``RadialWarp.G2Strict.LiteratureNormal.original_past_extension_FK44_trigger_impossible, ``RadialWarp.G2Strict.LiteratureNormal.actual_Ricci_agrees_on_open_extension),
   (``RadialWarp.G2Strict.LiteratureNormal.original_past_extension_FK44_trigger_impossible, ``RadialWarp.G2Strict.LiteratureNormal.same_actual_past_FK44_with_original_line_constants),
   (``RadialWarp.G2Strict.LiteratureNormal.same_maximal_actual_past_FK44_trigger_impossible, ``RadialWarp.G2Strict.LiteratureNormal.actual_maximal_Ricci_continuousOn),
   (``RadialWarp.G2Strict.LiteratureNormal.same_maximal_actual_past_FK44_trigger_impossible, ``RadialWarp.G2Strict.LiteratureNormal.actualRadialMean_zero),
   (``RadialWarp.G2Strict.LiteratureNormal.same_maximal_actual_past_FK44_trigger_impossible, ``SingularityLab.FK20Beta.Smooth.original_smooth_qei_no_zero_mean_trigger),
   (``SingularityLab.FK20Beta.Smooth.original_smooth_qei_no_zero_mean_trigger, ``SingularityLab.FK20Beta.Smooth.original_smooth_qei_threshold_ge_sharp),
   (``SingularityLab.FK20Beta.Smooth.original_smooth_qei_threshold_ge_sharp, ``SingularityLab.FK20Beta.Smooth.bound_on_closed_parameters_of_interior),
   (``SingularityLab.FK20Beta.Smooth.original_smooth_qei_threshold_ge_sharp, ``SingularityLab.FK20Scalar.margin_le_sum_inf_image),
   (``SingularityLab.FK20Beta.Smooth.original_smooth_qei_threshold_ge_sharp, ``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei),
   (``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei, ``SingularityLab.FK20Beta.Smooth.smoothTrial_weighted_integral_limit),
   (``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei, ``SingularityLab.FK20Beta.Smooth.smoothTrial_jet_square_integral_limit),
   (``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei, ``SingularityLab.FK20Beta.Smooth.smoothTrial_square_integral_limit),
   (``SingularityLab.FK20Beta.Smooth.repaired_trial_qei_of_smooth_qei, ``SingularityLab.FK20Beta.Smooth.smoothTrial_tsupport_interior),
   (``SingularityLab.FK20Beta.Smooth.density_jet_uniform_bound, ``SingularityLab.FK20Beta.Smooth.leftModel_jet_bound),
   (``SingularityLab.FK20Beta.Smooth.density_jet_uniform_bound, ``SingularityLab.FK20Beta.Smooth.density_left_jet_rescale),
   (``SingularityLab.FK20Beta.Smooth.smoothProfile_jet_square_integral_limit, ``SingularityLab.FK20Beta.Smooth.smoothProfile_jet_uniform_bound),
   (``SingularityLab.FK20Beta.Smooth.smoothProfile_jet_square_integral_limit, ``SingularityLab.FK20Beta.Smooth.smoothProfile_jet_tendsto),
   (``SingularityLab.FK20Scalar.boundary_J_ge_three_div_length, ``SingularityLab.FK20Scalar.boundary_J_ge_three_div_length_of_FTC)]

elab "#normalliterature_dependency_check" : command => do
  let env ← getEnv
  for r in newTargets do
    let some ci := env.find? r | throwError m!"NORMAL-LITERATURE-DEP missing target {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"NORMAL-LITERATURE-DEP no actual value {r}"
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless hits.isEmpty do throwError m!"NORMAL-LITERATURE-DEP forbidden {r}: {hits}"
    let modelHits := ds.toList.filter forbiddenG2Spacetime
    unless modelHits.isEmpty do throwError m!"NORMAL-LITERATURE-DEP wave substitution {r}: {modelHits}"
    if gateTargets.contains r then
      unless ds.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime do
        throwError m!"NORMAL-LITERATURE-DEP missing actual Gate spacetime {r}"
    logInfo m!"NORMAL-LITERATURE-DEP TARGET PASS {r}; projectTypeValue={own}; offPrefix={off}; directValue={v.getUsedConstantsAsSet.toList.length}; actualGate={ds.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime}; requiredGate={gateTargets.contains r}; forbidden=0; waveConstructors=0"
  for (r,b) in newValueEdges do
    let some ci := env.find? r | throwError m!"NORMAL-LITERATURE-DEP missing edge root {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"NORMAL-LITERATURE-DEP no edge value {r}"
    unless v.getUsedConstantsAsSet.contains b do
      throwError m!"NORMAL-LITERATURE-DEP actual VALUE edge absent {r} -> {b}"
    logInfo m!"NORMAL-LITERATURE-DEP VALUE PASS {r} -> {b}"
  logInfo m!"NORMAL-LITERATURE-DEP PASS {newTargets.length} targets / {newValueEdges.length} actual VALUE edges; scoped evidence, not final V"

end SingularityLabAudit.NormalLiteratureDependencies
#normalliterature_dependency_check
