import SingularityLab

/-! Root-only actual TYPE+VALUE closure audit of the same-normal literature
HE length envelopes, intrinsic C1-to-AC estimates and same-maximal-domain
consumers. Every target belongs to the actual Gate metric.
The accepted module/private-name traversal and old-provider classifier remain
unchanged. This scoped audit is not final V. -/

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.HEEnvelopeDependencies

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
  [``RadialWarp.ControlledTube.Gate.heActualTimelikeLengthSet_le_clock,
   ``RadialWarp.ControlledTube.Gate.heImageEnvelopeLength_le_clock,
   ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heEnvelopeLength,
   ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heContinuous_SRay,
   ``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.rawAC,
   ``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.properTime_le_clock,
   ``RadialWarp.ControlledTube.Gate.heWithinC1ImageEnvelopeLength_le_clock,
   ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heWithinC1EnvelopeLength,
   ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heWithinC1Continuous_S_distance,
   ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heWithinC1_SRay,
   ``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_envelope,
   ``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_withinC1]

def newTargets : List Name := gateTargets

def newValueEdges : List (Name × Name) :=
  [(``RadialWarp.ControlledTube.Gate.heActualTimelikeLengthSet_le_clock, ``RadialWarp.ControlledTube.Gate.normalRay_gate_causal_length_bound),
   (``RadialWarp.ControlledTube.Gate.heImageEnvelopeLength_le_clock, ``RadialWarp.ControlledTube.Gate.heActualTimelikeLengthSet_le_clock),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heEnvelopeLength, ``RadialWarp.ControlledTube.Gate.heProperTime_le_envelope_of_timelikePiece),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heContinuous_SRay, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_noFutureEnd_of_same_extension),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heContinuous_SRay, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heContinuousEnvelope_S_distance),
   (``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.properTime_le_clock, ``RadialWarp.ControlledTube.Gate.gate_AC_causalOrZero_length_bound),
   (``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.properTime_le_clock, ``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.rawAC),
   (``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.properTime_le_clock, ``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.ae_causalOrZero),
   (``RadialWarp.ControlledTube.Gate.heWithinC1TimelikeLengthSet_le_clock, ``RadialWarp.ControlledTube.Gate.HEWithinC1TimelikePiece.properTime_le_clock),
   (``RadialWarp.ControlledTube.Gate.heWithinC1ImageEnvelopeLength_le_clock, ``RadialWarp.ControlledTube.Gate.heWithinC1TimelikeLengthSet_le_clock),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heWithinC1EnvelopeLength, ``RadialWarp.ControlledTube.Gate.heWithinC1ProperTime_le_envelope),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heWithinC1_SRay, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_noFutureEnd_of_same_extension),
   (``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heWithinC1_SRay, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_heWithinC1Continuous_S_distance),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_envelope, ``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_envelope, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heContinuous_SRay),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_withinC1, ``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_envelope),
   (``RadialWarp.G2Strict.LiteratureNormal.same_actual_maximal_normal_all_comparisons_he_withinC1, ``RadialWarp.ControlledTube.Gate.positiveNormalHalf_same_extension_heWithinC1_SRay)]

elab "#heenvelope_dependency_check" : command => do
  let env ← getEnv
  for r in newTargets do
    let some ci := env.find? r | throwError m!"HE-ENVELOPE-DEP missing target {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"HE-ENVELOPE-DEP no actual value {r}"
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless hits.isEmpty do throwError m!"HE-ENVELOPE-DEP forbidden {r}: {hits}"
    let modelHits := ds.toList.filter forbiddenG2Spacetime
    unless modelHits.isEmpty do throwError m!"HE-ENVELOPE-DEP wave substitution {r}: {modelHits}"
    if gateTargets.contains r then
      unless ds.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime do
        throwError m!"HE-ENVELOPE-DEP missing actual Gate spacetime {r}"
    logInfo m!"HE-ENVELOPE-DEP TARGET PASS {r}; projectTypeValue={own}; offPrefix={off}; directValue={v.getUsedConstantsAsSet.toList.length}; actualGate={ds.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime}; requiredGate={gateTargets.contains r}; forbidden=0; waveConstructors=0"
  for (r,b) in newValueEdges do
    let some ci := env.find? r | throwError m!"HE-ENVELOPE-DEP missing edge root {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"HE-ENVELOPE-DEP no edge value {r}"
    unless v.getUsedConstantsAsSet.contains b do
      throwError m!"HE-ENVELOPE-DEP actual VALUE edge absent {r} -> {b}"
    logInfo m!"HE-ENVELOPE-DEP VALUE PASS {r} -> {b}"
  logInfo m!"HE-ENVELOPE-DEP PASS {newTargets.length} targets / {newValueEdges.length} actual VALUE edges; scoped evidence, not final V"

end SingularityLabAudit.HEEnvelopeDependencies
#heenvelope_dependency_check
