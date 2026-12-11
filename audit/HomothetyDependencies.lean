import SingularityLab

/-! Runtime TYPE+VALUE closure audit of the homothetic G2 family and the
same-G2 Borde package. Only the production root is imported. The traversal and
obsolete-provider/Cauchy/false-core classifier are copied unchanged from the
previous accepted dependency audit, including private and off-prefix names.
This command checks six concrete targets, their actual Gate model, ten direct
VALUE edges, and absence of old-endpoint transport in the new endpoint proof.
It does not claim to execute the previous audit's separate regression controls;
that original audit remains a separate final-V input. No production theorem is
defined here, and this scoped receipt is not the new final build/fresh V. -/

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.HomothetyDependencies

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


def newTargets : List Name :=
  [``RadialWarp.G2Homothety.family_strict_instance,
   ``RadialWarp.G2Homothety.finite_actual_affine_endpoint,
   ``RadialWarp.G2Homothety.negativeNullLine_actual_conjugate_pair,
   ``RadialWarp.G2Homothety.actual_complete_unit_timelike_family,
   ``RadialWarp.G2Homothety.parameter_eq_of_actual_initial_isometry_data,
   ``RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing]

def newValueEdges : List (Name × Name) :=
  [(``RadialWarp.G2Homothety.family_strict_instance, ``RadialWarp.G2Homothety.curvature_N),
   (``RadialWarp.G2Homothety.finite_actual_affine_endpoint, ``c2_tidalHP_finiteAffineEndpoint),
   (``RadialWarp.G2Homothety.negativeNullLine_actual_conjugate_pair, ``c2_null_pair_of_tidalSixMatrix_neg),
   (``RadialWarp.G2Homothety.wholeLineMix, ``LorentzSpacetime.homothety_square_WholeLineMix),
   (``RadialWarp.G2Homothety.original_H, ``LorentzSpacetime.homothety_HFixed_of_compact),
   (``RadialWarp.G2Homothety.parameter_eq_of_actual_initial_isometry_data,
      ``RadialWarp.G2Homothety.normal_unique_rawGraph),
   (``RadialWarp.G2Homothety.parameter_eq_of_actual_initial_isometry_data,
      ``RadialWarp.G2Homothety.normalRicci_exact),
   (``LorentzSpacetime.homothety_square_NegSixTimelike,
      ``G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two),
   (``LorentzSpacetime.homothety_square_WholeLineMix, ``LorentzSpacetime.homothety_square_NegSixTimelike),
   (``LorentzSpacetime.homothety_square_WholeLineMix, ``LorentzSpacetime.homothety_square_NegSixNull)]

elab "#homothety_dependency_check" : command => do
  let env ← getEnv
  for r in newTargets do
    let some ci := env.find? r | throwError m!"HOMOTHETY-DEP missing target {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"HOMOTHETY-DEP no actual value {r}"
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless hits.isEmpty do throwError m!"HOMOTHETY-DEP forbidden {r}: {hits}"
    let modelHits := ds.toList.filter forbiddenG2Spacetime
    unless modelHits.isEmpty do throwError m!"HOMOTHETY-DEP wave substitution {r}: {modelHits}"
    unless ds.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime do
      throwError m!"HOMOTHETY-DEP missing actual Gate spacetime {r}"
    if r == ``RadialWarp.G2Homothety.finite_actual_affine_endpoint then
      if ds.contains ``RadialWarp.G2Strict.finite_actual_affine_endpoint then
        throwError "HOMOTHETY-DEP substituted old endpoint transport"
    logInfo m!"HOMOTHETY-DEP TARGET PASS {r}; projectTypeValue={own}; offPrefix={off}; directValue={v.getUsedConstantsAsSet.toList.length}; actualGate=true; forbidden=0; waveConstructors=0"
  for (r,b) in newValueEdges do
    let some ci := env.find? r | throwError m!"HOMOTHETY-DEP missing edge root {r}"
    let some v := ci.value? (allowOpaque := true) | throwError m!"HOMOTHETY-DEP no edge value {r}"
    unless v.getUsedConstantsAsSet.contains b do
      throwError m!"HOMOTHETY-DEP actual VALUE edge absent {r} -> {b}"
    logInfo m!"HOMOTHETY-DEP VALUE PASS {r} -> {b}"
  logInfo m!"HOMOTHETY-DEP PASS {newTargets.length} targets / {newValueEdges.length} actual VALUE edges; scoped evidence, not final V"

end SingularityLabAudit.HomothetyDependencies
#homothety_dependency_check
