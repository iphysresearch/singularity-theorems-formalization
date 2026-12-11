import SingularityLab

/-!
Actual proof-dependency audit, separate from the production theorem proofs.
No theorem, axiom or provider is introduced here; no production proof is changed.

Traversal is copied from audit/SG28Audit.lean:118-145: project membership is
decided by the ACTUAL DECLARING MODULE, including `_private` and off-prefix
constants; ConstantInfo.getUsedConstantsAsSet includes BOTH TYPE AND VALUE,
including theorem/opaque values. Mathlib/Lean constants are terminal frontier
nodes; every SingularityLab constant encountered is recursively expanded.
This checks proof dependencies, NOT absence of imports of historical modules.

Forbidden structures include all constructors, projections and recursors by
exact hierarchical name prefix. Module tests additionally catch private helper
names in the old provider/control modules. Legitimate abstract definitions in
C2HPComplete/C2HPGlobalBridge are explicitly allowed; neither generic Lorentz
form algebra nor the Minkowski coordinate type is prohibited.

Actual source correction to the requested regression guard: the OLD weak-data
refutation calls C2Q4CauchyProjectionData.false -> c2_cauchyDoubleMeet_false;
it does NOT call the independent universal-future refutation. Both actual
chains are checked separately, rather than asserting a nonexistent edge.

Command-boundary disclosure: while locating Lean's source API the author once
ran `lean --print-prefix` solely to print its toolchain directory. It performed
no compilation, verification, cache/source/environment mutation or validator
lease acquisition. ROOT was notified; all subsequent reads used fixed paths.
This draft has not been executed and does not constitute final V.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.HPPrimaryDependencies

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
def targets : List Name :=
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
def positiveClosureGuards : List (Name × List Name) :=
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
def directValueGuards : List (Name × Name) :=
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

elab "#c2_hp1970_primary_dependency_check" : command => do
  let env ← getEnv
  -- Existence/classifier controls: the forbidden list cannot silently miss a
  -- nonexistent or renamed historical declaration.
  for n in forbiddenStructPrefixes ++ forbiddenExact do
    unless (env.find? n).isSome do
      throwError m!"HP-PRIMARY-DEP FAIL: forbidden anchor missing: {n}"
    unless forbidden env n do
      throwError m!"HP-PRIMARY-DEP FAIL: forbidden anchor not classified: {n}"
  let legal : List Name := [``c2_not_future_and_neg_future, ``Minkowski.E4,
    ``C2CausalDisconnectionBy, ``C2NoCompactCausalDisconnection,
    ``C2SpacelikeHypersurfaceAt, ``C2CompactSpacelikeHypersurfaceLocal]
  for n in legal do
    unless (env.find? n).isSome do
      throwError m!"HP-PRIMARY-DEP FAIL: legal anchor missing: {n}"
    if forbidden env n then
      throwError m!"HP-PRIMARY-DEP FAIL: legal algebra/definition wrongly forbidden: {n}"
  -- These four compiler-generated certificates belong to the allowed pure
  -- spacelike predicate itself. Print their actual types/axioms and keep
  -- traversing their values; no obsolete core/provider projection is allowed.
  for n in [``C2SpacelikeHypersurfaceAt._proof_1,
      ``C2SpacelikeHypersurfaceAt._proof_2,
      ``C2SpacelikeHypersurfaceAt._proof_3,
      ``C2SpacelikeHypersurfaceAt._proof_4] do
    let some ci := env.find? n |
      throwError m!"HP-PRIMARY-DEP FAIL: expected abstract-definition certificate missing {n}"
    if forbidden env n then
      throwError m!"HP-PRIMARY-DEP FAIL: abstract-definition certificate wrongly classified {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"HP-PRIMARY-DEP-ABSTRACT-HELPER: {n} : {ty}; axioms={axs.toList}"
  logInfo m!"HP-PRIMARY-DEP-CLASSIFIER PASS: {forbiddenStructPrefixes.length} structure prefixes, {forbiddenExact.length} exact anchors; {legal.length} legal-algebra/abstract-definition controls"

  for r in targets do
    let some ci := env.find? r |
      throwError m!"HP-PRIMARY-DEP FAIL: target missing: {r}"
    unless sgProjConst env r do
      throwError m!"HP-PRIMARY-DEP FAIL: target not declared in project module: {r}"
    let some v := ci.value? (allowOpaque := true) |
      throwError m!"HP-PRIMARY-DEP FAIL: target has no actual value: {r}"
    let (ds, own, off) := sgDepsMod env r
    let hits := ds.toList.filter (forbidden env)
    unless hits.isEmpty do
      throwError m!"HP-PRIMARY-DEP FAIL: {r} reaches forbidden constants: {hits.map (fun n => (n, moduleOfConst env n))}"
    let priv := ds.toList.filter fun n => isPrivateName n && sgProjConst env n
    let mut guardCount : Nat := 0
    for (a, required) in positiveClosureGuards do
      if a == r then
        for b in required do
          unless ds.contains b do
            throwError m!"HP-PRIMARY-DEP FAIL: {r} misses actual positive closure guard {b}"
          guardCount := guardCount + 1
    logInfo m!"HP-PRIMARY-DEP TARGET PASS: {r}; declaringModule={moduleOfConst env r}; visited={ds.toList.length}; projectTypeValue={own}; private={priv.length}; offPrefix={off}; directType={ci.type.getUsedConstantsAsSet.toList.length}; directValue={v.getUsedConstantsAsSet.toList.length}; forbiddenHits=0; positiveClosureGuards={guardCount}"

  for (a, b) in directValueGuards do
    let some ci := env.find? a |
      throwError m!"HP-PRIMARY-DEP FAIL: direct-value guard root missing {a}"
    let some v := ci.value? (allowOpaque := true) |
      throwError m!"HP-PRIMARY-DEP FAIL: direct-value guard has no value {a}"
    unless v.getUsedConstantsAsSet.contains b do
      throwError m!"HP-PRIMARY-DEP FAIL: actual VALUE edge absent: {a} -> {b}"
    logInfo m!"HP-PRIMARY-DEP-VALUE PASS: {a} -> {b}"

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
      throwError m!"HP-PRIMARY-DEP FAIL: old regression positive forbidden-detection control {r}"
    for b in required do
      unless ds.contains b do
        throwError m!"HP-PRIMARY-DEP FAIL: actual regression chain missing: {r} -> {b}"
    logInfo m!"HP-PRIMARY-DEP-REGRESSION PASS: {r}; projectTypeValue={own}; offPrefix={off}; forbiddenDetected={hits.length}; actualRequired={required}"

  -- The same private positive control as SG28Audit, independently checking that
  -- declaring-module traversal genuinely goes beyond the namespace prefix.
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"HP-PRIMARY-DEP FAIL: private/off-prefix traversal positive control"
  logInfo m!"HP-PRIMARY-DEP-PRIVATE PASS: {rW}; moduleProject={ownW}; namePrefixProject={ownP}; private={priv.length}; offPrefix={offW}"
  logInfo m!"HP-PRIMARY-DEP PASS: {targets.length} advertised actual HP/B targets; forbiddenHits=0 in every transitive project TYPE+VALUE closure; {directValueGuards.length} actual VALUE edges PASS; genuine old-refutation and private/off-prefix controls PASS. Historical imports are allowed; no proof dependency on the prohibited false/provider/Cauchy/bowl-control constants. This is dependency evidence, not final V or a replacement for the separate axiom/kernel/source audit."

end SingularityLabAudit.HPPrimaryDependencies

#c2_hp1970_primary_dependency_check
