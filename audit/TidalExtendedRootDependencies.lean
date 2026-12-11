-- Actual all-transitive root import metadata and Borde proof-body audit.
-- Intended path: audit/TidalExtendedRootDependencies.lean.
import SingularityLab

set_option autoImplicit false
set_option maxRecDepth 20000

open Lean Elab Command
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
open SingularityLab.Geometry.P07PlusSpec

namespace SingularityLabAudit.ExtendedRootDependencies

private def sortedNames (xs : Array Name) : Array Name :=
  xs.qsort (fun a b => a.toString < b.toString)

private def uniqueImports (data : ModuleData) : Array Name := Id.run do
  let mut names : NameSet := {}
  for imp in data.imports do names := names.insert imp.module
  return sortedNames names.toList.toArray

private def jsonNames (xs : Array Name) : Json := .arr (xs.map (fun n => .str n.toString))

private def moduleOfConst (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

private def projectConst (env : Environment) (n : Name) : Bool :=
  match moduleOfConst env n with
  | some m => (`SingularityLab).isPrefixOf m
  | none => (env.find? n).isSome

private def typeValueClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      seen := seen.insert name
      if projectConst env name then
        if let some ci := env.find? name then
          for dep in ci.getUsedConstantsAsSet.toList do
            unless seen.contains dep do todo := todo.push dep
  return seen

private def forbiddenPrefixes : List Name :=
  [``C2WeakPenroseData, ``C2WeakPenroseConclusion, ``C2Q4CauchyProjectionData,
   ``C2HPGlobalCore, ``C2HPGlobalCoreComplete, ``C2HPGlobalBridge, ``C2HPGlobalWitnessBridge]

private def forbiddenExact : List Name :=
  [``c2_legacy_universal_future_false, ``c2_legacy_weak_penrose_data_false,
   ``c2_weak_penrose_conditional, ``C2Q4CauchyProjectionData.false,
   ``c2_cauchyDoubleMeet_false, ``C2CauchySurface, ``C2CauchyProjectionObligation,
   ``C2Q3GlobalCausality, ``C2GlobalHyperbolic,
   ``C2OrientedControl.selected_future_trapped_point_nonempty,
   ``C2OrientedControl.bowl_focal_certificate]

private def forbiddenModule (env : Environment) (n : Name) : Bool :=
  match moduleOfConst env n with
  | none => false
  | some m =>
    if m == `SingularityLab.Geometry.C2HPGlobalCore then true
    else if m == `SingularityLab.Geometry.C2HPComplete then
      !([``C2SpacelikeHypersurfaceAt, ``C2CompactSpacelikeHypersurfaceLocal,
         ``C2HPTrappingDataComplete, ``C2SpacelikeHypersurfaceAt._proof_1,
         ``C2SpacelikeHypersurfaceAt._proof_2, ``C2SpacelikeHypersurfaceAt._proof_3,
         ``C2SpacelikeHypersurfaceAt._proof_4] : List Name).contains n
    else if m == `SingularityLab.Geometry.C2HPGlobalBridge then
      !([``C2CausalDisconnectionBy, ``C2NoCompactCausalDisconnection] : List Name).contains n
    else
      ([`SingularityLab.Geometry.C2HPWitnessBridge,
        `SingularityLab.Geometry.C2TrappedHPBridge,
        `SingularityLab.Geometry.C2Q4Q5Projection,
        `SingularityLab.Geometry.C2OrientedTrappedControl] : List Name).contains m

private def forbidden (env : Environment) (n : Name) : Bool :=
  forbiddenPrefixes.any (fun p => p.isPrefixOf n) ||
    forbiddenExact.contains n || forbiddenModule env n

private def waveConstructor (n : Name) : Bool :=
  ([`SingularityLab.Geometry.PlaneWave.spacetime,
    `SingularityLab.Geometry.BrinkmannWave.spacetime,
    `SingularityLab.Geometry.BrinkmannWave.anisotropicSpacetime,
    `SingularityLab.Geometry.BrinkmannWave.rotatingPulseSpacetime,
    `SingularityLab.Geometry.BrinkmannWave.rotatingProfileSpacetime] : List Name).any (fun p => p.isPrefixOf n)

private def bordeTargets : List (Name × Bool) :=
  [(``SingularityLab.Analysis.IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total, false),
   (``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing, true)]

private def bordeEdges : List (Name × Name) :=
  [(``SingularityLab.Analysis.IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total,
      ``SingularityLab.Analysis.IndependentEndRicci.independentIntegral_uniform_negative_gap),
   (``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_not_Borde1987RepeatedIntervals,
      ``SingularityLab.Analysis.IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total),
   (``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing,
      ``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_not_Borde1987RepeatedIntervals),
   (``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing,
      ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_sixMatrix_negative),
   (``SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing,
      ``SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine_actual_conjugate_pair)]

elab "#tidal_extended_root_dependencies" : command => do
  let env ← getEnv
  let root := `SingularityLab
  let loaded := env.header.moduleNames
  unless env.header.moduleData.size == loaded.size do
    throwError "TIDAL-EXT-IMPORT-DAG module/data size mismatch"
  unless env.header.modules.size == loaded.size do
    throwError "TIDAL-EXT-IMPORT-DAG effective module/data size mismatch"
  let mut loadedSet : NameSet := {}
  for name in loaded do
    if loadedSet.contains name then
      throwError m!"TIDAL-EXT-IMPORT-DAG duplicate loaded module {name}"
    loadedSet := loadedSet.insert name
  unless loadedSet.contains root do
    throwError "TIDAL-EXT-IMPORT-DAG actual root missing"
  -- Independent Lean traversal of the actual loaded .olean import graph.
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless reached.contains name do
      reached := reached.insert name
      let some idx := env.getModuleIdx? name |
        throwError m!"TIDAL-EXT-IMPORT-DAG dangling module {name}"
      for imp in env.header.moduleData[idx.toNat]!.imports do
        unless loadedSet.contains imp.module do
          throwError m!"TIDAL-EXT-IMPORT-DAG dangling edge {name} -> {imp.module}"
        unless reached.contains imp.module do pending := pending.push imp.module
  unless reached.toList.length == loaded.size do
    let missing := loaded.filter (fun name => !reached.contains name)
    throwError m!"TIDAL-EXT-IMPORT-DAG loaded modules outside root closure {missing}"
  -- Only the compiler's implicit Init and the explicit root are allowed here.
  let mut auditImportSet : NameSet := {}
  for imp in env.header.imports do
    unless imp.module == `Init || imp.module == root do
      throwError m!"TIDAL-EXT-IMPORT-DAG extra direct audit import {imp.module}"
    auditImportSet := auditImportSet.insert imp.module
  unless auditImportSet.contains root do
    throwError "TIDAL-EXT-IMPORT-DAG direct root import missing"
  let canonical := sortedNames loaded
  let mut edgeCount := 0
  for ordinal in [:canonical.size] do
    let name := canonical[ordinal]!
    let some idx := env.getModuleIdx? name |
      throwError m!"TIDAL-EXT-IMPORT-DAG missing module index {name}"
    let data := env.header.moduleData[idx.toNat]!
    let deps := uniqueImports data
    let path ← liftIO <| Lean.findOLean name
    let row := Json.mkObj [
      ("name", .str name.toString), ("ordinal", toJson ordinal),
      ("header_ordinal", toJson idx.toNat), ("direct_imports", jsonNames deps),
      ("raw_direct_import_count", toJson data.imports.size),
      ("olean_path", .str path.toString),
      ("has_data", .bool env.header.modules[idx.toNat]!.hasData)]
    logInfo m!"TIDAL-EXT-ROOT-MODULE {row.compress}"
    for dep in deps do
      let edge := Json.mkObj [("from", .str name.toString), ("to", .str dep.toString)]
      logInfo m!"TIDAL-EXT-ROOT-EDGE {edge.compress}"
      edgeCount := edgeCount + 1
  let summary := Json.mkObj [
    ("schema", .str "SG_TIDAL_EXT_ROOT_IMPORT_DAG_V1"), ("root", .str root.toString),
    ("module_count", toJson canonical.size), ("edge_count", toJson edgeCount),
    ("audit_direct_imports", jsonNames (sortedNames auditImportSet.toList.toArray))]
  logInfo m!"TIDAL-EXT-ROOT-SUMMARY {summary.compress}"
  -- New Borde proof-body guards supplement its original type/term consumer.
  for (name, needsGate) in bordeTargets do
    let some ci := env.find? name | throwError m!"TIDAL-EXT-BORDE missing target {name}"
    let some _ := ci.value? (allowOpaque := true) |
      throwError m!"TIDAL-EXT-BORDE target has no actual value {name}"
    let deps := typeValueClosure env name
    let bad := deps.toList.filter (forbidden env)
    unless bad.isEmpty do throwError m!"TIDAL-EXT-BORDE forbidden dependencies {name}: {bad}"
    let waves := deps.toList.filter waveConstructor
    unless waves.isEmpty do throwError m!"TIDAL-EXT-BORDE substituted wave {name}: {waves}"
    if needsGate then
      unless deps.contains ``RadialWarp.ControlledTube.Gate.gateSpacetime do
        throwError m!"TIDAL-EXT-BORDE missing actual Gate {name}"
    logInfo m!"TIDAL-EXT-BORDE-TARGET {name}"
  for (name, wanted) in bordeEdges do
    let some ci := env.find? name | throwError m!"TIDAL-EXT-BORDE missing edge root {name}"
    let some value := ci.value? (allowOpaque := true) |
      throwError m!"TIDAL-EXT-BORDE no actual edge value {name}"
    unless value.getUsedConstantsAsSet.contains wanted do
      throwError m!"TIDAL-EXT-BORDE direct VALUE edge missing {name} -> {wanted}"
    logInfo m!"TIDAL-EXT-BORDE-VALUE {name} -> {wanted}"
  logInfo "TIDAL-EXT-IMPORT-DAG PASS actual-root-closure; Borde=2targets/5VALUE; not final V"

end SingularityLabAudit.ExtendedRootDependencies
#tidal_extended_root_dependencies
