/- Release inventory: adapted from the Prove2Me declaration-graph extractor.
   Reads the compiled production root; never changes a mathematical declaration.
   Types include all binders. Spanless compiler auxiliaries stay in the graph.
-/
import SingularityLab
import Lean

open Lean
set_option pp.fullNames true
set_option maxRecDepth 4096

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let isProject (m : Name) := (`SingularityLab).isPrefixOf m
  let getModule (n : Name) : Option Name := do
    let idx ← env.getModuleIdxFor? n
    mods[idx.toNat]?
  let keep (n : Name) := !n.isInternal || (privateToUserName? n).isSome
  let mut output : Array String := #[]
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless keep n do continue
    let some m := getModule n | continue
    unless isProject m do continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let valueConstants := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants
      | _ => #[]
    let collect (seed : Array Name) : Std.HashSet Name := Id.run do
      let mut result : Std.HashSet Name := {}
      let mut visited : Std.HashSet Name := {}
      let mut work := seed.toList
      while h : work ≠ [] do
        let u := work.head h
        work := work.tail
        if u == n || visited.contains u then continue
        visited := visited.insert u
        let some um := getModule u | continue
        unless isProject um do continue
        if keep u then
          result := result.insert u
        else
          match env.find? u with
          | some c =>
            let more := c.type.getUsedConstants ++ (match c with
              | .thmInfo t => t.value.getUsedConstants
              | .defnInfo d => d.value.getUsedConstants
              | _ => #[])
            work := more.toList ++ work
          | none => pure ()
      return result
    let range ← findDeclarationRanges? n
    let (sl, el) := match range with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        bad := bad.push s!"{n}: {a}"
    let typ ← Lean.Meta.ppExpr ci.type
    let inst ← Lean.Meta.isInstance n
    let row := Json.mkObj [
      ("name", toJson n.toString), ("module", toJson m.toString),
      ("kind", toJson kind), ("isPrivate", toJson (privateToUserName? n).isSome),
      ("isInstance", toJson inst), ("userName", toJson ((privateToUserName? n).getD n).toString),
      ("startLine", toJson sl), ("endLine", toJson el),
      ("type", toJson typ.pretty), ("axioms", toJson (axs.map (·.toString))),
      ("typeDeps", toJson ((collect ci.type.getUsedConstants).toArray.map (·.toString))),
      ("valueDeps", toJson ((collect valueConstants).toArray.map (·.toString)))]
    output := output.push row.compress
  IO.FS.writeFile "notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl"
    (String.intercalate "\n" output.toList ++ "\n")
  let mut moduleRows : Array String := #[]
  for i in [:mods.size] do
    let m := mods[i]!
    if isProject m then
      let imports := env.header.moduleData[i]!.imports.map (·.module.toString)
      moduleRows := moduleRows.push (Json.mkObj [
        ("module", toJson m.toString), ("imports", toJson imports)]).compress
  IO.FS.writeFile "notes/SG_RELEASE_DRAFT_20261210/MODULE_IMPORTS.jsonl"
    (String.intercalate "\n" moduleRows.toList ++ "\n")
  unless bad.isEmpty do throwError "Nonstandard axiom closures: {bad}"
  logInfo m!"RELEASE INVENTORY PASS: {output.size} declarations, {moduleRows.size} modules, only standard axioms"
