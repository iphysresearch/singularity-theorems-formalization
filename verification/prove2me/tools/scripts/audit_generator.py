#!/usr/bin/env python3
"""Kernel gates; mathematical files are exact payload prefixes, audit tail is local."""
from pathlib import Path
import argparse,hashlib,json
ROOT=Path(__file__).resolve().parents[3]
OUT=ROOT/'release/c2_fullproof_20261211'
BASE=ROOT/'release/c2_confirm_context_20261211'
CODEC=(BASE/'ExprCodecSupport.txt').read_text()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def export_program(names, dest):
    literal=json.dumps(sorted(set(names)),ensure_ascii=False).replace('[','#[',1)
    return '''import SingularityLab
import Lean
open Lean Meta
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
'''+CODEC+'''
run_meta do
  let wanted : Array String := NAMES
  let selected := Std.HashSet.ofArray wanted
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, ci) in env.constants.toList do
    unless selected.contains n.toString do continue
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Original source has forbidden axiom: {n}: {a}"
    let val := match ci with
      | .defnInfo d => ReleaseExprCodec.exprToJson d.value
      | _ => Json.null
    rows := rows.push (Json.mkObj [
      ("name", toJson n.toString),
      ("nameExpr", ReleaseExprCodec.nameToJson n),
      ("type", toJson (← ppExpr ci.type).pretty),
      ("typeExpr", ReleaseExprCodec.exprToJson ci.type),
      ("valueExpr", val),
      ("levelParams", Json.arr (ci.levelParams.toArray.map ReleaseExprCodec.nameToJson)),
      ("axioms", toJson (axs.map (·.toString)))])
  unless rows.size == wanted.size do
    for n in wanted do
      unless rows.any (fun r => (r.getObjValAs? String "name").toOption == some n) do
        logError m!"Source constant missing: {n}"
    throwError "Export count {rows.size} differs from expected {wanted.size}"
  IO.FS.writeFile "DEST" (Json.arr rows).compress
  logInfo m!"SOURCE SEMANTIC EXPORT PASS: {rows.size} actual types and definition values; std3"
'''.replace('NAMES',literal).replace('DEST',str(dest.relative_to(ROOT)))

def audit_tail(row_path, actual_name, *, value=False, all_definitions=False, statement_stub=False):
    # Name is a source-inventory / generated manifest value, never arbitrary shell text.
    result = '\n\nopen Lean Meta\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n'+CODEC+'''
run_meta do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`SingularityLab).isPrefixOf m then
      throwError "Original project module leaked into platform proof: {m}"
  let .ok row := Json.parse (← IO.FS.readFile ROWFILE)
    | throwError "Cannot parse original semantic row"
  let .ok params := row.getObjValAs? (Array Json) "levelParams" | throwError "Missing levels"
  let oldParams ← params.toList.mapM fun j => do
    let .ok p := ReleaseExprCodec.nameFromJson? j | throwError "Bad level"
    pure p
  let actual := ACTUAL.toName
  let ci ← getConstInfo actual
  unless oldParams.length == ci.levelParams.length do
    throwError "Universe parameter count changed: {actual}"
  let .ok tj := row.getObjVal? "typeExpr" | throwError "Missing type"
  let .ok ty := ReleaseExprCodec.exprFromJson? tj | throwError "Bad source type"
  let ty := ty.instantiateLevelParams oldParams (ci.levelParams.map Level.param)
  unless ← isDefEq ty ci.type do
    throwError "Source/platform kernel type mismatch: {actual}\\nsource: {← ppExpr ty}\\nplatform: {← ppExpr ci.type}"
  let axs ← collectAxioms actual
  for a in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Platform proof uses forbidden axiom: {actual}: {a}"
  VALUE_CHECK
  ALL_DEFINITIONS
  logInfo m!"KERNEL SOURCE-TYPE / STD3 PASS: {actual}; axioms {axs}"
'''.replace('ROWFILE',json.dumps(str(row_path.relative_to(ROOT)))).replace('ACTUAL',json.dumps(actual_name)).replace('VALUE_CHECK',r'''
  let .ok vj := row.getObjVal? "valueExpr" | throwError "Missing value"
  unless vj.isNull do
    let .defnInfo d := ci | throwError "Definition kind changed"
    let .ok val := ReleaseExprCodec.exprFromJson? vj | throwError "Bad source value"
    let val := val.instantiateLevelParams oldParams (ci.levelParams.map Level.param)
    unless ← withTransparency .all (isDefEq val d.value) do
      throwError "Source/platform actual definition value mismatch: {actual}"
''' if value else '').replace('ALL_DEFINITIONS',r'''
  let mut total : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Definitions).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for a in (← collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Imported definition constant has forbidden axiom: {n}: {a}"
    total := total + 1
  logInfo m!"ALL DEFINITIONS STD3 PASS: {total} constants"
''' if all_definitions else '')
    if statement_stub:
        result = result.replace('[``propext, ``Classical.choice, ``Quot.sound]', '[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]').replace('KERNEL SOURCE-TYPE / STD3 PASS', 'KERNEL STATEMENT-TYPE PASS (expected stub placeholder only)')
    namespace = 'ReleaseExprCodec_A' + hashlib.sha256((str(row_path)+actual_name).encode()).hexdigest()[:20]
    return result.replace('ReleaseExprCodec', namespace)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('command',choices=['prepare-export','split-export']);ap.add_argument('--plan',default='ACTIVE_FULLPROOF_PLAN.json');ap.add_argument('--row-dir',default='audit_types');args=ap.parse_args()
    plan=json.loads((OUT/args.plan).read_text()); names={r['name'] for r in plan['reachableDeclarations'] if r['startLine']>0}
    names|={r['name'] for r in json.loads((BASE/'SOURCE_PROVIDED_CONSTANTS.json').read_text())['declarations']}
    if args.command=='prepare-export':
      d=OUT/'audits';d.mkdir(exist_ok=True)
      p=d/'ExportOriginalFull.lean';p.write_text(export_program(names,OUT/'ORIGINAL_FULL_EXPRESSIONS.json'))
      print(len(names),'source constant expressions scheduled for actual Lean export',p.relative_to(ROOT))
    else:
      rows=json.loads((OUT/'ORIGINAL_FULL_EXPRESSIONS.json').read_text());assert {r['name'] for r in rows}==names
      d=OUT/args.row_dir;d.mkdir(exist_ok=False);manifest={}
      for r in rows:
        p=d/(hashlib.sha256(r['name'].encode()).hexdigest()+'.json')
        with p.open('x') as f:f.write(json.dumps(r,ensure_ascii=False,separators=(',',':')))
        manifest[r['name']]={'path':str(p.relative_to(ROOT)),'sha256':sha(p)}
      with (OUT/'AUDIT_TYPE_MANIFEST.json').open('x') as f:json.dump(manifest,f,indent=2)
      print('Actual original semantic rows split:',len(rows))
if __name__=='__main__':main()
