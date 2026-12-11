#!/usr/bin/env python3
"""Build a fresh private verification tree from frozen generated payload manifests."""
from pathlib import Path
import argparse,hashlib,json,shutil,sys
from audit_generator import audit_tail,CODEC
ROOT=Path(__file__).resolve().parents[3]
OUT=ROOT/'release/c2_fullproof_20261211';BASE=ROOT/'release/c2_confirm_context_20261211'
def load(p):return json.loads(Path(p).read_text())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,v):
 with Path(p).open('x') as f:json.dump(v,f,indent=2,ensure_ascii=False)
def rel(p):return str(p.relative_to(ROOT))
def put(root,module,text):
 p=root/(module.replace('.','/')+'.lean');p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:f.write(text)
 return p

def prepare(a):
 dest=OUT/('validation_'+a.tag);dest.mkdir(exist_ok=False)
 root=dest/'verified';root.mkdir();stubroot=dest/'statements';stubroot.mkdir()
 ds=load(a.definitions);ps=load(a.proofs);old=load(BASE/'PLATFORM_CONTEXT.json');types=load(OUT/'AUDIT_TYPE_MANIFEST.json')
 definitions=[]
 for b in old['bundles']:
  definitions.append({'module':'Definitions.Def_'+b['definition_name'],'source':ROOT/b['path'],'imports':b['imports']})
 for b in ds['bundles']:
  definitions.append({'module':b['platform_module'],'source':ROOT/b['path'],'imports':b['imports']})
 for name, row in types.items():
  path=ROOT/row['path'];assert sha(path)==row['sha256'], path
  assert load(path)['name']==name, ('Source expression row identity mismatch',name)
 modules={b['module'] for b in definitions};deftasks=[]
 for b in definitions:
  text=b['source'].read_text();p=put(root,b['module'],text);put(stubroot,b['module'],text)
  deftasks.append({'key':b['module'],'path':rel(p),'sha256':sha(p),'depends_on':[m for m in b['imports'] if m in modules]})
 mirrors=[];solutions=[];stubs=[];nodemodules={'Theorems.Thm_'+n['theorem_name'].replace('.','_') for n in ps['nodes']}
 files={f['path']:f for f in ps['code_files']}
 for node in ps['nodes']:
  slug=node['theorem_name'].replace('.','_');m='Theorems.Thm_'+slug
  source=ROOT/node['mirror_path'];name=node.get('source_declaration',node['source_name']);row=ROOT/types[name]['path']
  p=put(root,m,source.read_text()+audit_tail(row,node['theorem_name']));record=files[node['mirror_path']]
  mirrors.append({'key':m,'path':rel(p),'sha256':sha(p),'depends_on':[x for x in record['imports'] if x in nodemodules]})
  source=ROOT/node['solution_path'];name=node.get('source_declaration',node['source_name']);row=ROOT/types[name]['path']
  p=put(root,'Solutions.Sol_'+slug,source.read_text()+audit_tail(row,'solution'))
  solutions.append({'key':'Solutions.Sol_'+slug,'path':rel(p),'sha256':sha(p),'depends_on':[],'payload_path':rel(source),'payload_sha256':sha(source),'source_name':name})
  source=ROOT/node['stub_path'];p=put(stubroot,m,source.read_text()+audit_tail(row,node['theorem_name'],statement_stub=True));record=files[node['stub_path']]
  stubs.append({'key':m,'path':rel(p),'sha256':sha(p),'depends_on':[x for x in record['imports'] if x in nodemodules]})
 for phase,tree,tasks in [('definitions',root,deftasks),('mirrors',root,mirrors),('solutions',root,solutions),('statements',stubroot,stubs)]:
  save(dest/(phase+'.json'),{'phase':phase,'root':rel(tree),'tasks':tasks})
 wanted={r['name'] for r in load(BASE/'SOURCE_PROVIDED_CONSTANTS.json')['declarations']}
 for b in ds['bundles']:wanted.update(b['provided_constants'])
 assert wanted <= types.keys(), ('Provided constants absent from actual source export', sorted(wanted-types.keys()))
 # One isolated imported environment checks all actual def values / generated axioms.
 common=''.join('import '+m+'\n' for m in sorted(modules))+'''
import Lean
open Lean Meta
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
'''+CODEC+'''
run_meta do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`SingularityLab).isPrefixOf m then throwError "Original project leaked: {m}"
  let .ok doc := Json.parse (← IO.FS.readFile "release/c2_fullproof_20261211/ORIGINAL_FULL_EXPRESSIONS.json") | throwError "Bad original expressions"
  let .ok rows := doc.getArr? | throwError "Bad source rows"
  let wanted : Array String := WANTED
  let wantedSet := Std.HashSet.ofArray wanted
  let mut count : Nat := 0
  let mut values : Nat := 0
  for row in rows do
    let .ok text := row.getObjValAs? String "name" | throwError "Bad source name"
    unless wantedSet.contains text do continue
    let ci ← getConstInfo text.toName
    let .ok params := row.getObjValAs? (Array Json) "levelParams" | throwError "Bad levels"
    let oldParams ← params.toList.mapM fun p => do
      let .ok n := ReleaseExprCodec.nameFromJson? p | throwError "Bad level name"
      pure n
    unless oldParams.length == ci.levelParams.length do throwError "Universe count changed {text}"
    let levels := ci.levelParams.map Level.param
    let .ok tj := row.getObjVal? "typeExpr" | throwError "Bad type slot"
    let .ok ty := ReleaseExprCodec.exprFromJson? tj | throwError "Bad type expression"
    unless ← isDefEq (ty.instantiateLevelParams oldParams levels) ci.type do
      throwError "Definition source type changed: {text}"
    let .ok vj := row.getObjVal? "valueExpr" | throwError "Bad value slot"
    unless vj.isNull do
      let .defnInfo d := ci | throwError "Definition kind changed: {text}"
      let .ok val := ReleaseExprCodec.exprFromJson? vj | throwError "Bad source value"
      unless ← withTransparency .all (isDefEq (val.instantiateLevelParams oldParams levels) d.value) do
        throwError "Definition source value changed: {text}"
      values := values + 1
    count := count + 1
  unless count == wanted.size do throwError "Missing source type/value checks {count}/{wanted.size}"
  let mut total : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Definitions).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in (← collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Definition axiom forbidden: {n}: {ax}"
    total := total + 1
  logInfo m!"FULL DEFINITION GATE PASS: {count} exact types / {values} exact values / {total} actual module constants standard3"
'''.replace('WANTED',json.dumps(sorted(wanted),ensure_ascii=False).replace('[','#[',1))
 p=put(root,'AuditDefinitionValues',common)
 save(dest/'definition_values.json',{'phase':'definition_values','root':rel(root),'tasks':[{'key':'AuditDefinitionValues','path':rel(p),'sha256':sha(p),'depends_on':[]}]})
 save(dest/'STAGE_MANIFEST.json',{'definitions_manifest':str(a.definitions),'definitions_sha256':sha(a.definitions),'proofs_manifest':str(a.proofs),'proofs_sha256':sha(a.proofs),'counts':{'definitions':len(deftasks),'proof_nodes':len(mirrors),'solutions':len(solutions),'statements':len(stubs),'source_definition_constants':len(wanted)},'stage':rel(dest),'root':rel(root),'statement_root':rel(stubroot)})
 if a.reuse_stage:reuse_objects(dest,Path(a.reuse_stage))
 print('Fresh private staged files:',rel(dest),len(deftasks),'definitions',len(mirrors),'proof nodes')

def reuse_objects(dest, previous):
 previous=previous if previous.is_absolute() else ROOT/previous
 oldman=load(previous/'STAGE_MANIFEST.json');oldtag=previous.name.removeprefix('validation_');oldrun=ROOT/'logs'/oldtag
 assert (oldrun/'FINISHED').is_file(), 'Never reuse a running validator tree'
 assert load(oldrun/'definition_values/RESULTS.json')['pass']
 origin=previous
 while not (ROOT/'logs'/origin.name.removeprefix('validation_')/'definitions/RESULTS.json').is_file():
  lineage=load(origin/'CACHE_REUSE_MANIFEST.json');origin=ROOT/lineage['previous_stage']
 originrun=ROOT/'logs'/origin.name.removeprefix('validation_')
 assert load(originrun/'definitions/RESULTS.json')['pass']
 receipts=[]
 for phase in ('definitions','mirrors'):
  oldplan=previous/(phase+'_all.json') if (previous/(phase+'_all.json')).exists() else previous/(phase+'.json')
  oldtasks={r['key']:r for r in load(oldplan)['tasks']}
  newplan=load(dest/(phase+'.json'));newtasks={r['key']:r for r in newplan['tasks']}
  results_path=(originrun if phase=='definitions' else oldrun)/phase/'RESULTS.json'
  passed={r['key']:r for r in load(results_path)['results'] if r['exit_code']==0}
  if (previous/'CACHE_REUSE_MANIFEST.json').exists():
   for cached in load(previous/'CACHE_REUSE_MANIFEST.json')['receipts']:
    if cached['phase']==phase:
     assert cached['previous_worker']['exit_code']==0
     passed.setdefault(cached['key'],cached['previous_worker'])
  eligible=set()
  while True:
   additions={key for key,r in newtasks.items() if key not in eligible and key in oldtasks and key in passed
    and r['sha256']==oldtasks[key]['sha256'] and set(r.get('depends_on',[]))<=eligible
    and (ROOT/oldtasks[key]['path']).with_suffix('.olean').is_file()}
   if not additions:break
   eligible.update(additions)
  if phase=='definitions':assert eligible==set(newtasks), 'Definition cache must match the entire unchanged dependency DAG'
  for key in sorted(eligible):
   old=ROOT/oldtasks[key]['path'];new=ROOT/newtasks[key]['path']
   assert sha(old)==sha(new)==newtasks[key]['sha256']
   objects=[]
   for source in old.parent.glob(old.stem+'.olean*'):
    target=new.parent/source.name;assert not target.exists()
    shutil.copy2(source,target);assert sha(target)==sha(source)
    objects.append({'original':rel(source),'copied':rel(target),'sha256':sha(target)})
   assert objects
   receipts.append({'phase':phase,'key':key,'source':rel(new),'source_sha256':sha(new),
      'previous_task_plan':rel(oldplan),'previous_task_plan_sha256':sha(oldplan),
      'previous_worker':passed[key],'objects':objects})
  save(dest/(phase+'_all.json'),newplan)
  newplan['tasks']=[{**r,'depends_on':[d for d in r.get('depends_on',[]) if d not in eligible]}
                    for r in newplan['tasks'] if r['key'] not in eligible]
  # This is initial staging, before inputs_pre: no frozen run files are edited.
  (dest/(phase+'.json')).write_text(json.dumps(newplan,ensure_ascii=False,indent=2))
 save(dest/'CACHE_REUSE_MANIFEST.json',{'previous_stage':rel(previous),'previous_run_finished':True,
   'definition_compile_origin':rel(origin),'definition_compile_origin_result_sha256':sha(originrun/'definitions/RESULTS.json'),
   'previous_cache_manifest_sha256':sha(previous/'CACHE_REUSE_MANIFEST.json') if (previous/'CACHE_REUSE_MANIFEST.json').exists() else None,
   'previous_definition_value_gate_sha256':sha(oldrun/'definition_values/RESULTS.json'),
   'counts':{phase:sum(r['phase']==phase for r in receipts) for phase in ('definitions','mirrors')},
   'receipts':receipts,'physical_copies_only':True,'fresh_Lean_claimed_for_reused_files':False})
 print('Immutable own-cache reuse:',{phase:sum(r['phase']==phase for r in receipts) for phase in ('definitions','mirrors')})

def check_reuse(dest):
 data=load(dest/'CACHE_REUSE_MANIFEST.json')
 for row in data['receipts']:
  assert sha(ROOT/row['source'])==row['source_sha256']
  assert sha(ROOT/row['previous_task_plan'])==row['previous_task_plan_sha256']
  assert row['previous_worker']['exit_code']==0
  for obj in row['objects']:
   assert sha(ROOT/obj['copied'])==sha(ROOT/obj['original'])==obj['sha256']
 print('PASS physically copied unchanged own-validated source/object/dependency bindings',data['counts'])

def main():
 ap=argparse.ArgumentParser();ap.add_argument('command',choices=['prepare','copy-def-objects','snapshot','check-reuse']);ap.add_argument('--tag',required=True);ap.add_argument('--reuse-stage');ap.add_argument('--definitions',type=Path,default=OUT/'GENERATED_DEFINITION_MANIFEST.json');ap.add_argument('--proofs',type=Path,default=OUT/'GENERATED_PROOF_MANIFEST.json');a=ap.parse_args();dest=OUT/('validation_'+a.tag)
 if a.command=='prepare':prepare(a)
 elif a.command=='check-reuse':check_reuse(dest)
 elif a.command=='copy-def-objects':
  src=dest/'verified/Definitions';target=dest/'statements/Definitions';count=0
  for p in src.glob('*'):
   if p.suffix!='.lean':shutil.copy2(p,target/p.name);count+=1
  print('Copied',count,'newly verified definition objects into separate statement tree')
 else:
  files=set()
  for p in [a.definitions,a.proofs,OUT/'AUDIT_TYPE_MANIFEST.json',OUT/'ORIGINAL_FULL_EXPRESSIONS.json',dest/'STAGE_MANIFEST.json']:
   if p.is_file():files.add(p)
  for row in load(ROOT/'notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json')['files']:files.add(ROOT/row['path'])
  files.update((OUT/'scripts').glob('*.py'))
  for row in load(OUT/'AUDIT_TYPE_MANIFEST.json').values():files.add(ROOT/row['path'])
  files.update(p for p in dest.rglob('*.lean'))
  files.update(p for p in dest.glob('*.json'))
  for p in sorted(files):print(sha(p)+'  '+rel(p))
if __name__=='__main__':main()
