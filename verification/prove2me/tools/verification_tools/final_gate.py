#!/usr/bin/env python3
"""Explicit multi-run complete-proof validation gate; no single-fresh claim."""
from pathlib import Path
import argparse,hashlib,json
ROOT=Path(__file__).resolve().parents[3];OUT=ROOT/'release/c2_fullproof_20261211';BASE=ROOT/'release/c2_confirm_context_20261211'
def load(p):return json.loads(Path(p).read_text())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def result(tag,phase):
 p=ROOT/'logs'/tag/phase/'RESULTS.json';d=load(p);return d,p

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--statements-tag',required=True);ap.add_argument('--proofs',required=True,type=Path);ap.add_argument('--transport',required=True,type=Path);ap.add_argument('--lexical',required=True,type=Path);ap.add_argument('--integrity',required=True,type=Path);ap.add_argument('--output',required=True,type=Path);a=ap.parse_args()
 for name in ('proofs','transport','lexical','integrity','output'):
  value=getattr(a,name);setattr(a,name,value if value.is_absolute() else ROOT/value)
 ps=load(a.proofs);ds=load(OUT/'GENERATED_DEFINITION_MANIFEST_r5.json');tr=load(a.transport);lex=load(a.lexical);integ=load(a.integrity)
 assert lex['pass'] and not lex['findings'] and lex['proofs_manifest_sha256']==sha(a.proofs)
 for checked in lex['checks']:assert sha(ROOT/checked['path'])==checked['sha256']
 assert lex['definitions_manifest_sha256']==sha(OUT/'GENERATED_DEFINITION_MANIFEST_r5.json')
 assert integ['pass'], 'Final exact-statement run must actually pass independent structural gate'
 source=load(ROOT/'notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json');assert len(source['files'])==820
 for row in source['files']:assert sha(ROOT/row['path'])==row['sha256'],row['path']
 v3='c2_fullproof_validation_20261211_r3';v4='c2_fullproof_validation_20261211_r4';v5='c2_fullproof_validation_20261211_r5'
 definitions,defpath=result(v3,'definitions');assert definitions['pass'] and len(definitions['results'])==166
 values,valpath=result(v5,'definition_values');assert values['pass'] and len(values['results'])==1
 value_log=(ROOT/values['results'][0]['log']).read_text();assert 'FULL DEFINITION GATE PASS: 1154 exact types / 644 exact values / 1894 actual module constants standard3' in value_log
 mirror_rows={}
 for tag in (v3,v4):
  d,_=result(tag,'mirrors')
  for r in d['results']:
   if r['exit_code']==0:mirror_rows[r['key']]=r
 solutions,solpath=result(v5,'solutions');assert solutions['pass'] and len(solutions['results'])==460
 statements,stmtpath=result(a.statements_tag,'statements');assert statements['pass'] and len(statements['results'])==460
 sd={r['key']:r for r in solutions['results']};td={r['key']:r for r in statements['results']};assert len(mirror_rows)==460
 source_exprs=load(OUT/'AUDIT_TYPE_MANIFEST.json');nodechecks=[]
 v5stage=OUT/('validation_'+v5);v6stage=OUT/('validation_'+a.statements_tag)
 # Verify exact mathematical payload prefixes of all files that the actual Lean commands audited.
 for n in ps['nodes']:
  slug=n['theorem_name'].replace('.','_');key='Theorems.Thm_'+slug;skey='Solutions.Sol_'+slug
  for kind,worker,payload_path,stagefile,marker in [
   ('mirror',mirror_rows[key],ROOT/n['mirror_path'],v5stage/'verified/Theorems'/('Thm_'+slug+'.lean'),'KERNEL SOURCE-TYPE / STD3 PASS:'),
   ('solution',sd[skey],ROOT/n['solution_path'],v5stage/'verified/Solutions'/('Sol_'+slug+'.lean'),'KERNEL SOURCE-TYPE / STD3 PASS:'),
   ('statement',td[key],ROOT/n['stub_path'],v6stage/'statements/Theorems'/('Thm_'+slug+'.lean'),'KERNEL STATEMENT-TYPE PASS')]:
   assert worker['exit_code']==0
   log=(ROOT/worker['log']).read_text();assert marker in log and ': error' not in log,(kind,key)
   payload=payload_path.read_bytes();assert stagefile.read_bytes().startswith(payload),(kind,key,'actual audited prefix changed')
   original_audited=Path(worker['argv'][-1]);assert sha(original_audited)==worker['source_sha256'],original_audited
   if kind=='solution':assert sha(payload_path)==n['solution_sha256']
  original=ROOT/source_exprs[n['source_declaration']]['path'];assert sha(original)==source_exprs[n['source_declaration']]['sha256']
  nodechecks.append({'theorem_name':n['theorem_name'],'source_declaration':n['source_declaration'],'is_existing_target':n['is_existing_target'],'exact_statement_type_checked':True,'actual_complete_solution_std3':True,'proof_bearing_mirror_std3':True,'solution_sha256':sha(ROOT/n['solution_path'])})
 # The immutable mathematical bodies of all old and new context bundles.
 old=load(BASE/'PLATFORM_CONTEXT.json')
 for b in old['bundles']+ds['bundles']:
  assert sha(ROOT/b['path'])==b['code_sha256']
  staged=v5stage/'verified/Definitions'/Path(b['path']).name;assert staged.read_bytes()==(ROOT/b['path']).read_bytes()
 # Exact nine target bytes and IDs. Support changes cannot alter the mission's statements.
 baseline=load(OUT/'IMMUTABLE_BASELINE.json');targetids={r['name']:r['id'] for r in baseline['theorems']}
 targets=[n for n in ps['nodes'] if n['is_existing_target']];assert len(targets)==9
 for n in targets:
  assert n['theorem_id']==targetids[n['theorem_name']]
  r=load(OUT/'baseline'/(n['theorem_id']+'.json'))
  for field in ('preamble','formal_statement'):assert n['problem'][field]==r[field]
 # Transport is exactly the checked definitions, statements, and solution bytes.
 assert len(tr['definitions'])==121 and len(tr['theorems'])==460
 db={b['definition_name']:b for b in ds['bundles']}
 assert {r['payload']['definition_name'] for r in tr['definitions']}==set(db)
 for row in tr['definitions']:
  payload=row['payload'];bundle=db[payload['definition_name']]
  assert row['key']==bundle['platform_module']
  assert payload['definition'].encode()==(ROOT/bundle['path']).read_bytes()
  assert payload['env']==ds['mathlibRev'] and payload['private'] is False
  for field in ('definition_name','definition_title','natural_language_statement','source','tags'):
   assert payload[field]==bundle['metadata'][field],(row['key'],field)
 byname={n['theorem_name']:n for n in ps['nodes']}
 for row in tr['theorems']:
  n=byname[row['problem']['theorem_name']];assert row['problem']=={k:v for k,v in n['problem'].items() if k!='kind'}
  assert row['solution'].encode()==(ROOT/n['solution_path']).read_bytes()
 lineage=load(OUT/'INDEPENDENT_V5_CACHE_AND_SOLUTIONS_LINEAGE.json')
 # The receipt is an independent multi-run evidence record; inspect its actual pass-bearing fields.
 assert not lineage['failures'] and lineage['input_pre_post_current_match']
 assert lineage['fresh_solutions']['pass'] and lineage['fresh_solutions']['actual_rc0_count']==460
 assert lineage['fresh_definition_gate']['pass'] and lineage['fresh_definition_gate']['types']==1154
 assert lineage['fresh_definition_gate']['definition_values']==644 and lineage['copied_object_count']==626
 report={'allow_publication':True,'manifest_sha256':sha(a.transport),'all_types_match':True,'proofs_standard_three_axioms_only':True,'solutions_sorry_free':True,'no_own_target_imports':True,'original_project_imports_absent':True,
  'status':'complete-proof-multirun-kernel-validation-passed','single_fresh_run_claimed':False,'definitions_source_types':1154,'definitions_source_values':644,'actual_definition_module_constants_std3':1894,
  'new_definition_bundles':121,'support_nodes':451,'existing_target_nodes':9,'complete_solutions_checked':460,'statements_checked':460,'proof_bearing_mirrors_checked':460,'original_production_sources_matching':820,
  'validation_runs':{'definitions_fresh':v3,'mirrors_originals':[v3,v4],'solutions_fresh':v5,'statements_fresh':a.statements_tag},
  'bound_receipts':{str(p.relative_to(ROOT)):sha(p) for p in (defpath,valpath,solpath,stmtpath,a.proofs,a.transport,a.lexical,a.integrity,OUT/'INDEPENDENT_V5_CACHE_AND_SOLUTIONS_LINEAGE.json')},
  'checks':nodechecks,'mission_structures_to_preserve':True,'server_acceptance_not_yet_claimed':True}
 with a.output.open('x') as f:json.dump(report,f,ensure_ascii=False,indent=2)
 print('PUBLICATION GATE PASS:121 new definitions,460 actual complete proofs/statement types,std3; nine immutable targets; explicit multi-run lineage')
if __name__=='__main__':main()
