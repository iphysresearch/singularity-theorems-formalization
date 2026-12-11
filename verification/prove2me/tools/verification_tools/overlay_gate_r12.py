#!/usr/bin/env python3
"""Extend the unchanged full proof gate with two repaired solutions and a server-interface audit."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[3];OUT=ROOT/'release/c2_fullproof_20261211'
def load(p):return json.loads(p.read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
basepath=OUT/'FINAL_LOCAL_PUBLICATION_GATE_r11.json';base=load(basepath);assert base['allow_publication']
old=load(OUT/'GENERATED_PROOF_MANIFEST_r11.json');newpath=OUT/'GENERATED_PROOF_MANIFEST_r12.json';new=load(newpath)
oldby={n['theorem_name']:n for n in old['nodes']};newby={n['theorem_name']:n for n in new['nodes']};assert oldby.keys()==newby.keys()
changed=[]
for name,n in newby.items():
 o=oldby[name];assert n['problem']==o['problem'] and n['theorem_id']==o['theorem_id']
 assert sha(ROOT/n['stub_path'])==sha(ROOT/o['stub_path'])
 assert sha(ROOT/n['mirror_path'])==sha(ROOT/o['mirror_path'])
 assert sha(ROOT/n['solution_path'])==n['solution_sha256']
 if n['solution_sha256']!=o['solution_sha256']:changed.append(name)
assert sorted(changed)==sorted('SingularityLab.Geometry.LorentzSpacetimeC2.'+s for s in ('tidalA_eq_zero_null_avg','tidalA_eq_zero_timelike_avg'))
run=ROOT/'logs/c2_fullproof_server_interfaces_20261211_r1';assert (run/'FINISHED').exists() and (run/'VERDICT.txt').read_text()=='interface_fail=0\n'
integritypath=ROOT/'logs/c2_fullproof_server_interfaces_20261211_r1.integrity.json';assert load(integritypath)['pass']
interface=load(run/'server_interfaces/RESULTS.json');strict=load(run/'strict_changed/RESULTS.json');assert interface['pass'] and len(interface['results'])==92;assert strict['pass'] and len(strict['results'])==2
stage=OUT/'interface_validation_c2_fullproof_server_interfaces_20261211_r1';staged=load(stage/'INTERFACE_STAGE.json');assert staged['proof_manifest_sha256']==sha(newpath)
assert set(staged['changed_solutions'])==set(changed) and len(staged['pending_solutions'])==92
for phase,result,marker in [('server_interfaces',interface,'SERVER-INTERFACE SOLUTION TYPE PASS'),('strict_changed',strict,'KERNEL SOURCE-TYPE / STD3 PASS')]:
 tasks={r['key']:r for r in load(stage/(phase+'.json'))['tasks']}
 for r in result['results']:
  assert r['exit_code']==0 and sha(Path(r['argv'][-1]))==r['source_sha256']
  log=(ROOT/r['log']).read_text();assert marker in log and ': error' not in log
  task=tasks[r['key']];payload=ROOT/task['payload_path'];assert sha(payload)==task['payload_sha256'];assert Path(r['argv'][-1]).read_bytes().startswith(payload.read_bytes())
for obj in staged['objects']:assert sha(ROOT/obj['source'])==sha(ROOT/obj['target'])==obj['sha256']
lexpath=OUT/'PAYLOAD_LEXICAL_AUDIT_r12.json';lex=load(lexpath);assert lex['pass'] and not lex['findings'] and lex['proofs_manifest_sha256']==sha(newpath)
for r in lex['checks']:assert sha(ROOT/r['path'])==r['sha256']
trpath=OUT/'TRANSPORT_MANIFEST_r12.json';tr=load(trpath);oldtr=load(OUT/'TRANSPORT_MANIFEST_r11.json');assert tr['definitions']==oldtr['definitions']
for r in tr['theorems']:
 n=newby[r['problem']['theorem_name']];assert r['problem']=={k:v for k,v in n['problem'].items() if k!='kind'};assert r['solution'].encode()==(ROOT/n['solution_path']).read_bytes();assert r['solution_sha256']==n['solution_sha256']
assert len(tr['definitions'])==121 and len(tr['theorems'])==460
# Existing accepted submissions cannot be invalidated or silently replaced.
accepted=0
for n in new['nodes']:
 p=OUT/'remote'/('Theorems_Thm_'+n['theorem_name'].replace('.','_')+'.json');s=load(p)
 if s.get('proof_bytes_match'):
  assert n['theorem_name'] not in changed and s['returned_proof_sha256']==n['solution_sha256'];accepted+=1
assert accepted==368
receipt={**{k:v for k,v in base.items() if k!='checks'},'status':'complete-proof-gate-with-explicit-server-statement-interface-repair','manifest_sha256':sha(trpath),'allow_publication':True,
 'parent_gate_sha256':sha(basepath),'parent_gate':str(basepath.relative_to(ROOT)), 'single_fresh_run_claimed':False,
 'proof_manifest_sha256':sha(newpath),'unchanged_public_statements':460,'unchanged_existing_target_ids_and_hypotheses':9,'unchanged_prior_solutions':458,'changed_strict_std3_solutions':changed,
 'server_statement_interface_remaining_solutions_checked':92,'server_interface_axiom_scope':'Only imported platform statement stubs may contribute expected sorryAx; own complete payloads have no sorry; strict actual proof-bearing std3 checked independently',
 'already_platform_proved_exact_proofs_preserved':accepted,'new_proof_attempts_required_only_for':changed,
 'bound_repair_receipts':{str(p.relative_to(ROOT)):sha(p) for p in (newpath,trpath,lexpath,integritypath,stage/'INTERFACE_STAGE.json',run/'server_interfaces/RESULTS.json',run/'strict_changed/RESULTS.json',OUT/'SOLUTION_OWN_SIMP_REPAIR_RECEIPT_r12.json',OUT/'INDEPENDENT_R12_MINIMAL_REPAIR_DIFF.json')},
 'server_acceptance_of_repaired_solutions_not_yet_claimed':True}
with (OUT/'FINAL_LOCAL_PUBLICATION_GATE_r12.json').open('x') as f:json.dump(receipt,f,ensure_ascii=False,indent=2)
print('R12 GATE PASS:92 exact server-interface solutions; changed2 strict source-type/std3; existing368 proofs/460 statements/121Defs/9targets preserved')
