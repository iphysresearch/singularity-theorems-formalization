#!/usr/bin/env python3
"""Offline final wrapper regression checks; no API or credential reads."""
from pathlib import Path
from contextlib import nullcontext
import copy,hashlib,json,tempfile
import transport_resume_r5 as m
import readback_parallel_r2 as reader
core=m.core
base=Path(__file__).resolve().parents[1];vp=Path(__file__).resolve().parent
manifest=core.load(base/'TRANSPORT_MANIFEST_r11.json');row=next(r for r in manifest['theorems'] if r['problem']['theorem_name'].endswith('.zeroProps_of_tube'))
rawstate=core.load(base/'remote'/('Theorems_Thm_'+row['problem']['theorem_name'].replace('.','_')+'.json'))
actual=core.load(base/'zeroProps_server_dependency_readback/theorem.json')['response'];leaves=core.load(base/'zeroProps_server_dependency_readback/open-leaves.json')['response'];decomp=core.load(base/'zeroProps_server_dependency_readback/decompositions.json')['response'];verification=rawstate['verification'];sid=rawstate['submission_id'];tid=rawstate['theorem_id']
class Fake:
 def get(self,path):
  if path=='/theorems/'+tid:return copy.deepcopy(actual)
  if path.startswith('/verify?'):return copy.deepcopy(verification)
  if path=='/theorems/'+tid+'/open-leaves':return copy.deepcopy(leaves)
  if path=='/theorems/'+tid+'/decompositions':return copy.deepcopy(decomp)
  if path=='/submissions/'+sid+'/solution':return {'content':row['solution']}
  raise AssertionError('Unexpected GET '+path)
 def request(self,*args,**kw):raise AssertionError('Unexpected POST')
checks=[]
with tempfile.TemporaryDirectory() as tmp:
 tmp=Path(tmp);records=tmp/'remote';records.mkdir()
 t=m.ReceiptResumeTransportR5.__new__(m.ReceiptResumeTransportR5);t.records=records;t.current_run='mock-close';t.timeout=1;t.poll_seconds=0
 core.exclusive_json(t.state_path(row),rawstate)
 old=core.client;core.client=lambda:Fake()
 try:t.proof(row)
 finally:core.client=old
 state=core.load(t.state_path(row));assert state['verification']['status']=='SKETCH_ACCEPTED'
 t.manifest={'definitions':[],'theorems':[row]};t.tasks={'pub:'+row['key']:(row,[]),'proof:'+row['key']:(row,['pub:'+row['key']])}
 t.manifest_path=tmp/'manifest.json';t.gate_path=tmp/'gate.json';core.exclusive_json(t.manifest_path,t.manifest);core.exclusive_json(t.gate_path,{})
 t.publisher_lock=lambda:nullcontext();t.check_external=lambda:None
 def forbidden(*a,**kw):raise AssertionError('Cached proof replay or serial readback')
 t.publication=forbidden;t.proof=forbidden;t.readback=forbidden;t.current_run='mock-seeded'
 result=t.run(16)
 assert result['actual_submission_status_counts']=={'SKETCH_ACCEPTED':1}
 assert result['all_submission_statuses_accepted_claimed'] is False
 seed=core.load(records/'SEED_mock-seeded/SEED_RECEIPT.json')
 assert seed['cached_actual_submission_status_counts']=={'ACCEPTED':0,'SKETCH_ACCEPTED':1}
 assert 'cached_accepted_proofs' not in seed and seed['cached_successful_proofs']==1
 checks.append('New R5 override run executes all-seeded pool path; no replay/readback; real SKETCH_ACCEPTED counts retained')
 accepted=reader.preflight_receipts(t.manifest,records);assert accepted[0]['actual_submission_status']=='SKETCH_ACCEPTED'
 fresh=tmp/'fresh';fresh.mkdir();verified=reader.check_theorem(row,accepted[0],fresh,Fake)
 assert verified['actual_submission_status']=='SKETCH_ACCEPTED'
 assert any(k.endswith('.open-leaves.json') for k in verified['fresh_readbacks_sha256'])
 assert any(k.endswith('.decompositions.json') for k in verified['fresh_readbacks_sha256'])
 checks.append('Reader R2 preflight and fresh graph/proof readback pass; final result hashes both raw closure responses')
 # Exercise the newly copied run scheduler with an actual unseeded worker.
 new={'key':'Definitions.Def_MockR5','payload':{'definition_name':'MockR5'},'depends_on':[]}
 t.manifest={'definitions':[new],'theorems':[row]};t.tasks['def:'+new['key']]=(new,[]);t.current_run='mock-new-worker'
 calls=[]
 def publication(r,kind):calls.append((r['key'],kind));return {'key':r['key'],'kind':kind,'id':'mock-new'}
 t.publication=publication
 result=t.run(16)
 assert result['cached_task_count']==2 and result['new_task_count']==1 and calls==[(new['key'],'definition')]
 assert result['actual_submission_status_counts']=={'SKETCH_ACCEPTED':1}
 checks.append('New R5 override run executes unseeded worker via futures/wait and preserves cached2/new1 counts')
 # Strong negative checks on same actual API shapes.
 for label,which,edit in [('Open parent',0,lambda d:d.update(status='Open')),('Open leaf',2,lambda d:d.update(total=1,open_leaves=[{}])),('Missing total',2,lambda d:d.pop('total')),('Wrong root',2,lambda d:d.update(root_id='wrong'))]:
  vals=[copy.deepcopy(actual),copy.deepcopy(verification),copy.deepcopy(leaves),copy.deepcopy(decomp)];edit(vals[which])
  try:m.closure.validate_closed_sketch(tid,sid,*vals,core.REV,row['proof_depends_on'])
  except ValueError:pass
  else:raise AssertionError(label+' admitted')
  checks.append(label+' rejected')
 for label,edit in [('Deprecated decomposition',lambda d:d.update(deprecated_at='mock')),('Open child',lambda d:d['children'][-1].update(status='Open'))]:
  bad=copy.deepcopy(decomp);edit(next(d for d in bad['decompositions'] if d['submission_id']==sid))
  try:m.closure.validate_closed_sketch(tid,sid,actual,verification,leaves,bad,core.REV,row['proof_depends_on'])
  except ValueError:pass
  else:raise AssertionError(label+' admitted')
  checks.append(label+' rejected')
 try:m.closure.validate_closed_sketch(tid,sid,actual,verification,leaves,decomp,core.REV,row['proof_depends_on']+['Theorems.Thm_MissingFrozenDependency'])
 except ValueError:pass
 else:raise AssertionError('missing frozen dependency admitted')
 checks.append('Missing frozen dependency rejected')
report={'status':'offline-final-r5-actual-run-and-reader-r2-checks-passed','network_requests':0,'credential_reads':0,'lean_invocations':0,'source_math_gate_and_old_wrappers_changed':False,'checks':checks,
 'prior_semantic_checks_receipt':'CLOSED_SKETCH_R5_OFFLINE_CHECKS.json','official_doc_sha256':m.closure.DOC_SHA256,
 'current_files_sha256':{str(q):hashlib.sha256(q.read_bytes()).hexdigest() for q in [vp/'transport_resume_r5.py',vp/'sketch_closure_r5.py',vp/'readback_parallel_r2.py',Path(__file__)]},'actual_offline_seed_count_before_recovery':650,'actual_offline_seed_components':{'definitions':121,'published_theorems':348,'direct_accepted_proofs':181}}
with (vp/'CLOSED_SKETCH_R5_FINAL_OFFLINE_CHECKS.json').open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
