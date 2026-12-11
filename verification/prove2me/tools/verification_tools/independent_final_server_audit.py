#!/usr/bin/env python3
"""Independent offline audit of a *finished* final server-reader directory.

No Lean, network, credentials, or publisher imports. It reads exact server
artifacts after FINAL_READBACK exists, and writes one exclusive report outside
both the reader directory and original publisher receipt tree.
"""
from pathlib import Path
from collections import Counter
import argparse,datetime as dt,hashlib,json
ROOT=Path(__file__).resolve().parents[3]
TASK=ROOT/'release/c2_fullproof_20261211'
REV='0df444a360eaa60ab8c11dca51a86af692955474'
def load(p):return json.loads(Path(p).read_text())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def abs_path(p):
 p=Path(p);return p if p.is_absolute() else ROOT/p
def unwrap(doc):
 if isinstance(doc,dict) and 'http_status' in doc:
  assert doc['http_status']==200
  return doc['response']
 return doc
def rows(doc,key):
 doc=unwrap(doc);return doc if isinstance(doc,list) else doc[key]
def select(doc,fields):return {k:doc.get(k) for k in fields}
def proposal_shape(x):
 return select(x,['id','name','description','env','visibility','goal_item_ids','item_order'])|{'items':[select(r,['id','kind','theorem_id','sort_order']) for r in x['items']]}
def proposal_milestones(x):return [select(r,['id','item_id','title','milestone_description','sort_order']) for r in rows(x,'milestones')]
def live_shape(x):
 return select(x,['id','name','description','created_at','mission_type','visibility','fields','creator'])|{'goals':[select(g,['theorem_id','theorem_name','theorem_title','formal_statement','natural_language_statement','deprecated_at']) for g in x['goals']]}
def live_milestones(x):
 return [select(r,['id','title','milestone_description','sort_order','created_by','created_at'])|{'theorem':select(r['theorem'],['id','theorem_name'])} for r in rows(x,'milestones')]

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--reader',required=True);ap.add_argument('--report',required=True);args=ap.parse_args()
 out=abs_path(args.reader).resolve();report=abs_path(args.report).resolve();records=TASK/'remote';baseline=TASK/'baseline'
 assert (out/'FINAL_READBACK.json').is_file(),'Do not read an unfinished final-reader batch'
 assert not report.is_relative_to(records),'Independent report must not change publisher or final-reader artifacts'
 errors=[]
 def need(c,m):
  if not c:errors.append(m)
 final=load(out/'FINAL_READBACK.json');manifest_path=TASK/'TRANSPORT_MANIFEST_r12.json';gate_path=TASK/'FINAL_LOCAL_PUBLICATION_GATE_r12.json';manifest=load(manifest_path);gate=load(gate_path)
 need(final['status']=='ALL_NINE_EXISTING_TARGETS_PROVED','final reader did not report success')
 need(final['manifest_sha256']==sha(manifest_path)==gate['manifest_sha256'],'r12 manifest binding differs')
 need(final['gate_sha256']==sha(gate_path) and gate['allow_publication'],'r12 publication gate binding differs')
 need(final['definitions']==121 and final['proved_theorems']==460,'final library coverage differs')
 need(final.get('publication_or_proof_posts')==0 and final.get('mission_writes')==0,'final reader unexpectedly wrote platform content')
 need(final.get('human_confirm_or_submit_executed') is False,'human-only action claimed')
 start=load(out/'AUDIT_STARTED.json');need(start['manifest_sha256']==sha(manifest_path) and start['gate_sha256']==sha(gate_path),'reader initial binding differs')
 before,after=load(out/'ORIGINAL_FILES_PRE.json'),load(out/'ORIGINAL_FILES_POST.json')
 need(before==after,'publisher receipt file hashes changed during final reader')
 for p,h in before.items():need(abs_path(p).is_file() and sha(abs_path(p))==h,'publisher original current bytes differ: '+p)
 actual_files={str(p):sha(p) for p in sorted(records.rglob('*')) if p.is_file() and not p.is_relative_to(out)}
 # The reader may use relative record paths; normalize both maps.
 need({str(abs_path(p).resolve()):h for p,h in actual_files.items()}=={str(abs_path(p).resolve()):h for p,h in before.items()},'publisher receipt file set changed after final reader')
 original=load(out/'ORIGINAL_ACCEPTED_RECEIPTS.json')['receipts'];preflight={r['key']:r for r in original};results={r['key']:r for r in final['all_results']}
 need(len(original)==len(preflight)==581,'original accepted library receipt coverage differs')
 expected={r['key'] for r in manifest['definitions']+manifest['theorems']};need(set(results)==set(preflight)==expected,'final readback item identities differ')
 checks=[];status_counts=Counter({"ACCEPTED":0,"SKETCH_ACCEPTED":0});closed_count=0
 for kind,entries in [('definition',manifest['definitions']),('proof',manifest['theorems'])]:
  for row in entries:
   key=row['key'];slug=key.replace('.','_');result=results[key];receipt=preflight[key];payload=row['payload'] if kind=='definition' else row['problem']
   actual=load(out/(slug+'.actual.json'));ident=actual['definition_id' if kind=='definition' else 'theorem_id']
   need(ident==receipt['id']==result['id'],key+': exact public ID differs')
   need(actual.get('visibility')=='public' and actual.get('mathlib_rev')==REV and not actual.get('flags'),key+': visibility/environment/flag differs')
   fields=(['definition_name','definition','definition_title'] if kind=='definition' else ['theorem_name','preamble','formal_statement','theorem_title'])+['source','natural_language_statement']
   for field in fields:need(actual.get(field)==payload[field],key+': exact public code/metadata differs '+field)
   need(set(actual.get('tags',[]))==set(payload['tags']),key+': metadata tags differ')
   if kind=='definition':
    need(result['kind']=='definition' and result['exact_code_and_metadata'],key+': definition success evidence missing')
    need(sha(out/(slug+'.actual.json'))==result['fresh_readback_sha256'],key+': raw definition response hash differs')
    checks.append({'key':key,'id':ident,'kind':kind,'raw_sha256':sha(out/(slug+'.actual.json'))});continue
   need(actual['status']==result['status']=='Proved',key+': current theorem is not Proved')
   if row['existing_id']:need(ident==row['existing_id'],key+': original target ID changed')
   v=unwrap(load(out/(slug+'.verification.json')));v=v.get('job',v);sid=receipt['submission_id']
   need(v.get('id')==sid==result['submission_id'] and v.get('theorem_id')==ident,key+': verification identity differs')
   status=v.get('status');need(status in ('ACCEPTED','SKETCH_ACCEPTED') and result['actual_submission_status']==status,key+': detailed successful status differs');status_counts[status]+=1
   returned=load(out/(slug+'.returned.json'))['content'];expected_code=row['solution'];need(returned==expected_code and (out/(slug+'.returned.lean')).read_bytes()==expected_code.encode(),key+': returned complete proof bytes differ')
   need(hashlib.sha256(returned.encode()).hexdigest()==row['solution_sha256']==result['solution_sha256'],key+': returned proof SHA differs')
   if status=='SKETCH_ACCEPTED':
    closed_count+=1;leaves=load(out/(slug+'.open-leaves.json'));decomps=load(out/(slug+'.decompositions.json'))['decompositions'];need(leaves.get('root_id')==ident and leaves.get('total')==0 and leaves.get('open_leaves')==[],key+': sketch graph is not closed')
    same=[d for d in decomps if d.get('submission_id')==sid];need(len(same)==1 and same[0].get('deprecated_at') is None,key+': no unique active same-submission reduction')
    children=[]
    if len(same)==1:
     for child in same[0]['children']:
      need(child.get('deprecated_at') is None and child.get('mathlib_rev')==REV,key+': inactive or wrong-environment child')
      if child.get('theorem_id'):
       need(child.get('status')=='Proved' and not child.get('definition_id'),key+': direct child theorem is unproved')
       children.append('Theorems.Thm_'+child['theorem_name'].replace('.','_'))
      else:need(bool(child.get('definition_id')),key+': unknown dependency child')
    wanted={d for d in row['proof_depends_on'] if d.startswith('Theorems.')};need(bool(children) and wanted<=set(children),key+': frozen proof dependencies absent from reduction')
    need(result.get('closed_sketch',{}).get('status')=='closed',key+': fresh closed-sketch testimony missing')
    need(slug+'.open-leaves.json' in result['fresh_readbacks_sha256'] and slug+'.decompositions.json' in result['fresh_readbacks_sha256'],key+': closure raw responses not hash-bound')
   for filename,h in result['fresh_readbacks_sha256'].items():need(sha(out/filename)==h,key+': raw server artifact hash differs '+filename)
   checks.append({'key':key,'id':ident,'kind':kind,'submission_id':sid,'actual_submission_status':status,'solution_sha256':row['solution_sha256'],'current_status':'Proved'})
 need(dict(status_counts)==final['actual_submission_status_counts'],'detailed fresh submission counts differ')
 roots={r['name']:r['id'] for r in load(TASK/'IMMUTABLE_BASELINE.json')['theorems']};target_checks=[]
 for row in manifest['theorems']:
  name=row['problem']['theorem_name']
  if name not in roots:continue
  ident=roots[name];actual=load(out/(row['key'].replace('.','_')+'.actual.json'));old=load(baseline/(ident+'.json'))
  need(actual['theorem_id']==ident and actual['status']=='Proved',name+': original target not Proved')
  for field in ['theorem_name','preamble','formal_statement']:need(actual[field]==old[field],name+': original statement or hypotheses changed')
  target_checks.append({'name':name,'id':ident,'status':actual['status']})
 need(len(target_checks)==9,'original target count differs')
 mission_checks=[]
 for label,items,goals,milestones in [('I',7,5,1),('II',17,2,7)]:
  p=load(out/('final_mission_'+label+'.json'));old=load(baseline/(label+'.json'));need(proposal_shape(p)==proposal_shape(old),label+': proposal structure changed');need(len(p['items'])==items and len(p['goal_item_ids'])==goals,label+': proposal item/goal counts differ')
  pm=load(out/('final_milestones_'+label+'.json'));need(proposal_milestones(pm)==proposal_milestones(load(baseline/(label+'_milestones.json'))),label+': proposal milestone structure changed');need(len(rows(pm,'milestones'))==milestones,label+': proposal milestone count differs')
  live=load(out/('final_live_'+label+'.json'));oldlive=load(baseline/(label+'_live_catalog_match.json'));need(live_shape(live)==live_shape(oldlive),label+': live mission static structure changed');need(len(live['goals'])==goals and all(g['status']=='Proved' for g in live['goals']),label+': live goals are not all Proved')
  lm=load(out/('final_live_milestones_'+label+'.json'));oldlm=load(baseline/(label+'_live_milestones.json'));need(live_milestones(lm)==live_milestones(oldlm),label+': live milestone static structure changed');need(len(rows(lm,'milestones'))==milestones and all(r['completed'] is True and r['theorem']['status']=='Proved' for r in rows(lm,'milestones')),label+': live milestones incomplete')
  mission_checks.append({'label':label,'live_id':live['id'],'proposal_items':items,'goals':goals,'milestones':milestones,'all_goals_and_milestones_proved':True,'static_structure_unchanged':True})
 for r in load(ROOT/'notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json')['files']:need(sha(ROOT/r['path'])==r['sha256'],'production source changed: '+r['path'])
 output={'status':'INDEPENDENT_FINAL_SERVER_ACCEPTANCE_PASS' if not errors else 'INDEPENDENT_FINAL_SERVER_ACCEPTANCE_FAILED','checked_at':dt.datetime.now(dt.timezone.utc).isoformat(),'all_nine_original_targets_proved':not errors,'definitions_checked':121,'proofs_checked':460,'actual_fresh_submission_status_counts':dict(status_counts),'strict_closed_sketch_count':closed_count,'source_proof_and_actual_response_exact':True,'both_proposal_and_live_mission_structures_unchanged':not errors,'publisher_receipt_pre_post_current_file_set_and_hash_match':not errors,'original_receipt_file_count':len(before),'single_local_fresh_run_claimed':False,'no_Lean_API_publisher_or_credentials_access':True,'reader_path':str(out.relative_to(ROOT)),'reader_final_receipt_sha256':sha(out/'FINAL_READBACK.json'),'transport_manifest_sha256':sha(manifest_path),'publication_gate_sha256':sha(gate_path),'reviewer_script_sha256':sha(Path(__file__)),'target_checks':target_checks,'mission_checks':mission_checks,'all_object_checks':checks,'failures':errors}
 with report.open('x') as f:json.dump(output,f,ensure_ascii=False,indent=2);f.write('\n')
 print(output['status'],'9roots,121defs,460proofs','status',dict(status_counts),'originalfiles',len(before),'errors',len(errors),'report',report)
 for e in errors[:20]:print(e)
 raise SystemExit(0 if not errors else 1)
if __name__=='__main__':main()
