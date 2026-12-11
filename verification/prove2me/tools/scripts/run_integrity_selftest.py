#!/usr/bin/env python3
"""MOCK-ONLY structural checker tests. No Lean or external process is invoked.

The fixture explicitly contains non-Lean .txt input and a labelled dummy
artifact. Its invented process IDs/times are test data, never validation proof.
"""
from pathlib import Path
import copy,datetime as dt,hashlib,json,time,uuid
from run_integrity import inspect,ROOT,TASK,sha

def dump(p,x):p.write_text(json.dumps(x,indent=2))
def main():
 base=TASK/'tooling_selftest'/('run_integrity_'+uuid.uuid4().hex);base.mkdir(parents=True)
 run=base/'MOCK_ONLY_RUN';run.mkdir();tree=base/'MOCK_ONLY_TREE';tree.mkdir()
 source=tree/'MOCK_SOURCE.txt';source.write_text('MOCK ONLY: this text is never passed to Lean.\n')
 artifact=source.with_suffix('.olean');artifact.write_text('MOCK ONLY: this is not a Lean object.\n')
 now=time.time();a,z=now-1,now+1
 iso=lambda x:dt.datetime.fromtimestamp(x,dt.timezone.utc).isoformat()
 (run/'STARTED').write_text(iso(a-1)+'\n');(run/'FINISHED').write_text(iso(z+1)+'\n')
 (run/'RUN_INFO.txt').write_text('run_id=MOCK_ONLY\nwrapper_pid=100\nscope=MOCK fixture, never executed\n')
 phase='MOCK_ONLY_PHASE';sub=run/phase;sub.mkdir()
 plan_path=base/'MOCK_ONLY_TASKS.json';key='MockOnlyFixture'
 task={'key':key,'path':str(source.relative_to(ROOT)),'sha256':sha(source),'depends_on':[]}
 dump(plan_path,{'phase':phase,'root':str(tree.relative_to(ROOT)),'tasks':[task]})
 step='mock_compile';argv='lake env python3 release/c2_fullproof_20261211/scripts/compile_dag.py '+str(plan_path.relative_to(ROOT))+' '+str(run.relative_to(ROOT))+' --workers 2'
 (run/'STEP_MANIFEST.tsv').write_text('\t'.join(['1',step,argv,'MOCK_ONLY','100','101','0',iso(a)+' -> '+iso(z)])+'\n')
 (run/'EXIT_CODES.txt').write_text(step+' exit=0 expected=0 OK\n')
 (run/(step+'.log')).write_text('$ '+argv+'\n# started '+iso(a)+'\n# exit=0 expected=0 finished '+iso(z)+'\n')
 log=sub/(hashlib.sha256(key.encode()).hexdigest()+'.log')
 worker_argv=['lean','-DautoImplicit=false','--root='+str(tree),'-o',str(artifact),str(source)]
 log.write_text('$ '+json.dumps(worker_argv)+'\nMOCK ONLY: no command executed\n')
 row={'key':key,'argv':worker_argv,'phase':phase,'wrapper_pid':102,'parent_pid':101,'pid':103,'start_unix':a+0.1,'end_unix':z-0.1,'exit_code':0,'source_sha256':sha(source),'log':str(log.relative_to(ROOT)),'lean_path':str(tree)+':'+str(ROOT/'.lake/packages/mock/.lake/build/lib/lean')}
 rp=log.with_suffix('.json');dump(rp,row)
 aggregate={'pass':True,'task_plan_sha256':sha(plan_path),'finished':1,'pending':[],'results':[row]}
 ap=sub/'RESULTS.json';dump(ap,aggregate)
 snapshot=sha(source)+'  '+str(source.relative_to(ROOT))+'\n'
 (run/'inputs_pre.sha256').write_text(snapshot);(run/'inputs_post.sha256').write_text(snapshot)
 checks=[]
 def check(label,wanted):
  result=inspect(ROOT,run,True);checks.append({'name':label,'expected_pass':wanted,'actual_pass':result['pass'],'failures':result['failures']})
  assert result['pass']==wanted,(label,result['failures'])
 check('valid bounded child with Lake-to-Python parent PID chain',True)
 source.write_text('MOCK ONLY changed source\n');check('source hash corruption rejected',False);source.write_text('MOCK ONLY: this text is never passed to Lean.\n')
 broken=copy.deepcopy(row);broken['exit_code']=7;dump(rp,broken);bad=copy.deepcopy(aggregate);bad['results']=[broken];dump(ap,bad);check('nonzero actual child rc rejected',False);dump(rp,row);dump(ap,aggregate)
 broken=copy.deepcopy(row);broken['parent_pid']=999;dump(rp,broken);bad=copy.deepcopy(aggregate);bad['results']=[broken];dump(ap,bad);check('unowned worker PID chain rejected',False);dump(rp,row);dump(ap,aggregate)
 (run/'inputs_post.sha256').write_text('changed\n');check('pre/post snapshot change rejected',False);(run/'inputs_post.sha256').write_text(snapshot)
 original=(run/'STEP_MANIFEST.tsv').read_text();(run/'STEP_MANIFEST.tsv').write_text(original.rstrip().rsplit('\t',1)[0]+'\n');check('malformed eight-column harness manifest rejected',False);(run/'STEP_MANIFEST.tsv').write_text(original)
 check('restored fixture passes',True)
 report={'status':'MOCK_ONLY_CHECKER_SELFTEST_PASS','no_lean_or_api_execution':True,'fixture':str(base.relative_to(ROOT)),'checker_sha256':sha(Path(__file__).with_name('run_integrity.py')),'checks':checks}
 dump(base/'MOCK_ONLY_SELFTEST_REPORT.json',report)
 print(report['status'],len(checks),'checks',str((base/'MOCK_ONLY_SELFTEST_REPORT.json').relative_to(ROOT)))
if __name__=='__main__':main()
