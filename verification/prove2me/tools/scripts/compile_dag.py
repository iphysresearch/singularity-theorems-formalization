#!/usr/bin/env python3
"""One locked batch's independent Lean children; exact immutable task byte binding."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse,hashlib,json,os,subprocess,time
ROOT=Path(__file__).resolve().parents[3]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('tasks');ap.add_argument('run');ap.add_argument('--workers',type=int,default=16);args=ap.parse_args()
 task_path=ROOT/args.tasks;plan=json.loads(task_path.read_text());tasksha=sha(task_path)
 run=ROOT/args.run;sub=run/plan['phase'];sub.mkdir(exist_ok=False)
 taskroot=ROOT/plan['root']; assert taskroot.is_dir()
 env=os.environ.copy();packagepaths=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p and '.lake/packages/' in str(Path(p).resolve())]
 assert packagepaths, 'Must run under lake env (package-only paths retained)'
 env['LEAN_PATH']=os.pathsep.join([str(taskroot)]+packagepaths)
 tasks={r['key']:r for r in plan['tasks']};assert len(tasks)==len(plan['tasks'])
 for r in tasks.values():assert sha(ROOT/r['path'])==r['sha256'],r['path']
 pending=set(tasks);success=set();running={};results=[];failure=False
 def worker(key):
  row=tasks[key];path=ROOT/row['path'];log=sub/(hashlib.sha256(key.encode()).hexdigest()+'.log')
  argv=['lean','-DautoImplicit=false','--root='+str(taskroot),'-o',str(path.with_suffix('.olean')),str(path)]
  start=time.time()
  with log.open('xb') as f:
   f.write(('$ '+json.dumps(argv)+'\n').encode());f.flush()
   p=subprocess.Popen(argv,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT);rc=p.wait()
  outcome={'key':key,'argv':argv,'phase':plan['phase'],'wrapper_pid':os.getpid(),'parent_pid':os.getppid(),'pid':p.pid,'start_unix':start,'end_unix':time.time(),'exit_code':rc,'source_sha256':row['sha256'],'log':str(log.relative_to(ROOT)),'lean_path':env['LEAN_PATH']}
  with (sub/(log.stem+'.json')).open('x') as f:json.dump(outcome,f,indent=2)
  return outcome
 with ThreadPoolExecutor(max_workers=args.workers) as pool:
  while pending or running:
   if not failure:
    for key in sorted(pending):
     if len(running)>=args.workers:break
     if set(tasks[key].get('depends_on',[]))<=success:
      running[pool.submit(worker,key)]=key;pending.remove(key)
   if not running:
    if pending and not failure:raise RuntimeError('DAG deadlock/unregistered dependency: '+str({k:tasks[k].get('depends_on') for k in sorted(pending)[:5]}))
    break
   done,_=wait(running,return_when=FIRST_COMPLETED)
   for future in done:
    key=running.pop(future);row=future.result();results.append(row)
    if row['exit_code']:
     failure=True;print('FAIL',plan['phase'],key,'rc',row['exit_code'],'log',row['log'],flush=True)
    else:success.add(key)
    if len(results)%20==0:print(plan['phase'],len(results),'/',len(tasks),'finished, failed',failure,flush=True)
 assert sha(task_path)==tasksha
 for r in tasks.values():assert sha(ROOT/r['path'])==r['sha256'],r['path']
 with (sub/'RESULTS.json').open('x') as f:json.dump({'pass':not failure and not pending,'task_plan':str(task_path.relative_to(ROOT)),'task_plan_sha256':tasksha,'phase':plan['phase'],'root':plan['root'],'worker_count':args.workers,'driver_pid':os.getpid(),'parent_pid':os.getppid(),'finished':len(results),'pending':sorted(pending),'results':results},f,indent=2)
 assert not failure and not pending, f'{plan["phase"]} failed; all actual logs preserved'
 print('PASS',plan['phase'],len(results),'actual Lean rc0 / unchanged source hashes')
if __name__=='__main__':main()
