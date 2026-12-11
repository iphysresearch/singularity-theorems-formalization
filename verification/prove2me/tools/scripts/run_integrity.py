#!/usr/bin/env python3
"""Read-only structural audit for one closed full-proof harness run.

Unlike the historical SG08R checker, this has no fixed lake_build/root-audit
step names. Each harness step is serial; a step may own bounded parallel Lean
children whose individual manifests and actual return codes are checked.
Reports are exclusive-create and outside the immutable run directory. This is
not an independent Lean kernel check or proof of OS-level process identity.
"""
from __future__ import annotations
import argparse, collections, datetime as dt, hashlib, json, os, re, shlex
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
TASK=ROOT/'release/c2_fullproof_20261211'
EXIT_RE=re.compile(r'^(\S+) exit=(\d+) expected=(\d+) (.*)$')
TRAILER_RE=re.compile(r'^# exit=(\d+) expected=(\d+) finished (.*)$')

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read_json(p):return json.loads(Path(p).read_text())
def epoch(s):return dt.datetime.fromisoformat(s.strip()).timestamp()
def absolute(p,root=ROOT):
 p=Path(p);return p.resolve() if p.is_absolute() else (root/p).resolve()

def inspect(project:Path,run:Path,require_inputs=False):
 errors=[];facts={};claimed_logs=set();checked_sources={};checked_outputs={}
 def need(c,m):
  if not c:errors.append(m)
 def text(p):
  if not p.is_file():errors.append('missing file: '+str(p));return ''
  return p.read_text()
 def js(p):
  try:return read_json(p)
  except Exception as e:errors.append('invalid JSON '+str(p)+': '+str(e));return None
 def check_hash(p,expected,label):
  if not p.is_file():errors.append('missing '+label+': '+str(p));return
  actual=sha(p);need(actual==expected,label+' hash mismatch: '+str(p));return actual
 def inspect_worker(row,outer_start,outer_end,owner,label,source,expected_source_hash):
  if not isinstance(row,dict):errors.append(label+': invalid worker row');return
  need(row.get('exit_code')==0,label+': actual recorded rc is not zero')
  need(owner in (row.get('wrapper_pid'),row.get('parent_pid')),label+': worker driver/parent PID does not match harness step PID')
  need(isinstance(row.get('wrapper_pid'),int) and row['wrapper_pid']>0,label+': invalid driver PID')
  pid=row.get('pid',row.get('step_pid'))
  need(isinstance(pid,int) and pid>0,label+': invalid child PID')
  try:
   a,z=float(row['start_unix']),float(row['end_unix'])
   need(outer_start<=a<=z<=outer_end+1.0,label+': worker times outside parent step')
  except (KeyError,TypeError,ValueError):errors.append(label+': invalid worker times')
  need(row.get('source_sha256')==expected_source_hash,label+': worker source binding differs from task plan')
  digest=check_hash(source,expected_source_hash,'worker source')
  if digest:checked_sources[str(source.relative_to(project))]=digest
  try:log=absolute(row['log'],project)
  except (KeyError,TypeError):errors.append(label+': missing log path');return
  need(log.is_relative_to(run),label+': log outside owned run')
  need(log not in claimed_logs,label+': reused worker log')
  claimed_logs.add(log);need(log.is_file(),label+': missing worker log')

 info=dict(l.split('=',1) for l in text(run/'RUN_INFO.txt').splitlines() if '=' in l)
 need(bool(info.get('run_id')),'RUN_INFO lacks run_id')
 need(info.get('wrapper_pid','').isdigit(),'RUN_INFO lacks numeric wrapper_pid')
 started,finished=None,None
 try:
  started=epoch(text(run/'STARTED'));finished=epoch(text(run/'FINISHED'))
  need(started<=finished,'run finishes before it starts')
 except ValueError:errors.append('invalid run STARTED/FINISHED timestamp')
 exits=[]
 for l in text(run/'EXIT_CODES.txt').splitlines():
  if not l:continue
  m=EXIT_RE.fullmatch(l)
  if not m:errors.append('invalid EXIT_CODES row: '+l);continue
  n,a,b,v=m.groups();exits.append((n,int(a),int(b),v))
 need(bool(exits),'no completed harness command rows')
 need(len({r[0] for r in exits})==len(exits),'duplicate harness step name')
 for n,a,b,v in exits:need(a==b and v=='OK',n+': unexpected command result')
 manifest=[l.split('\t') for l in text(run/'STEP_MANIFEST.tsv').splitlines() if l]
 need(len(manifest)==len(exits),'harness manifest/exit row count mismatch')
 need(all(len(r)==8 for r in manifest),'harness manifest row must have eight columns')
 previous_end=started;steps={};compile_steps=[]
 for i,r in enumerate(manifest,1):
  if len(r)!=8:continue
  ordinal,name,argv,runid,wrapper,pid,rc,timing=r
  need(ordinal==str(i),'harness ordinals are not consecutive')
  need(runid==info.get('run_id'),name+': run ID mismatch')
  need(wrapper==info.get('wrapper_pid'),name+': wrapper PID mismatch')
  need(pid.isdigit() and int(pid)>0,name+': invalid step PID')
  if i<=len(exits):need((name,int(rc) if rc.isdigit() else -1)==exits[i-1][:2],name+': manifest/exit order or rc mismatch')
  log=run/(name+'.log');claimed_logs.add(log);content=text(log)
  headers=[l[2:] for l in content.splitlines() if l.startswith('$ ')]
  starts=[l[len('# started '):] for l in content.splitlines() if l.startswith('# started ')]
  trailers=[TRAILER_RE.fullmatch(l) for l in content.splitlines() if TRAILER_RE.fullmatch(l)]
  need(len(headers)==len(starts)==len(trailers)==1,name+': expected one argv/header/trailer')
  need(len(headers)==1 and headers[0].strip()==argv.strip(),name+': log argv differs from manifest')
  if len(starts)==len(trailers)==1:
   t=trailers[0];need(t.group(1)==rc,name+': trailer actual rc differs')
   if i<=len(exits):need(int(t.group(2))==exits[i-1][2],name+': trailer expected rc differs')
   try:
    a,z=epoch(starts[0]),epoch(t.group(3));need(a<=z,name+': invalid step time order')
    if started is not None and finished is not None:need(started<=a<=z<=finished,name+': step outside run')
    if previous_end is not None:need(previous_end<=a,name+': independent harness steps overlap')
    previous_end=z;need(timing==starts[0]+' -> '+t.group(3),name+': manifest time differs from log')
    steps[name]={'start':a,'end':z,'pid':int(pid) if pid.isdigit() else -1,'argv':argv}
   except ValueError:errors.append(name+': invalid step timestamp')
  try:
   tokens=shlex.split(argv)
   indexes=[j for j,x in enumerate(tokens) if Path(x).name=='compile_dag.py']
   if indexes:
    j=indexes[0];compile_steps.append((name,absolute(tokens[j+1],project),tokens))
  except (ValueError,IndexError):errors.append(name+': cannot decode compiler task argv')
 def max_overlap(rows):
  events=[]
  for r in rows:
   try:
    a,z=float(r['start_unix']),float(r['end_unix'])
    if a<z:events.extend([(a,1),(z,-1)])
   except (KeyError,TypeError,ValueError):pass
  peak=active=0
  for _,delta in sorted(events):active+=delta;peak=max(peak,active)
  return peak
 facts['harness']={'run_id':info.get('run_id'),'wrapper_pid':info.get('wrapper_pid'),'steps':len(exits),'manifest_rows':len(manifest),'serial_parent_steps':True}

 # Oracle batch: every source is selected by the frozen 400-module plan.
 oracle_files=sorted(run.glob('*.worker.json'))
 if oracle_files:
  owner=steps.get('all_400_source_oracles')
  need(owner is not None,'oracle workers lack owned all_400_source_oracles parent step')
  plan=js(TASK/'SEMANTIC_FULLPROOF_PLAN.json')
  source_doc=js(project/'notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json')
  aggregate=js(TASK/'ORACLE_MANIFEST.json')
  if owner and plan and source_doc and aggregate:
   modules=plan['moduleOrderIncludingImportOnly'];source_rows={r['module']:r for r in source_doc['files']}
   rows=[js(p) for p in oracle_files];rows=[r for r in rows if r is not None]
   need(len(rows)==len(modules),'oracle worker count differs from frozen module list')
   need({r.get('module') for r in rows}==set(modules),'oracle modules differ from frozen list')
   need(len({r.get('module') for r in rows})==len(rows),'duplicate oracle worker module')
   need(aggregate.get('pass') is True,'oracle aggregate does not report success')
   need(max_overlap(rows)<=8,'oracle batch exceeds its bounded eight-worker contract')
   need(len({r.get('wrapper_pid') for r in rows})==1,'oracle workers have inconsistent driver PIDs')
   by_name={r['module']:r for r in aggregate.get('modules',[])}
   need(set(by_name)==set(modules),'oracle aggregate coverage mismatch')
   for row in rows:
    module=row.get('module');source_row=source_rows.get(module)
    if source_row is None:errors.append('unknown oracle source module: '+str(module));continue
    inspect_worker(row,owner['start'],owner['end'],owner['pid'],str(module),absolute(source_row['path'],project),source_row['sha256'])
    need(row.get('argv')==['lake','env','lean','-DautoImplicit=false','--run',str((TASK/'extract_full_sketch_info.lean').relative_to(project)),source_row['path'],'SingularityLab'],str(module)+': oracle argv mismatch')
    need(by_name.get(module)==row,'oracle aggregate/worker receipt differs: '+str(module))
    tool=TASK/'extract_full_sketch_info.lean';check_hash(tool,row.get('extractor_sha256'),'oracle extractor')
    op=absolute(row.get('oracle_path','MISSING'),project);check_hash(op,row.get('oracle_sha256'),'oracle output')
    if op.is_file():
     try:
      fs=[json.loads(l) for l in op.read_text().splitlines() if l]
      need(sum(r.get('kind')=='header' for r in fs)==1,str(module)+': oracle header count differs')
      need(sum(r.get('kind')=='decl' for r in fs)==row.get('decl_count'),str(module)+': oracle declaration count differs')
      need(sum(r.get('kind')=='ref' for r in fs)==row.get('ref_count'),str(module)+': oracle reference count differs')
     except (ValueError,TypeError):errors.append(str(module)+': invalid oracle facts')
   facts['oracle_batch']={'expected':len(modules),'worker_receipts':len(rows),'all_current_source_hashes_checked':True,'pre_post_scope':'driver asserts every frozen source hash before and after batch; per-worker frozen hashes independently rechecked now'}

 # Compile phases: exact task-plan/source/output coverage per bounded DAG batch.
 compile_count=0
 for step_name,plan_path,tokens in compile_steps:
  owner=steps.get(step_name);plan=js(plan_path)
  if owner is None or plan is None:continue
  sub=run/plan['phase'];aggregate=js(sub/'RESULTS.json')
  if aggregate is None:continue
  tasks={r['key']:r for r in plan['tasks']}
  need(len(tasks)==len(plan['tasks']),step_name+': duplicate task key')
  need(aggregate.get('pass') is True,step_name+': phase did not pass')
  need(aggregate.get('task_plan_sha256')==sha(plan_path),step_name+': task plan changed')
  need(aggregate.get('finished')==len(tasks),step_name+': finished task count differs')
  need(aggregate.get('pending')==[],step_name+': uncompiled tasks remain')
  rows=aggregate.get('results',[])
  try:bound=int(tokens[tokens.index('--workers')+1]) if '--workers' in tokens else 16
  except (ValueError,IndexError):bound=0;errors.append(step_name+': invalid worker bound')
  need(bound>0 and max_overlap(rows)<=bound,step_name+': worker concurrency exceeds declared bound')
  need(len({r.get('wrapper_pid') for r in rows})<=1,step_name+': inconsistent driver PIDs')
  need(len(rows)==len(tasks),step_name+': worker result count differs')
  need({r.get('key') for r in rows}==set(tasks),step_name+': result task coverage differs')
  need(len({r.get('key') for r in rows})==len(rows),step_name+': duplicate worker result')
  actual_manifests=list(sub.glob('*.json'))
  need(len(actual_manifests)==len(rows)+1,step_name+': extra or missing worker manifests')
  taskroot=absolute(plan['root'],project)
  for row in rows:
   key=row.get('key');task=tasks.get(key)
   if task is None:continue
   path=absolute(task['path'],project)
   need(path.is_relative_to(taskroot),str(key)+': task source outside its isolated root')
   inspect_worker(row,owner['start'],owner['end'],owner['pid'],str(key),path,task['sha256'])
   need(row.get('phase')==plan['phase'],str(key)+': worker phase mismatch')
   log=absolute(row.get('log','MISSING'),project)
   rp=sub/(log.stem+'.json')
   need(js(rp)==row,str(key)+': aggregate/worker record mismatch')
   expected_argv=['lean','-DautoImplicit=false','--root='+str(taskroot),'-o',str(path.with_suffix('.olean')),str(path)]
   need(row.get('argv')==expected_argv,str(key)+': Lean argv differs from exact isolated task')
   if log.is_file():
    first=log.read_text().splitlines()[:1]
    need(first==['$ '+json.dumps(expected_argv)],str(key)+': worker log argv mismatch')
   lp=row.get('lean_path','').split(os.pathsep)
   need(bool(lp) and lp[0]==str(taskroot),str(key)+': LEAN_PATH does not start at isolated root')
   need(all('.lake/packages/' in p for p in lp[1:]),str(key)+': non-package fallback in LEAN_PATH')
   out=path.with_suffix('.olean')
   need(out.is_file() and out.stat().st_size>0,str(key)+': no nonempty compiled output')
   if out.is_file():
    checked_outputs[str(out.relative_to(project))]=sha(out)
    try:need(float(row['start_unix'])-2<=out.stat().st_mtime<=float(row['end_unix'])+2,str(key)+': output timestamp outside compilation')
    except (KeyError,TypeError,ValueError):pass
   compile_count+=1
 facts['compile_batches']={'phases':len(compile_steps),'worker_tasks':compile_count}

 # Explicit snapshots are stronger than the drivers' source assertions.
 snapshots=[]
 for pre_name,post_name in [('inputs_pre.sha256','inputs_post.sha256'),('inputs_pre.json','inputs_post.json')]:
  pre,post=run/pre_name,run/post_name
  if pre.exists() or post.exists():
   need(pre.is_file() and post.is_file(),'missing one input snapshot: '+pre_name+'/'+post_name)
   if not pre.is_file() or not post.is_file():continue
   need(pre.read_bytes()==post.read_bytes(),'input pre/post snapshots differ')
   snapshots.append({'pre':pre_name,'post':post_name,'sha256':sha(pre)})
   if pre.suffix=='.sha256':
    for line in pre.read_text().splitlines():
     if not line:continue
     parts=line.split(maxsplit=1)
     if len(parts)!=2 or not re.fullmatch(r'[0-9a-f]{64}',parts[0]):errors.append('invalid input snapshot line');continue
     digest,name=parts;p=absolute(name.lstrip('*'),project);check_hash(p,digest,'snapshot current input')
   else:
    doc=js(pre)
    if isinstance(doc,dict) and all(isinstance(v,str) and re.fullmatch(r'[0-9a-f]{64}',v) for v in doc.values()):
     for name,digest in doc.items():check_hash(absolute(name,project),digest,'snapshot current input')
    else:errors.append('JSON input snapshots must map paths to SHA256 digests')
 need(bool(snapshots) or not require_inputs,'explicit pre/post input snapshots required')
 facts['input_snapshots']=snapshots
 facts['checked_source_count']=len(checked_sources);facts['checked_output_count']=len(checked_outputs)
 facts['checked_sources']=checked_sources;facts['checked_outputs']=checked_outputs
 return {'status':'PASS' if not errors else 'FAIL','pass':not errors,'scope':'structural logs/recorded real process results/current byte coverage; no Lean rerun','run':str(run.relative_to(project)),'evidence':facts,'failures':errors}

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('run');ap.add_argument('--project',default=str(ROOT));ap.add_argument('--report',required=True);ap.add_argument('--require-input-snapshots',action='store_true');args=ap.parse_args()
 project=Path(args.project).resolve();run=absolute(args.run,project);report=absolute(args.report,project)
 assert run.is_relative_to(project),'Run must belong to this project'
 assert not report.is_relative_to(run),'Never write an integrity report into the historical run'
 result=inspect(project,run,args.require_input_snapshots)
 result['checked_at']=dt.datetime.now(dt.timezone.utc).isoformat();result['checker_sha256']=sha(Path(__file__))
 with report.open('x') as f:json.dump(result,f,ensure_ascii=False,indent=2);f.write('\n')
 print(result['status'],'steps',result['evidence'].get('harness',{}).get('steps'),'failures',len(result['failures']),'report',report)
 for failure in result['failures'][:20]:print(failure)
 raise SystemExit(0 if result['pass'] else 1)
if __name__=='__main__':main()
