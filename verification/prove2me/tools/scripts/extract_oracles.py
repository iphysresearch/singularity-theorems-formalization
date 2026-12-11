#!/usr/bin/env python3
"""A single locked validation step, with bounded independent file workers."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[3]
OUT=ROOT/'release/c2_fullproof_20261211'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 run=ROOT/sys.argv[1]; dest=OUT/'oracles'; dest.mkdir(exist_ok=False)
 plan=json.loads((OUT/'SEMANTIC_FULLPROOF_PLAN.json').read_text())
 sources={r['module']:r for r in json.loads((ROOT/'notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json').read_text())['files']}
 modules=plan['moduleOrderIncludingImportOnly']; assert len(modules)==400
 for m in modules: assert sha(ROOT/sources[m]['path'])==sources[m]['sha256'],m
 tool=OUT/'extract_full_sketch_info.lean'; toolsha=sha(tool)
 results=[]
 def worker(m):
  source=sources[m]; slug=m.replace('.','_'); log=run/(slug+'.worker.log'); path=dest/(slug+'.jsonl')
  argv=['lake','env','lean','-DautoImplicit=false','--run',str(tool.relative_to(ROOT)),source['path'],'SingularityLab']
  start=time.time()
  with log.open('xb') as f:
   p=subprocess.Popen(argv,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT); rc=p.wait()
  row={'module':m,'argv':argv,'wrapper_pid':os.getpid(),'step_pid':p.pid,'exit_code':rc,'start_unix':start,'end_unix':time.time(),'log':str(log.relative_to(ROOT)),'source_sha256':source['sha256'],'extractor_sha256':toolsha}
  facts=[]
  if rc==0:
   for l in log.read_text().splitlines():
    if l.startswith('{'): facts.append(json.loads(l))
   assert sum(f['kind']=='header' for f in facts)==1,m
   for f in facts:
    if f['kind']=='decl': assert 0<=f['declStart']['offset']<=f['declEnd']['offset']<=(ROOT/source['path']).stat().st_size
   with path.open('x') as f:
    for fact in facts: f.write(json.dumps(fact,ensure_ascii=False,separators=(',',':'))+'\n')
   row.update(oracle_path=str(path.relative_to(ROOT)),oracle_sha256=sha(path),decl_count=sum(f['kind']=='decl' for f in facts),ref_count=sum(f['kind']=='ref' for f in facts))
  with (run/(slug+'.worker.json')).open('x') as f: json.dump(row,f,indent=2)
  return row
 with ThreadPoolExecutor(max_workers=8) as pool:
  futures={pool.submit(worker,m):m for m in modules}
  for future in as_completed(futures):
   r=future.result(); results.append(r)
   if r['exit_code'] or len(results)%20==0: print('oracles',len(results),'/400',r['module'],'rc',r['exit_code'],flush=True)
 for m in modules: assert sha(ROOT/sources[m]['path'])==sources[m]['sha256'],m
 assert sha(tool)==toolsha
 results.sort(key=lambda r:modules.index(r['module']))
 status=all(r['exit_code']==0 for r in results)
 with (OUT/'ORACLE_MANIFEST.json').open('x') as f: json.dump({'status':'all-400-full-proof-source-oracles-extracted' if status else 'failed','pass':status,'modules':results},f,indent=2)
 assert status,'Source oracle extraction failure; inspect preserved worker logs'
 print('PASS all400 source hashes and enhanced AST oracles')
if __name__=='__main__':main()
