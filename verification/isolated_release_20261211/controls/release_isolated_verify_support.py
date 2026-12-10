#!/usr/bin/env python3
"""Release-candidate isolated validation helpers; no network, no source/dependency mutations."""
from pathlib import Path
import hashlib, importlib.util, json, os, subprocess, sys
sys.dont_write_bytecode=True
ROOT=Path('/home/disk/lean-work/Prove2Me-SingularityLab')
EXPORT=ROOT/'release/publish_20261211/repository'
V='71bfd054da07a745863f0e1afdb08415dc7d9966'
ISO=ROOT/'.lake/release-final-isolated-20261211_r1'
RUN=ROOT/'logs/release_isolated_20261211_r1'
spec=importlib.util.spec_from_file_location('frozen_tidal_support',ROOT/'scripts/sg_tidal_extended_final_support.py')
S=importlib.util.module_from_spec(spec);spec.loader.exec_module(S)
def need(x,msg):
 if not x:raise RuntimeError(msg)
def js(p,x):
 with p.open('x') as f:json.dump(x,f,ensure_ascii=False,indent=2,sort_keys=True);f.write('\n')
def manifest(tree,names):
 return ''.join(S.digest(tree/n)+'  '+n+'\n' for n in names)
def tracked():return S.git(EXPORT,'ls-tree','-r','--name-only',V).splitlines()
def write(p,s):
 with p.open('x') as f:f.write(s)
def bind_pre():
 need(S.git(EXPORT,'rev-parse','HEAD')==V,'export HEAD differs')
 need(not S.git(EXPORT,'status','--porcelain'),'export is dirty')
 names=tracked(); production=[n for n in names if (n.startswith('SingularityLab/') and n.endswith('.lean')) or n=='SingularityLab.lean']
 need(len(production)==820,'expected820 production source modules')
 for n in names:need((EXPORT/n).is_file() and not (EXPORT/n).is_symlink(),'nonregular export:'+n)
 write(RUN/'SOURCE_PATHS.txt','\n'.join(names)+'\n')
 text=manifest(EXPORT,names);write(RUN/'sources_pre.sha256',text)
 original_names=sorted(production+['lakefile.toml','lake-manifest.json','lean-toolchain'])
 a=manifest(ROOT,original_names);b=manifest(EXPORT,original_names)
 need(a==b,'export production bytes differ from working development source')
 write(RUN/'original_sources_pre.sha256',a);write(RUN/'ORIGINAL_SOURCE_PATHS.txt','\n'.join(original_names)+'\n')
 js(RUN/'BINDING.json',{'V':V,'source_count':len(names),'production_count':len(production),'source_manifest_sha256':S.digest(RUN/'sources_pre.sha256')})
 js(RUN/'RUN_CONTRACT.json',{'V':V,'scope':'release-candidate cold production build, entire-root fresh kernel replay, fullroot axioms and immutable dependencies','baseline_development_commit':S.git(ROOT,'rev-parse','HEAD'),'steps':STEPS})
 controls=['scripts/sg08r_harness.sh','scripts/sg_tidal_extended_final_support.py','notes/SG_RELEASE_DRAFT_20261210/ExtractReleaseInventory.lean','release/publish_20261211/tools/release_isolated_verify_support.py','logs/release_isolated_20261211_r1.runner.sh']
 write(RUN/'CONTROL_PATHS.txt','\n'.join(controls)+'\n');write(RUN/'controls_pre.sha256',manifest(ROOT,controls))
 print('EXPORT+ORIGINAL SOURCE BINDING PASS',V,len(names),'production820')
def clone():
 ISO.mkdir()
 subprocess.run(['git','clone','--no-hardlinks','--no-checkout',str(EXPORT),str(ISO/'tree')],check=True)
 subprocess.run(['git','checkout','--detach',V],cwd=ISO/'tree',check=True)
 subprocess.run(['git','remote','remove','origin'],cwd=ISO/'tree',check=True)
 need(not (ISO/'tree/.git/objects/info/alternates').exists(),'clone alternates present')
 need(not (ISO/'tree/.lake').exists(),'clone build cache present')
 for n in (RUN/'SOURCE_PATHS.txt').read_text().splitlines():
  a=(EXPORT/n).stat();b=(ISO/'tree'/n).stat()
  need((a.st_dev,a.st_ino)!=(b.st_dev,b.st_ino),'shared source inode:'+n)
 (ISO/'tools').mkdir()
 raw=(ROOT/'notes/SG_RELEASE_DRAFT_20261210/ExtractReleaseInventory.lean').read_text()
 raw=raw.replace('notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl',str(RUN/'DECLARATIONS.jsonl')).replace('notes/SG_RELEASE_DRAFT_20261210/MODULE_IMPORTS.jsonl',str(RUN/'MODULE_IMPORTS.jsonl'))
 write(ISO/'tools/ExtractReleaseInventory.lean',raw)
 write(RUN/'INVENTORY_TOOL_SHA256',S.digest(ISO/'tools/ExtractReleaseInventory.lean')+'\n')
 print('INDEPENDENT CLONE PASS source_shared_inodes=0 remotes0 cache_absent')
def binding(tree,target):
 names=(RUN/'SOURCE_PATHS.txt').read_text().splitlines(); text=manifest(tree,names)
 write(RUN/target,text);need(text==(RUN/'sources_pre.sha256').read_text(),'source binding differs:'+str(tree))
 need(S.git(tree,'rev-parse','HEAD')==V,'bound HEAD changed')
 print('SOURCE BINDING PASS',target,len(names))
def toolchain(phase):
 S.toolchain(phase,EXPORT,RUN)
 tc=json.loads((RUN/'TOOLCHAIN_PRE.json').read_text());base=Path(tc['tools']['lean']['path']).parent.parent
 text=S.cache_manifest(base)
 write(RUN/f'toolchain_tree_{phase}.tsv',text)
 if phase=='post':need(text==(RUN/'toolchain_tree_pre.tsv').read_text(),'toolchain tree changed')
 print('FULL TOOLCHAIN TREE HASH PASS',phase,len(text.splitlines()))
def source_end():
 binding(EXPORT,'sources_end.sha256')
 names=(RUN/'ORIGINAL_SOURCE_PATHS.txt').read_text().splitlines();text=manifest(ROOT,names)
 write(RUN/'original_sources_post.sha256',text)
 need(text==(RUN/'original_sources_pre.sha256').read_text(),'original source changed')
 controls=(RUN/'CONTROL_PATHS.txt').read_text().splitlines();text=manifest(ROOT,controls)
 write(RUN/'controls_post.sha256',text);need(text==(RUN/'controls_pre.sha256').read_text(),'validation control changed')
 need(not S.git(EXPORT,'status','--porcelain'),'export became dirty')
 print('EXPORT+ORIGINAL+CONTROLS POSTCHECK PASS')
def inventory_facts():
 rows=[json.loads(x) for x in (RUN/'DECLARATIONS.jsonl').read_text().splitlines()]
 mods=[json.loads(x) for x in (RUN/'MODULE_IMPORTS.jsonl').read_text().splitlines()]
 need(len(rows)==len({r['name'] for r in rows}),'duplicate declarations')
 need(len(mods)==820,'inventory module count not820')
 need(all(set(r['axioms'])<={'propext','Classical.choice','Quot.sound'} for r in rows),'nonstd axiom')
 expected={r['name']:r for r in map(json.loads,(ROOT/'notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl').read_text().splitlines())}
 need({r['name'] for r in rows}==set(expected),'isolated declaration inventory differs')
 for r in rows:
  for k in ['module','kind','type','axioms','startLine','endLine']:
   need(r[k]==expected[r['name']][k],'isolated declaration differs:'+r['name']+':'+k)
 js(RUN/'INVENTORY_FACTS.json',{'declarations':len(rows),'modules':len(mods),'standard_axioms_only':True,'types_and_spans_match_accepted_original_inventory':True,'declarations_sha256':S.digest(RUN/'DECLARATIONS.jsonl'),'imports_sha256':S.digest(RUN/'MODULE_IMPORTS.jsonl')})
 print('ISOLATED INVENTORY FACTS PASS',len(rows),'declarations std3, types match original')
def deps_end():
 S.dependencies_end(ROOT,ISO,RUN)
 full=S.cache_manifest(ROOT/'.lake/packages');write(RUN/'dependencies_source_full_post.tsv',full)
 need(full==(RUN/'dependencies_source_full.tsv').read_text(),'original entire dependency tree changed')
 print('ORIGINAL FULL DEPENDENCY TREE UNCHANGED PASS')
STEPS=['source_binding_pre','toolchain_pre','iso_clone','iso_packages','iso_binding_pre','iso_nobuild_mathlib','iso_cold_state','iso_lake_build','iso_build_facts','iso_lexical_scan','iso_extended_root_dependencies','iso_extended_root_dependencies_facts','iso_global_audit','iso_global_audit_facts','iso_inventory','iso_inventory_facts','iso_leanchecker_fresh','iso_tree_clean','source_binding_end','iso_binding_end','dependencies_end','toolchain_end']
def integrity():
 rows=[r.split('\t') for r in (RUN/'STEP_MANIFEST.tsv').read_text().splitlines()]
 need(len(rows)==len(STEPS),'step count mismatch')
 need(all(len(r)==8 and r[6]=='0' for r in rows),'real rc/manifest failure')
 need([r[1] for r in rows]==STEPS,'step sequence mismatch')
 need([int(r[0]) for r in rows]==list(range(1,len(STEPS)+1)),'ordinals mismatch')
 need(len({r[1] for r in rows})==len(rows),'duplicate step')
 need((RUN/'FINISHED').exists(),'not finished')
 need((RUN/'RUN_VERDICT.txt').read_text()=='complete=1\nfail=0\n','wrapper failure')
 exits=(RUN/'EXIT_CODES.txt').read_text().splitlines()
 need(len(exits)==len(rows),'exit table mismatch')
 for r,line in zip(rows,exits):need(line==r[1]+' exit=0 expected=0 OK','bad exit row')
 hashes={p.name:S.digest(p) for p in RUN.iterdir() if p.is_file()}
 result={'V':V,'pass':True,'step_count':len(rows),'steps':STEPS,'isolated_dir':str(ISO),'run_files_sha256':hashes,'scope':'actual isolated cold820 production build + actual entire-root full-dependency fresh kernel replay + fullroot standard3 axiom closure + source/package/toolchain/object hashes pre/post','not_claimed':'semantic theorem strengthening or final public release tag'}
 js(ROOT/'logs/release_isolated_20261211_r1.integrity.json',result)
 print('RELEASE ISOLATED VALIDATION INTEGRITY PASS',len(rows))
if __name__=='__main__':
 try:
  cmd=sys.argv[1]
  if cmd=='bind_pre':bind_pre()
  elif cmd=='toolchain':toolchain(sys.argv[2])
  elif cmd=='clone':clone()
  elif cmd=='packages':S.packages(ROOT,ISO,RUN)
  elif cmd=='binding':binding(ISO/'tree',sys.argv[2])
  elif cmd=='build_facts':S.build_facts(ISO,RUN)
  elif cmd=='root_dependencies_facts':S.root_dependencies_facts(ISO,RUN)
  elif cmd=='global_audit_facts':S.global_audit_facts(RUN)
  elif cmd=='inventory_facts':inventory_facts()
  elif cmd=='source_end':source_end()
  elif cmd=='dependencies_end':deps_end()
  elif cmd=='tree_clean':S.tree_clean(ISO,V)
  elif cmd=='cold':need(not (ISO/'tree/.lake/build').exists(),'not cold');print('COLD PRODUCTION CACHE ABSENT PASS')
  elif cmd=='integrity':integrity()
  elif cmd=='iso':
   os.chdir(ISO/'tree');os.execvp(sys.argv[2],sys.argv[2:])
  else:raise RuntimeError('unknown command:'+cmd)
 except Exception as exc:print(type(exc).__name__+': '+str(exc),file=sys.stderr);sys.exit(1)
