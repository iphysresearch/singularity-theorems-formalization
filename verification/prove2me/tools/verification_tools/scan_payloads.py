#!/usr/bin/env python3
"""Lexical proof-payload audit, independent of allowed placeholder problem stubs."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[3]
OUT=ROOT/'release/c2_fullproof_20261211'
spec=importlib.util.spec_from_file_location('original_lean_source_scan',ROOT/'scripts/lean_source_scan.py')
scanner=importlib.util.module_from_spec(spec);spec.loader.exec_module(scanner)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--definitions',required=True,type=Path);ap.add_argument('--proofs',required=True,type=Path);ap.add_argument('--output',required=True,type=Path);args=ap.parse_args()
 ds=json.loads(args.definitions.read_text());ps=json.loads(args.proofs.read_text());old=json.loads((ROOT/'release/c2_confirm_context_20261211/PLATFORM_CONTEXT.json').read_text())
 files=[('definition',ROOT/b['path'],None) for b in old['bundles']+ds['bundles']]
 files += [('solution',ROOT/n['solution_path'],'Theorems.Thm_'+n['theorem_name'].replace('.','_')) for n in ps['nodes']]
 findings=[];rows=[]
 for kind,p,own in files:
  src=p.read_text();clean=scanner.blank(src);tokens=list(scanner.TOKEN.finditer(clean));allowed=[]
  for m in tokens:
   for part in m.group().split('.'):
    if part in scanner.FORBIDDEN:findings.append({'path':str(p.relative_to(ROOT)),'line':clean.count('\n',0,m.start())+1,'forbidden_token':part})
  for m in scanner.OPTION.finditer(clean):
   option=m.group(1)
   if option.endswith(('autoImplicit','relaxedAutoImplicit')):
    following=scanner.TOKEN.search(clean,m.end())
    if following is None or following.group()!='false':
     findings.append({'path':str(p.relative_to(ROOT)),'line':clean.count('\n',0,m.start())+1,'forbidden_option':option})
    else:allowed.append({'name':option,'value':'false'})
  imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)',clean,re.M)
  if any(m=='SingularityLab' or m.startswith('SingularityLab.') for m in imports):findings.append({'path':str(p.relative_to(ROOT)),'original_project_import':True})
  if own and own in imports:findings.append({'path':str(p.relative_to(ROOT)),'own_target_import':own})
  if kind=='definition' and any(m.startswith('Theorems.') for m in imports):findings.append({'path':str(p.relative_to(ROOT)),'definition_imports_theorem_stub':True})
  rows.append({'kind':kind,'path':str(p.relative_to(ROOT)),'sha256':sha(p),'strict_false_options':allowed,'imports':imports,'own_target_import':False if own not in imports else True})
 report={'pass':not findings,'definitions':sum(k=='definition' for k,_,_ in files),'solutions':sum(k=='solution' for k,_,_ in files),'files':len(files),'findings':findings,'checks':rows,'expected_statement_stubs_excluded':True,'source_scanner_sha256':sha(ROOT/'scripts/lean_source_scan.py'),'definitions_manifest_sha256':sha(args.definitions),'proofs_manifest_sha256':sha(args.proofs),'scanner_sha256':sha(Path(__file__))}
 with args.output.open('x') as f:json.dump(report,f,indent=2,ensure_ascii=False)
 print('PAYLOAD LEXICAL AUDIT', 'PASS' if report['pass'] else 'FAIL',len(files),'proof/definition files',len(findings),'findings')
 for r in findings[:15]:print(r)
 raise SystemExit(0 if report['pass'] else 1)
if __name__=='__main__':main()
