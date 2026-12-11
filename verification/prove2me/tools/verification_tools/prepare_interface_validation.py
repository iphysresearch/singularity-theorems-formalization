#!/usr/bin/env python3
"""Validate remaining full solutions against server statement interfaces, plus std3 for changed proofs."""
from pathlib import Path
import argparse,json,hashlib,shutil,sys
ROOT=Path(__file__).resolve().parents[3];OUT=ROOT/'release/c2_fullproof_20261211'
sys.path.insert(0,str(OUT/'scripts'));from audit_generator import audit_tail

def load(p):return json.loads(Path(p).read_text())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(p,v):
 with p.open('x') as f:json.dump(v,f,ensure_ascii=False,indent=2)
def copy_objects(source,dest):
 rows=[]
 for folder in ('Definitions','Theorems'):
  (dest/folder).mkdir(parents=True,exist_ok=True)
  for src in sorted((source/folder).glob('*.olean*')):
   target=dest/folder/src.name;shutil.copy2(src,target);assert sha(target)==sha(src)
   rows.append({'source':rel(src),'target':rel(target),'sha256':sha(src)})
 return rows

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--proofs',type=Path,required=True);ap.add_argument('--tag',required=True);a=ap.parse_args()
 ps=load(a.proofs);old=load(OUT/'GENERATED_PROOF_MANIFEST_r11.json');oldnodes={n['theorem_name']:n for n in old['nodes']};types=load(OUT/'AUDIT_TYPE_MANIFEST.json');dest=OUT/('interface_validation_'+a.tag);dest.mkdir(exist_ok=False)
 stubroot=dest/'public_interfaces';strictroot=dest/'proof_bearing';stubroot.mkdir();strictroot.mkdir()
 stubfrom=OUT/'validation_c2_fullproof_validation_20261211_r8/statements';strictfrom=OUT/'validation_c2_fullproof_validation_20261211_r5/verified'
 objects=copy_objects(stubfrom,stubroot)+copy_objects(strictfrom,strictroot)
 pending=[];changed=[];tasks=[];strict=[]
 for n in ps['nodes']:
  oldn=oldnodes[n['theorem_name']]
  assert n['problem']==oldn['problem']
  assert sha(ROOT/n['mirror_path'])==sha(ROOT/oldn['mirror_path'])
  code=(ROOT/n['solution_path']).read_text();assert hashlib.sha256(code.encode()).hexdigest()==n['solution_sha256']
  rowfile=ROOT/types[n['source_declaration']]['path'];assert sha(rowfile)==types[n['source_declaration']]['sha256']
  statepath=OUT/'remote'/('Theorems_Thm_'+n['theorem_name'].replace('.','_')+'.json');state=load(statepath)
  complete=state.get('proof_bytes_match') is True
  ischanged=n['solution_sha256']!=oldn['solution_sha256']
  if complete:assert not ischanged, 'Never alter an accepted proof'
  if not complete:
   pending.append(n['theorem_name']);folder=stubroot/'Solutions';folder.mkdir(exist_ok=True);path=folder/('Sol_'+n['theorem_name'].replace('.','_')+'.lean')
   tail=audit_tail(rowfile,'solution',statement_stub=True).replace('KERNEL STATEMENT-TYPE PASS (expected stub placeholder only)','SERVER-INTERFACE SOLUTION TYPE PASS (imported placeholders only; own code complete)')
   path.write_text(code+tail);tasks.append({'key':'Solutions.Sol_'+n['theorem_name'].replace('.','_'),'path':rel(path),'sha256':sha(path),'depends_on':[],'payload_path':n['solution_path'],'payload_sha256':n['solution_sha256']})
  if ischanged:
   changed.append(n['theorem_name']);folder=strictroot/'Solutions';folder.mkdir(exist_ok=True);path=folder/('Sol_'+n['theorem_name'].replace('.','_')+'.lean');path.write_text(code+audit_tail(rowfile,'solution'))
   strict.append({'key':'Solutions.Sol_'+n['theorem_name'].replace('.','_'),'path':rel(path),'sha256':sha(path),'depends_on':[],'payload_path':n['solution_path'],'payload_sha256':n['solution_sha256']})
 save(dest/'server_interfaces.json',{'phase':'server_interfaces','root':rel(stubroot),'tasks':tasks})
 save(dest/'strict_changed.json',{'phase':'strict_changed','root':rel(strictroot),'tasks':strict})
 save(dest/'INTERFACE_STAGE.json',{'proof_manifest':str(a.proofs),'proof_manifest_sha256':sha(a.proofs),'pending_solutions':pending,'changed_solutions':changed,'accepted_original_solutions_preserved':len(ps['nodes'])-len(pending),'objects':objects,'counts':{'pending':len(pending),'changed':len(changed),'copied_objects':len(objects)},'server_interface_mode_allows_only_imported_sorryAx':True,'strict_changed_std3_mode':True})
 print('Remaining server-interface solutions:',len(tasks),'changed strict std3 proofs:',len(strict),'physical cached objects:',len(objects))
if __name__=='__main__':main()
