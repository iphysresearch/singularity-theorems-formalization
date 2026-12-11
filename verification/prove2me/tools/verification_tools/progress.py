from pathlib import Path
import json,collections,sys
OUT=Path(__file__).resolve().parents[1];D=OUT/'remote'
rows=[]
for p in D.glob('*.json'):
 if p.name.endswith(('.actual.json','.external.json')) or not p.name.startswith(('Definitions_','Theorems_')):continue
 r=json.loads(p.read_text())
 if r.get('kind') in ('definition','theorem'):rows.append(r)
defs=[r for r in rows if r['kind']=='definition'];ths=[r for r in rows if r['kind']=='theorem']
rootids={r['id'] for r in json.loads((OUT/'IMMUTABLE_BASELINE.json').read_text())['theorems']}
print(json.dumps({'definitions_published':sum(bool(r.get('definition_id') and r.get('exact_code_bytes')) for r in defs),
 'theorems_published_or_existing':sum(bool(r.get('theorem_id') and r.get('exact_code_bytes')) for r in ths),
 'proofs_accepted_and_exact_returned':sum(r.get('proof_bytes_match') is True for r in ths),
 'original_targets_proved':sum(r.get('theorem_id') in rootids and r.get('proof_bytes_match') is True for r in ths),
 'proof_states':dict(collections.Counter(r.get('verification',{}).get('status','unsubmitted') for r in ths)),
 'publish_states':dict(collections.Counter(r.get('publish_job',{}).get('status','notrecorded') for r in rows)),
 'progress':({k:v for k,v in json.loads((D/'RUN_PROGRESS.json').read_text()).items() if '--full' in sys.argv or k in ('run','at','completed','total','remaining','failures')} if (D/'RUN_PROGRESS.json').exists() else None)},ensure_ascii=False))
