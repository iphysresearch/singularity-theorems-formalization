"""Read-only structural check for a single-command scoped SG08R receipt.

This validates transcript structure and source hashes, not mathematical semantics or full V.
"""
import hashlib
import json
import pathlib
import re
import sys

run = pathlib.Path(sys.argv[1])
failures = []


def require(test, message):
    if not test:
        failures.append(message)


pre = (run / 'sources_pre.sha256').read_text()
require(pre == (run / 'sources_post.sha256').read_text(), 'sources changed during command')
for row in pre.splitlines():
    digest, name = row.split('  ', 1)
    require(hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() == digest,
            'current source mismatch: ' + name)
manifest = (run / 'STEP_MANIFEST.tsv').read_text().splitlines()
require(len(manifest) == 1, 'expected one command')
fields = manifest[0].split('\t') if manifest else []
require(len(fields) == 8, 'manifest must have eight fields')
info = (run / 'RUN_INFO.txt').read_text()
if len(fields) == 8:
    require(fields[0:2] == ['1', 'command'], 'step identity mismatch')
    require('run_id=' + fields[3] + '\n' in info, 'run id mismatch')
    require('wrapper_pid=' + fields[4] + '\n' in info, 'wrapper PID mismatch')
    require(fields[5].isdigit(), 'missing command PID')
    require(fields[6] == '0', 'command failed')
log = (run / 'command.log').read_text()
require(len(re.findall(r'^\$ ', log, re.M)) == 1, 'argv header count')
require(len(re.findall(r'^# started ', log, re.M)) == 1, 'start header count')
require(len(re.findall(r'^# exit=0 expected=0 finished ', log, re.M)) == 1, 'successful exit count')
require((run / 'EXIT_CODES.txt').read_text() == 'command exit=0 expected=0 OK\n', 'exit table mismatch')
report = {'scope': 'single command only; not full-goal V', 'pass': not failures,
          'failures': failures, 'source_count': len(pre.splitlines())}
with open(sys.argv[2], 'x') as out:
    json.dump(report, out, indent=2)
print(json.dumps(report))
sys.exit(bool(failures))
