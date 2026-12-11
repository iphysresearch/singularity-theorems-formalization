#!/usr/bin/env python3
"""SG-34 read-only structure check of one closed sg34_verify run (new file).

Derived from scripts/sg33_integrity.py (in turn from sg32_integrity.py and the frozen scripts/sg08r_integrity.py,
which stays unchanged): the transcript checks are carried over verbatim in substance -- EXIT table
rows unique and all expected, STEP_MANIFEST bound to RUN_INFO (run id, wrapper PID, ordinals, rc),
each step log with exactly one argv/start/trailer, timestamps inside the run and serial, source
pre/post snapshots identical and matching the project bytes, PASS verdict.  The SG-34 part checks
that the step list is exactly the SG-34 list and that each step log carries its expected facts
(build counts, empty elaboration/kernel-replay bodies, the empty body of the fresh whole-closure
replay, binding check markers, 22 true dependency edges and 10 false independence lines, axiom
lines, olean identity, expected-failure summaries and their retained outputs).

Scope: transcript structure and recorded facts only.  It does not re-run Lean and is not a kernel
check.  A failure exits non-zero.

Usage: python3 -I scripts/sg34_integrity.py PROJECT_ROOT RUN_DIRECTORY [--report OUT.json]
No file of the run or of the project is modified; the report must be a new path (mode "x").
"""
from pathlib import Path
from datetime import datetime
import argparse, collections, hashlib, json, re, sys

STEPS = ['head_is_v', 'c1_unchanged', 'lean_scope', 'source_binding', 'lexical_scan', 'raw_scan',
         'iso_clone', 'iso_packages', 'iso_nobuild_mathlib', 'iso_lake_build', 'iso_build_facts',
         'iso_elab_spec', 'iso_elab_bridge', 'iso_elab_ctl', 'iso_elab_consumer', 'iso_bind_check',
         'iso_leanchecker_spec', 'iso_leanchecker_bridge', 'iso_leanchecker_ctl',
         'iso_leanchecker_consumer', 'iso_olean_identity', 'neg_index_nonneg', 'neg_focal_negative',
         'neg_outgoing_zero', 'neg_false_dep', 'neg_sorry_axiom', 'neg_kernel_build', 'neg_kernel_check',
         'iso_leanchecker_fresh', 'iso_tree_clean', 'head_end']
MARKERS = {
    'head_is_v': ['HEAD-IS-V: YES'], 'head_end': ['HEAD-IS-V: YES'],
    'c1_unchanged': ['C1 UNCHANGED: YES; proof files absent at C1: YES'],
    'lean_scope': ['LEAN SCOPE: PASS'], 'source_binding': ['SOURCE BINDING: PASS'],
    'lexical_scan': ['scanned 6 files; 0 findings'], 'raw_scan': ['RAW SCAN: CLEAN'],
    'iso_clone': ['ISO CLONE: PASS', 'remotes: 0'], 'iso_packages': ['PACKAGE REVS: PASS'],
    'iso_build_facts': ['built_SingularityLab_modules=333 built_Mathlib_modules=0 warning_lines=0 completed=1',
                        'BUILD FACTS: PASS'],
    'iso_bind_check': ['SG34-BIND PASS', 'dep_failures=0', 'nonstandard=0', 'spec_theorems=0',
                       'other_user_defs=0', 'SG34-INDEP SG34Ctl imports SG34Bridge: false'],
    'iso_olean_identity': ['OLEAN-IDENTITY PASS unchanged=328/328 new=4'],
    'neg_kernel_build': ["'SG34Neg.bad' does not depend on any axioms"],
    'iso_tree_clean': ['ISO TREE: CLEAN AT V'],
}
NEG_OUT = {'neg_index_nonneg': 'negout_index_nonneg.txt',
           'neg_focal_negative': 'negout_focal_negative.txt',
           'neg_outgoing_zero': 'negout_outgoing_zero.txt',
           'neg_false_dep': 'negout_false_dep.txt', 'neg_sorry_axiom': 'negout_sorry_axiom.txt',
           'neg_kernel_check': 'negout_kernel_check.txt'}
# `leanchecker` prints nothing on success, including `--fresh` (sg32_run1 showed that the
# "replaying ... with --fresh" line of the SG31-R record came from that review's runner script,
# not from leanchecker; the run1 checker wrongly required it).
EMPTY_BODY = ['iso_elab_spec', 'iso_elab_bridge', 'iso_elab_ctl', 'iso_elab_consumer',
              'iso_leanchecker_spec', 'iso_leanchecker_bridge', 'iso_leanchecker_ctl',
              'iso_leanchecker_consumer', 'iso_leanchecker_fresh']
STD = '[propext, Classical.choice, Quot.sound]'


def body(t):
    return [l for l in t.splitlines() if not (l.startswith('$ ') or l.startswith('# started ')
                                               or l.startswith('# exit='))]


def inspect(project, run):
    failures = []
    evidence = {}
    def need(condition, message):
        if not condition:
            failures.append(message)
    def get(p):
        if not p.is_file():
            failures.append('missing file: ' + str(p.name)); return ''
        return p.read_text()

    # ---- EXIT table (carried over from sg08r_integrity) ----------------------------------------
    exits = get(run / 'EXIT_CODES.txt')
    rows = re.findall(r'^(\S+) exit=(\d+) expected=(\d+) (.*)$', exits, re.M)
    counts = collections.Counter(r[0] for r in rows)
    need(bool(rows), 'no command exit rows')
    duplicate = {n: c for n, c in counts.items() if c != 1}
    need(not duplicate, 'duplicate command exit rows: ' + json.dumps(duplicate, sort_keys=True))
    need(all(a == b and v == 'OK' for n, a, b, v in rows), 'unexpected command result in exit table')
    stray = [l for l in exits.splitlines() if l and not re.match(r'^\S+ exit=\d+ expected=\d+ ', l)]
    need(not stray, 'non-command lines in EXIT_CODES.txt: ' + json.dumps(stray[:4]))
    names = [n for n, a, b, v in rows]
    need(names == STEPS, 'step list differs from the SG-34 step list')
    evidence['command_rows'] = len(rows); evidence['unique_steps'] = len(counts)

    # ---- STEP_MANIFEST binding to RUN_INFO (carried over) ------------------------------------
    info = get(run / 'RUN_INFO.txt')
    run_id = re.search(r'^run_id=(\S+)$', info, re.M)
    wrapper = re.search(r'^wrapper_pid=(\d+)$', info, re.M)
    vline = re.search(r'^verified_commit_V=([0-9a-f]{40})$', info, re.M)
    hline = re.search(r'^git_head=([0-9a-f]{40})$', info, re.M)
    need(run_id is not None, 'RUN_INFO has no run_id')
    need(wrapper is not None, 'RUN_INFO has no wrapper_pid')
    need(vline is not None and hline is not None and vline.group(1) == hline.group(1),
         'RUN_INFO git_head differs from V')
    man = get(run / 'STEP_MANIFEST.tsv')
    mrows = [l.split('\t') for l in man.splitlines() if l]
    need(len(mrows) == len(rows), f'manifest rows {len(mrows)} != exit rows {len(rows)}')
    need(all(len(r) == 8 for r in mrows), 'manifest row without 8 fields')
    need([r[1] for r in mrows] == names, 'manifest step order differs from the exit table')
    need([r[0] for r in mrows] == [str(i) for i in range(1, len(mrows) + 1)],
         'manifest ordinals are not 1..n in order')
    if run_id and wrapper:
        need(all(r[3] == run_id.group(1) for r in mrows), 'manifest run id differs from RUN_INFO')
        need(all(r[4] == wrapper.group(1) for r in mrows), 'manifest wrapper PID differs from RUN_INFO')
    need(all(len(r) > 5 and r[5].isdigit() for r in mrows), 'manifest step PID is not numeric')
    excmap = {n: (a, b) for n, a, b, v in rows}
    need(all(len(r) > 6 and r[6] == excmap.get(r[1], ('?', '?'))[0] for r in mrows),
         'manifest rc differs from the exit table')

    # ---- per-step logs (carried over) + SG-34 facts -------------------------------------------
    previous_end = None
    run_start = run_end = None
    try:
        run_start = datetime.fromisoformat(get(run / 'STARTED').strip())
        run_end = datetime.fromisoformat(get(run / 'FINISHED').strip())
        need(run_start <= run_end, 'run finishes before it starts')
    except ValueError:
        failures.append('invalid run timestamp')
    logs = {}
    for n in dict.fromkeys(names):
        t = get(run / (n + '.log')); logs[n] = t
        cmds = re.findall(r'^\$ (.*)$', t, re.M)
        hs = re.findall(r'^# started (.*)$', t, re.M)
        ts = re.findall(r'^# exit=(\d+) expected=(\d+) finished (.*)$', t, re.M)
        need(len(cmds) == 1 and len(hs) == 1 and len(ts) == 1,
             n + ': expected exactly one command/header/trailer')
        if len(ts) == 1 and n in excmap:
            need((ts[0][0], ts[0][1]) == excmap[n], n + ': trailer differs from exit table')
        if len(hs) == 1 and len(ts) == 1:
            try:
                start = datetime.fromisoformat(hs[0]); end = datetime.fromisoformat(ts[0][2])
                need(start <= end, n + ': finishes before start')
                if run_start is not None and run_end is not None:
                    need(run_start <= start <= end <= run_end, n + ': timestamps outside run')
                if previous_end is not None:
                    need(previous_end <= start, n + ': serial command order violated')
                previous_end = end
            except ValueError:
                failures.append(n + ': invalid timestamp')
        for m in MARKERS.get(n, []):
            need(m in t, n + ': missing marker ' + m)
        if n in EMPTY_BODY:
            need(body(t) == [], n + ': output is not empty (diagnostics present)')
        if n in NEG_OUT:
            need('EXPECTED-FAIL OK' in t and 'VIOLATED' not in t, n + ': expected failure not confirmed')
            o = run / NEG_OUT[n]
            need(o.is_file() and o.stat().st_size > 0, n + ': retained output missing')

    # ---- binding check content ---------------------------------------------------------------
    b = logs.get('iso_bind_check', '')
    deps = re.findall(r'^SG34-DEP \S+ reaches \S+: (true|false)$', b, re.M)
    need(len(deps) == 22 and all(d == 'true' for d in deps), 'binding check: 22 true dependency edges')
    indep = re.findall(r'^SG34-INDEP .*: (true|false)$', b, re.M)
    need(len(indep) == 10 and all(d == 'false' for d in indep),
         'binding check: 10 false independence lines')
    decl = re.findall(r'^SG34-DECL (\S+) (\S+) (\S+) (\S+) axioms=(.*)$', b, re.M)
    summ = re.search(r'^SG34-DECL-SUMMARY spec=(\d+) other=(\d+) ', b, re.M)
    need(summ is not None and len(decl) == int(summ[1]) + int(summ[2]),
         'binding check: declaration rows differ from the summary')
    need(all(k in ('def', 'theorem') for m, k, n, r, a in decl), 'binding check: unexpected kind')
    need(all(set(re.findall(r'[\w.]+', a)) <= {'propext', 'Classical.choice', 'Quot.sound'}
             for m, k, n, r, a in decl), 'binding check: nonstandard axiom in declaration table')
    src = get(project / 'audit' / 'SG34Check.lean')
    requests = re.findall(r'^#print axioms (\S+)', src, re.M)
    outputs = re.findall(r"^'SingularityLab\.Geometry\.SG34Spec\.([^']+)' depends on axioms: (.*)$", b, re.M)
    need(len(requests) == 10, 'binding check: 10 #print axioms requests expected')
    need([o[0] for o in outputs] == requests, 'binding check: #print axioms requests != outputs')
    need(all(o[1] == STD for o in outputs), 'binding check: #print axioms not the three standard axioms')
    evidence['dependency_edges'] = len(deps); evidence['independence_lines'] = len(indep)
    evidence['declarations'] = len(decl)
    evidence['print_axioms'] = len(outputs)

    # ---- sources -----------------------------------------------------------------------------
    pre = get(run / 'sources_pre.sha256'); post = get(run / 'sources_post.sha256')
    need(pre == post, 'source pre/post snapshots differ')
    listed = []
    for line in pre.splitlines():
        piece = line.split('  ', 1)
        if len(piece) != 2:
            failures.append('invalid source checksum line'); continue
        h, n = piece; rel = Path(n)
        if rel.is_absolute() or '..' in rel.parts:
            failures.append('unsafe source checksum path'); continue
        listed.append(n)
        p = project / rel
        need(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == h,
             'source checksum mismatch: ' + n)
    need(len(listed) == len(set(listed)), 'duplicate source checksum path')
    need(get(run / 'SOURCE_IDENTITY.txt').strip() == 'SOURCES UNCHANGED DURING RUN', 'sources changed')
    need(get(run / 'VERDICT.txt').strip() == 'RUN VERDICT: PASS', 'run does not have a PASS verdict')

    evidence.update({
        'source_checksum_paths': len(listed),
        'run_id': run_id.group(1) if run_id else None,
        'failures': failures,
        'verdict': 'PASS' if not failures else 'FAIL',
        'scope': 'transcript structure and recorded facts only; not an independent Lean rerun',
    })
    return evidence


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project_root', type=Path)
    parser.add_argument('run_directory', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    result = inspect(args.project_root, args.run_directory)
    output = json.dumps(result, ensure_ascii=False, indent=2) + '\n'
    if args.report:
        with args.report.open('x') as fh:
            fh.write(output)
    sys.stdout.write(output)
    sys.exit(0 if result['verdict'] == 'PASS' else 1)
