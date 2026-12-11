#!/usr/bin/env python3
"""SG-08R read-only structural check of one *closed* SingularityLab verification run.

Derived from the review packet's evidence/run_integrity_check.py (same checks), extended for the
SG-08R harness:
  * STEP_MANIFEST.tsv binding: one row per step, 8 fields, unique names, ordinals 1..n in order,
    run id and wrapper PID equal to RUN_INFO.txt, real rc equal to the EXIT table;
  * EXIT_CODES.txt holds command rows only (annotations live in ANNOTATIONS.txt);
  * structural counts are *derived* from the run itself (106 closure modules -> 106 elab steps,
    106 exclusive elab logs, 106 ordered summary rows), never assumed;
  * audit steps: exactly one SG-AUDIT/SG-ELISIONS/SG-DEP/SG-DEP-PRIVATE/SG-AUDIT-LOCAL block, no
    repeated module header, public entry count equal to the summary, and the `#print axioms`
    request sequence of the audit source equal to the output sequence of the log;
  * source pre/post snapshots identical and matching the project bytes.

Scope: transcript structure and byte coverage only.  It does not re-run Lean and is not a kernel
check or a Git-object identity check.  A failure exits non-zero and the packager refuses the run.

Usage: python3 -I scripts/sg08r_integrity.py PROJECT_ROOT RUN_DIRECTORY [--report OUT.json]
No file of the run or of the project is modified; the report must be a new path (mode "x").
"""
from pathlib import Path
from datetime import datetime
import argparse, collections, hashlib, json, re, sys

AUDIT_MARKERS = ['SG-AUDIT PASS:', 'SG-ELISIONS:', 'SG-DEP PASS:', 'SG-DEP-PRIVATE PASS:',
                 'SG-AUDIT-LOCAL PASS:']
AUDIT_DEPTH_MIN = {'audit': 5, 'audit_sg07_regression': 4, 'audit_sg06_regression': 4}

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

    # ---- EXIT table: command rows only, unique names, all expected -----------------------------
    exits = get(run / 'EXIT_CODES.txt')
    rows = re.findall(r'^(\S+) exit=(\d+) expected=(\d+) (.*)$', exits, re.M)
    counts = collections.Counter(r[0] for r in rows)
    need(bool(rows), 'no command exit rows')
    duplicate = {n: c for n, c in counts.items() if c != 1}
    need(not duplicate, 'duplicate command exit rows: ' + json.dumps(duplicate, sort_keys=True))
    need(all(a == b and v == 'OK' for n, a, b, v in rows), 'unexpected command result in exit table')
    stray = [l for l in exits.splitlines() if l and not re.match(r'^\S+ exit=\d+ expected=\d+ ', l)]
    need(not stray, 'non-command lines in EXIT_CODES.txt: ' + json.dumps(stray[:4]))
    evidence['command_rows'] = len(rows); evidence['unique_steps'] = len(counts)
    evidence['duplicates'] = duplicate
    names = [n for n, a, b, v in rows]
    need('lake_build' in counts and 'lake_build_nobuild_mathlib' in counts, 'missing build steps')
    need('audit' in counts, 'missing primary audit step')

    # ---- STEP_MANIFEST binding to RUN_INFO ----------------------------------------------------
    info = get(run / 'RUN_INFO.txt')
    run_id = re.search(r'^run_id=(\S+)$', info, re.M)
    wrapper = re.search(r'^wrapper_pid=(\d+)$', info, re.M)
    need(run_id is not None, 'RUN_INFO has no run_id')
    need(wrapper is not None, 'RUN_INFO has no wrapper_pid')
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
    need(all(r[5].isdigit() for r in mrows), 'manifest step PID is not numeric')
    excmap = {n: (a, b) for n, a, b, v in rows}
    need(all(r[6] == excmap.get(r[1], ('?', '?'))[0] for r in mrows), 'manifest rc differs from the exit table')
    evidence['manifest_rows'] = len(mrows)

    # ---- per-step logs: one argv header, one start, one trailer, serial order ------------------
    headers = {}; trailers = {}; previous_end = None
    run_start = run_end = None
    try:
        run_start = datetime.fromisoformat(get(run / 'STARTED').strip())
        run_end = datetime.fromisoformat(get(run / 'FINISHED').strip())
        need(run_start <= run_end, 'run finishes before it starts')
    except ValueError:
        failures.append('invalid run timestamp')
    for n in dict.fromkeys(names):
        t = get(run / (n + '.log'))
        cmds = re.findall(r'^\$ (.*)$', t, re.M)
        hs = re.findall(r'^# started (.*)$', t, re.M)
        ts = re.findall(r'^# exit=(\d+) expected=(\d+) finished (.*)$', t, re.M)
        headers[n] = len(hs); trailers[n] = len(ts)
        need(len(cmds) == 1 and len(hs) == 1 and len(ts) == 1,
             n + ': expected exactly one command/header/trailer')
        if len(ts) == 1:
            need((ts[0][0], ts[0][1]) == (excmap[n][0], excmap[n][1]), n + ': trailer differs from exit table')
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
        if n.startswith('elab_') and n != 'elab_roots':
            need(not re.search(r'error|warning', t), n + ': elaboration reports diagnostics')
    evidence['multiple_trailers'] = {n: c for n, c in trailers.items() if c != 1}

    # ---- audit steps: one summary block each, counts match, axiom request sequence exact ------
    for n, depth in AUDIT_DEPTH_MIN.items():
        if n not in counts:
            continue
        t = get(run / (n + '.log'))
        for marker in AUDIT_MARKERS[:depth]:
            need(len(re.findall('^' + re.escape(marker), t, re.M)) == 1,
                 n + ': expected exactly one ' + marker)
        need('sorryAx' not in t, n + ': sorryAx in audit')
        mods = re.findall(r'^\[module\] (\S+)$', t, re.M)
        need(len(mods) == len(set(mods)), n + ': repeated module header')
        mm = re.search(r'^SG-AUDIT PASS: (\d+) SingularityLab modules.*?\((\d+) public listed\)', t, re.M)
        entries = re.findall(r'^\[(SingularityLab[^\]]*)\] (\w+) (\S+) :\n(.*?)\n  elisions: (.*?)\n  axioms: (.*?)\n(?=\[|SG-)', t, re.M | re.S)
        need(mm is not None, n + ': missing parseable audit summary')
        if mm:
            need(len(mods) == int(mm[1]), n + ': module header count differs from summary')
            need(len(entries) == int(mm[2]), n + ': public entry count differs from summary')
        cmds = re.findall(r'^\$ (.*)$', (run / (n + '.log')).read_text(), re.M)
        # SG-11R: a repair round keeps its own `<phase>R` audit (audit/SG11RAudit.lean) rather than
        # reusing the superseded phase audit, so the R suffix is part of the convention.  The class
        # is optional and matches exactly one component: every pre-SG-11R run resolves to the same
        # single name as before (checked against all runs in logs/), and a name that is not
        # `<SG|digits>[R]Audit.lean` (SG11RImportControl, SG11RExpected, SingularityLabAudit) still
        # does not resolve.
        src = re.findall(r'audit/(SG\d+R?Audit\.lean)', cmds[0] if cmds else '')
        if len(src) == 1:
            source = get(project / 'audit' / src[0])
            requests = re.findall(r'^#print axioms (\S+)', source, re.M)
            outputs = re.findall(r"^'([^']+)' depends on axioms:", t, re.M)
            need(outputs == requests, n + ': #print axioms output is not one exact request sequence')
            evidence[n + '_axiom_requests'] = len(requests)
            evidence[n + '_axiom_outputs'] = len(outputs)
        else:
            failures.append(n + ': cannot resolve audit source from command')

    # ---- closure, elaboration, summary, source snapshots -------------------------------------
    closure = get(run / 'closure.txt').splitlines()
    expected = {'SingularityLab', *(
        p.relative_to(project).with_suffix('').as_posix().replace('/', '.')
        for p in (project / 'SingularityLab').rglob('*.lean'))}
    need(len(closure) == len(set(closure)) and set(closure) == expected,
         'closure differs from all project module source paths')
    elab_names = [n[len('elab_'):] for n in names if n.startswith('elab_')]
    need(len(elab_names) == len(closure) and set(elab_names) == set(closure),
         'elaboration rows are not exactly one per closure module')
    retained = {p.stem[len('elab_'):] for p in run.glob('elab_*.log')}
    need(retained == set(closure), 'retained elaboration log coverage differs from closure')
    summary = get(run / 'module_elab_summary.txt').splitlines()
    need(len(summary) == len(closure) and [l.split()[0] for l in summary] == closure,
         'module elaboration summary is not one ordered row per module')
    primary = get(run / 'audit.log')
    need(set(re.findall(r'^\[module\] (\S+)$', primary, re.M)) == set(closure),
         'primary audit does not cover exactly the project closure')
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
    need(get(run / 'VERDICT.txt').strip() == 'RUN VERDICT: PASS', 'run does not have a PASS verdict')

    evidence.update({
        'closure_modules': len(closure), 'elaboration_rows': len(elab_names),
        'elaboration_log_files': len(retained), 'summary_rows': len(summary),
        'source_checksum_paths': len(listed),
        'run_id': run_id.group(1) if run_id else None,
        'failures': failures,
        'verdict': 'PASS' if not failures else 'FAIL',
        'scope': 'transcript structure and byte coverage only; not an independent Lean rerun',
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
