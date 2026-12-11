#!/usr/bin/env python3
"""Read-only structure/current-byte check, NOT another Lean rerun.
The report is new and outside the completed run.
"""
from datetime import datetime
from pathlib import Path
import collections
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
sys.dont_write_bytecode = True

STEPS = [
    'source_binding_pre', 'toolchain_pre', 'lexical_scan', 'iso_clone', 'iso_packages',
    'iso_binding_pre', 'iso_nobuild_mathlib', 'iso_cold_state', 'iso_lake_build',
    'iso_build_facts', 'iso_primary_check', 'iso_primary_dependencies', 'iso_a3_repair', 'iso_goal_witness',
    'iso_bounce_goal', 'iso_tidal_consumer', 'iso_tidal_dependencies', 'iso_global_audit', 'iso_global_audit_facts', 'neg_null_chord',
    'neg_weighted', 'neg_false_dep', 'neg_sorry_axiom', 'neg_kernel_build',
    'neg_kernel_check', 'iso_leanchecker_fresh', 'iso_tree_clean',
    'source_binding_end', 'iso_binding_end', 'dependencies_end', 'toolchain_end',
]
READINESS_REPORT = 'notes/SG_TIDAL_FINAL_READINESS_20261125.md'
READINESS_ARTIFACTS = ['notes/SG_TIDAL_STAGE44_REPORT_20261125.md', 'logs/tidal_stage44_public_declarations_20261125.json', 'notes/SG_TIDAL_N_FROZEN_C2_20261125.md', 'notes/SG_TIDAL_G1_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md', 'notes/SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md', 'logs/tidal_literature_stage44_provenance_20261125.json', 'logs/tidal_g2_stage44_allline_independent_review_20261125.md', 'logs/tidal_g2_stage44_allline_review_snapshot_20261125.json', 'logs/tidal_g2_stage44_allline_review_readback_20261125.json', 'notes/SG_TIDAL_STAGE45_REPORT_20261125.md', 'logs/tidal_stage45_public_declarations_20261125.json', 'logs/tidal_g123_stage45_independent_review_20261125.md', 'logs/tidal_g123_stage45_independent_review_20261125_snapshot.json', 'logs/tidal_g123_stage45_independent_review_20261125_readback.json']
FINAL_CONSUMERS = ['audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean']
FROZEN_N_SOURCE = 'SingularityLab/Geometry/C2TidalHPBranchTotal.lean'
FROZEN_N_SHA256 = '19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f'
MATHEMATICAL_GATE = 'invoking_root_has_accepted_G1_G2_G3_math_and_independent_review'

NEGS = {
    'null_chord': [r'SG36NegNullChord\.lean:\d+:\d+: error: unsolved goals', r'(?m)^⊢ False$'],
    'weighted': [r'SG36NegWeighted\.lean:\d+:\d+: error: unsolved goals', r'(?m)^⊢ False$'],
    'false_dep': [r'SG36-NEGDEP true edge reached: true',
                  r'SG36NegFalseDep\.lean:\d+:\d+: error: SG36-NEGDEP false edge not reached'],
    'sorry_axiom': [r'SG36NegSorryAxiom\.lean:\d+:\d+: error: SG36-NEGAX nonstandard axiom: \[sorryAx\]'],
    'kernel_check': [r'leanchecker found a problem in SG36NegKernel',
        r"\(kernel\) declaration type mismatch, 'SG36Neg\.bad' has type\s+True\s+but it is expected to have type\s+False"],
}
INFRA = re.compile(r'unknown (?:identifier|namespace|constant|module)|object file|failed to read|'
                   r'incompatible header|permission denied|command not found|no such file|'
                   r'failed to synthesize|failed to fetch|could not resolve|out of memory|'
                   r'stack overflow|maximum recursion depth|maximum number of heartbeats', re.I)
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    value = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b''):
            value.update(block)
    return value.hexdigest()


def inspect(project, run):
    failures, facts = [], {}
    def need(ok, message):
        if not ok:
            failures.append(message)
    def read(path):
        if not path.is_file():
            failures.append('missing artifact: ' + str(path)); return ''
        return path.read_text(errors='replace')
    def load(path):
        try:
            return json.loads(read(path))
        except (ValueError, TypeError):
            failures.append('invalid JSON: ' + str(path)); return {}
    def git(tree, *args):
        try:
            return subprocess.check_output(['git', *args], cwd=tree, text=True,
                                           stderr=subprocess.STDOUT).strip()
        except (OSError, subprocess.CalledProcessError) as exc:
            failures.append('git check failed: ' + str(exc)); return ''
    info = read(run / 'RUN_INFO.txt')
    fields = dict(re.findall(r'^([A-Za-z_]+)=(.*)$', info, re.M))
    version, run_id, wrapper = fields.get('verified_commit_V', ''), fields.get('run_id'), fields.get('wrapper_pid')
    need(bool(re.fullmatch('[0-9a-f]{40}', version)), 'V is not explicit 40 lowercase hex')
    need(version == fields.get('git_head'), 'initial HEAD differs from V')
    need(run_id and wrapper and wrapper.isdigit(), 'missing run id/wrapper PID')
    need(fields.get('mathematical_gate') == 'invoking_root_has_accepted_G1_G2_G3_math_and_independent_review',
         'missing invoking-root semantic gate record')
    isolated = Path(fields.get('isolated_dir', '/MISSING-ISOLATED-DIRECTORY'))
    need(isolated.is_absolute(), 'isolated directory is not absolute')
    need(isolated == project / '.lake' / ('tidal-final-isolated-' + run.name),
         'isolated directory is not the fixed project-local path')
    need((project / '.lake').resolve() == project / '.lake' and
         isolated.parent.resolve() == project / '.lake', 'isolated path escapes physical project .lake')
    need(fields.get('project') == str(project), 'project root differs from invocation')
    table = read(run / 'EXIT_CODES.txt').splitlines()
    rows = [re.fullmatch(r'(\S+) exit=(\d+) expected=(\d+) (.*)', line) for line in table]
    need(all(rows), 'malformed exit table row')
    names = [m[1] for m in rows if m]
    need(names == STEPS, 'step list is not exactly the final full validation list')
    need(all(m and (m[2],m[3],m[4]) == ('0', '0', 'OK') for m in rows), 'nonzero/unexpected step result')
    need(all(count == 1 for count in collections.Counter(names).values()), 'duplicate step')
    manifests = [line.split('\t') for line in read(run / 'STEP_MANIFEST.tsv').splitlines()]
    need(len(manifests) == len(STEPS), 'wrong step manifest row count')
    need(all(len(row) == 8 for row in manifests), 'manifest row not eight fields')
    try:
        run_start = datetime.fromisoformat(read(run / 'STARTED').strip())
        run_end = datetime.fromisoformat(read(run / 'FINISHED').strip())
        need(run_start <= run_end, 'run ends before start')
    except ValueError:
        failures.append('invalid run timestamps'); run_start = run_end = None
    logs = {}
    last_end = None
    for index, name in enumerate(STEPS):
        text = read(run / (name + '.log'))
        logs[name] = text
        argv = re.findall(r'^\$ (.*)$', text, re.M)
        starts = re.findall(r'^# started (.*)$', text, re.M)
        ends = re.findall(r'^# exit=(\d+) expected=(\d+) finished (.*)$', text, re.M)
        need(len(argv) == len(starts) == len(ends) == 1, name + ': wrong argv/start/end count')
        if index < len(manifests) and len(manifests[index]) == 8:
            row = manifests[index]
            need(row[0] == str(index + 1) and row[1] == name, name + ': ordinal/name mismatch')
            need(row[3] == run_id and row[4] == wrapper, name + ': run/wrapper mismatch')
            need(row[5].isdigit() and int(row[5]) > 0, name + ': missing command PID')
            need(row[6] == '0', name + ': nonzero real manifest rc')
            if argv:
                need(row[2] == argv[0], name + ': argv manifest/header mismatch')
            if starts and ends:
                need(row[7] == starts[0] + ' -> ' + ends[0][2], name + ': time manifest mismatch')
        if ends:
            need(ends[0][:2] == ('0', '0'), name + ': nonzero real log trailer')
        if starts and ends and run_start and run_end:
            try:
                start, end = datetime.fromisoformat(starts[0]), datetime.fromisoformat(ends[0][2])
                need(run_start <= start <= end <= run_end, name + ': timestamps outside run')
                need(last_end is None or last_end <= start, name + ': nonserial step')
                last_end = end
            except ValueError:
                failures.append(name + ': invalid step time')
        need(not re.search(r'(^|: )error', text, re.M), name + ': unexpected positive-step diagnostic')
    fresh = logs.get('iso_leanchecker_fresh', '')
    need('lake env leanchecker --fresh SingularityLab ' in fresh, 'fresh whole-root command missing')
    fresh_body = '\n'.join(line for line in fresh.splitlines()
                          if not line.startswith(('$ ', '# started ', '# exit=')))
    need(not fresh_body.strip(), 'fresh replay body is not empty for the locked checker')
    need('lake build --no-build Mathlib ' in logs.get('iso_nobuild_mathlib', ''), 'no-build dependency guard missing')
    need('ISOLATED COLD PROJECT STATE PASS' in logs.get('iso_cold_state', ''), 'no cold-state evidence')
    need("'SG36Neg.bad' does not depend on any axioms" in logs.get('neg_kernel_build', ''),
         'negative kernel object was not built with the axiom-free false declaration')
    for kind, patterns in NEGS.items():
        record = load(run / ('neg_' + kind + '.json'))
        raw_path = run / ('negout_' + kind + '.txt')
        raw = read(raw_path)
        need(isinstance(record.get('actual_nonzero_rc'), int) and record.get('actual_nonzero_rc', 0) > 0,
             kind + ': no real nonzero command exit')
        need(record.get('pass') is True and record.get('infrastructure_failure') is False,
             kind + ': negative reason gate did not pass')
        need(record.get('required_patterns') == patterns, kind + ': required reason changed')
        need(all(re.search(pattern, raw, re.S if kind == 'kernel_check' else 0) for pattern in patterns),
             kind + ': exact failure reason absent in retained raw output')
        need(not INFRA.search(raw), kind + ': infrastructure failure')
        need(raw_path.is_file() and digest(raw_path) == record.get('raw_output_sha256'),
             kind + ': retained output hash mismatch')
        need('EXPECTED-FAIL PASS ' + kind in logs.get('neg_' + kind, ''), kind + ': wrapper did not pass')
    contract = load(run / 'RUN_CONTRACT.json')
    need(contract.get('schema') == 'SG_TIDAL_FINAL_V_31_STEPS_V1', 'wrong final run contract schema')
    need(contract.get('V') == version, 'contract V differs')
    need(contract.get('mathematical_gate') == MATHEMATICAL_GATE, 'contract mathematical gate differs')
    need(contract.get('readiness_report') == READINESS_REPORT, 'contract readiness report differs')
    need(contract.get('final_consumers') == FINAL_CONSUMERS, 'contract new consumers differ')
    need(contract.get('readiness_artifacts') == READINESS_ARTIFACTS, 'contract readiness artifacts differ')
    need(contract.get('frozen_N_source') == FROZEN_N_SOURCE and contract.get('frozen_N_sha256') == FROZEN_N_SHA256,
         'contract frozen N differs')
    need('lake env lean -DautoImplicit=false audit/TidalFinalGoalCheck.lean ' in logs.get('iso_tidal_consumer',''),
         'new only-root G1/G2/G3 consumer command missing')
    need('lake env lean -DautoImplicit=false audit/TidalFinalDependencies.lean ' in logs.get('iso_tidal_dependencies',''),
         'new actual proof-dependency consumer command missing')
    for name in [READINESS_REPORT, *READINESS_ARTIFACTS, *FINAL_CONSUMERS]:
        need(contract.get('bound_artifact_sha256',{}).get(name) == digest(project / name),
             'current bound readiness/consumer artifact mismatch: ' + name)
    for tree in [project, isolated / 'tree']:
        need(digest(tree / FROZEN_N_SOURCE) == FROZEN_N_SHA256, 'CURRENT formal frozen N source changed')
        spec = importlib.util.spec_from_file_location('tidal_final_readonly_tokenizer', tree / 'scripts/lean_source_scan.py')
        scanner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(scanner)
        for name in FINAL_CONSUMERS:
            body = scanner.blank(read(tree / name))
            imports = re.findall(r'^\s*(?:public\s+)?import\s+(.+)$', body, re.M)
            need(imports == ['SingularityLab'], 'CURRENT consumer imports more than root: ' + name)
    binding = load(run / 'BINDING.json')
    need(binding.get('V') == version, 'binding V differs')
    need(binding.get('readiness_report') == READINESS_REPORT, 'binding readiness differs')
    pre = read(run / 'sources_pre.sha256')
    for name in ['sources_post.sha256', 'sources_end.sha256', 'iso_sources_pre.sha256',
                 'iso_sources_end.sha256', 'iso_sources_post.sha256']:
        need(read(run / name) == pre, 'source snapshot mismatch: ' + name)
    source_paths = read(run / 'SOURCE_PATHS.txt').splitlines()
    selected = git(project, 'ls-tree', '-r', '--name-only', version).splitlines()
    ready = binding.get('readiness_report', '')
    expected_paths = sorted(name for name in selected if name.startswith(
        ('SingularityLab/', 'audit/', 'scripts/', 'review/sg36/negctl/')) or name in {
            'SingularityLab.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'CLAUDE.md', 'AGENTS.md', ready}
        or name in READINESS_ARTIFACTS)
    need(source_paths == expected_paths, 'source path set omits tracked production/audit/scripts/fixtures/environment')
    parsed = [line.split('  ', 1) for line in pre.splitlines()]
    need(all(len(row) == 2 and re.fullmatch('[0-9a-f]{64}', row[0]) for row in parsed), 'malformed SHA source manifest')
    need([row[1] for row in parsed if len(row) == 2] == source_paths, 'path set differs from SHA manifest')
    for sha, name in (row for row in parsed if len(row) == 2):
        relative = Path(name)
        need(not relative.is_absolute() and '..' not in relative.parts, 'unsafe SHA source path')
        for tree in [project, isolated / 'tree']:
            path = tree / relative
            need(path.is_file() and not path.is_symlink() and digest(path) == sha,
                 'CURRENT source bytes differ: ' + str(path))
    need(binding.get('source_count') == len(source_paths), 'wrong source count')
    need(hashlib.sha256(pre.encode()).hexdigest() == binding.get('source_manifest_sha256'), 'wrong manifest SHA')
    for sha, name in (row for row in parsed if len(row) == 2):
        try:
            committed = subprocess.check_output(['git', 'show', version + ':' + name], cwd=project)
            need(hashlib.sha256(committed).hexdigest() == sha, 'manifest source is not the V blob: ' + name)
        except subprocess.CalledProcessError:
            failures.append('source not tracked at V: ' + name)
    for tree in [project, isolated / 'tree']:
        need(git(tree, 'rev-parse', 'HEAD') == version, 'CURRENT HEAD differs from V: ' + str(tree))
    need(not git(isolated / 'tree', 'status', '--porcelain'), 'isolated tree no longer clean')
    need(not git(isolated / 'tree', 'remote'), 'isolated remote present')
    build = load(run / 'BUILD_FACTS.json')
    need(build.get('mathlib_built') == 0 and build.get('cold_build') and build.get('complete'),
         'build facts do not show cold root build without Mathlib rebuild')
    need(build.get('root_source_closure_count', 0) > 0, 'root import closure empty')
    need('BUILD FACTS PASS MathlibBuilt=0' in logs.get('iso_build_facts', ''), 'build-facts step marker missing')
    cache = load(run / 'PACKAGE_COPY.json')
    need(cache.get('physical_copy') is True and cache.get('shared_source_inodes') == [], 'cache copy not physical')
    locked_packages = json.loads(read(project / 'lake-manifest.json'))['packages']
    expected_revs = {p['name']: p['rev'] for p in locked_packages}
    need(expected_revs.get('mathlib') == '0df444a360eaa60ab8c11dca51a86af692955474', 'fixed Mathlib lock changed')
    need({p['name']:p['rev'] for p in cache.get('packages', [])} == expected_revs, 'copy package revisions do not match lock')
    for name, rev in expected_revs.items():
        need(bool(re.fullmatch(r'[A-Za-z0-9_]+', name)), 'unsafe package name')
        for tree in [project, isolated / 'tree']:
            package = tree / '.lake/packages' / name
            need((package / '.git').is_dir() and not (package / '.git/objects/info/alternates').exists(),
                 'CURRENT package git storage is not isolated/pinned: ' + str(package))
            need(git(package, 'rev-parse', 'HEAD') == rev, 'CURRENT package revision differs: ' + str(package))
    full_source = read(run / 'dependencies_source_full.tsv')
    need(full_source == read(run / 'dependencies_iso_full.tsv'), 'physical-copy full checksums differ')
    need(hashlib.sha256(full_source.encode()).hexdigest() == cache.get('full_copy_sha256'), 'cache full-copy SHA differs')
    before_cache = read(run / 'dependencies_immutable_pre.tsv')
    need(before_cache == read(run / 'dependencies_source_post.tsv') == read(run / 'dependencies_iso_post.tsv'),
         'dependency source/proof artifacts changed')
    need(read(run / 'project_objects_pre_fresh.tsv') == read(run / 'project_objects_post_fresh.tsv'),
         'project proof objects changed across fresh run')
    for row in full_source.splitlines():
        pieces = row.split('\t', 2)
        if len(pieces) != 3:
            failures.append('invalid full cache row'); continue
        kind, sha, name = pieces
        source = project / '.lake/packages' / name
        copied = isolated / 'tree/.lake/packages' / name
        if kind == 'file' and source.is_file() and copied.is_file():
            a, b = source.stat(), copied.stat()
            need((a.st_dev,a.st_ino) != (b.st_dev,b.st_ino), 'CURRENT shared cache inode: ' + name)
        if kind == 'symlink':
            need(copied.is_symlink() and not Path(os.readlink(copied)).is_absolute() and
                 copied.resolve().is_relative_to((isolated / 'tree/.lake/packages').resolve()),
                 'CURRENT cache symlink escapes isolated tree: ' + name)
    for row in before_cache.splitlines():
        pieces = row.split('\t', 2)
        if len(pieces) != 3:
            failures.append('invalid immutable cache row'); continue
        kind, sha, name = pieces
        for base in [project / '.lake/packages', isolated / 'tree/.lake/packages']:
            path = base / name
            if kind == 'file':
                need(path.is_file() and digest(path) == sha, 'CURRENT immutable dependency mismatch: ' + str(path))
    for row in read(run / 'project_objects_pre_fresh.tsv').splitlines():
        sha, name = row.split('  ', 1)
        path = isolated / 'tree/.lake/build/lib/lean' / name
        need(path.is_file() and not path.is_symlink() and digest(path) == sha, 'CURRENT project object mismatch: ' + name)
    tool_pre, tool_post = load(run / 'TOOLCHAIN_PRE.json'), load(run / 'TOOLCHAIN_POST.json')
    need(tool_pre.get('lock') == tool_post.get('lock') == 'leanprover/lean4:v4.33.1', 'toolchain lock mismatch')
    need(tool_pre.get('tools') == tool_post.get('tools'), 'toolchain pre/post binaries differ')
    for tool in tool_pre.get('tools', {}).values():
        path = Path(tool['path'])
        need(path.is_file() and digest(path) == tool['sha256'], 'CURRENT toolchain binary changed')
    audit = read(run / 'iso_global_audit.log')
    summaries = re.findall(r'SG-AUDIT PASS: (\d+) constants checked \((\d+) public listed\); '
                           r'every axiom closure ⊆ \[([^]]*)\]', audit, re.S)
    need(len(summaries) == 1, 'global actual axiom audit summary missing')
    if summaries:
        count, public, allowed = summaries[0]
        declarations = re.findall(r'^\[SingularityLab[^]]*\] (?:theorem|def|opaque|other) ', audit, re.M)
        axiom_rows = re.findall(r'^  axioms: \[([^]]*)\]', audit, re.M)
        need(len(declarations) == len(axiom_rows) == int(public), 'actual public audit declaration/axiom counts differ')
        need(set(re.findall(r'[A-Za-z_.]+', allowed)) == STANDARD, 'global allowed set not standard three')
        need(all(set(re.findall(r'[A-Za-z_.]+', row)) <= STANDARD for row in axiom_rows),
             'nonstandard axiom in actual constant table')
        need('SG-AUDIT-LOCAL PASS:' in audit and 'SG-AUDIT FAIL' not in audit and 'SG-AUDIT-LOCAL FAIL' not in audit,
             'actual local/global axiom gate failed')
        audit_facts = load(run / 'GLOBAL_AUDIT_FACTS.json')
        need(audit_facts.get('constants') == int(count) and audit_facts.get('public') == int(public), 'audit facts counts differ')
        need(audit_facts.get('actual_global_log_sha256') == digest(run / 'iso_global_audit.log'), 'global audit log SHA differs')
        facts['actual_constants'] = int(count)
        facts['actual_public_constants'] = int(public)
    need(read(run / 'RUN_VERDICT.txt') == 'main_rc=0\nsteps_fail=0\ncomplete_step_list=1\n', 'run did not finish all steps successfully')
    facts.update({'scope': 'new G1/G2/G3 formal structure/current byte identity only; actual isolated/fresh commands are new recorded steps; literature readiness is not inferred',
        'V': version, 'run_id': run_id, 'step_count': len(names), 'source_count': len(source_paths),
        'source_manifest_sha256': hashlib.sha256(pre.encode()).hexdigest(),
        'pass': not failures, 'failures': failures})
    return facts


if __name__ == '__main__':
    project, run, report = (Path(item).resolve() for item in sys.argv[1:])
    if report.is_relative_to(run):
        raise SystemExit('integrity report must be outside the closed run')
    try:
        result = inspect(project, run)
    except Exception as exc:
        result = {'pass': False, 'failures': ['checker exception: ' + type(exc).__name__ + ': ' + str(exc)]}
    with report.open('x') as handle:
        json.dump(result, handle, ensure_ascii=False, indent=2, sort_keys=True)
        handle.write('\n')
    print(json.dumps(result, ensure_ascii=False))
    sys.exit(0 if result.get('pass') else 1)
