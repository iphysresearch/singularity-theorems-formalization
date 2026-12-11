#!/usr/bin/env python3
"""Support for final isolated validation. All writes belong to a new
exclusive run or a new isolated clone; original caches are only read.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
sys.dont_write_bytecode = True

MATHLIB_REV = '0df444a360eaa60ab8c11dca51a86af692955474'
TOOLCHAIN = 'leanprover/lean4:v4.33.1'
POSITIVE_AUDITS = [
    'audit/C2HP1970PrimaryCheck.lean', 'audit/C2HP1970PrimaryDependencyCheck.lean',
    'audit/C2A3RepairCheck.lean',
    'audit/P07PlusGoalWitnessCheck.lean', 'audit/BounceWindowGoalCheck.lean',
    'audit/SingularityLabAudit.lean',
    'audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean',
]
READINESS_REPORT = 'notes/SG_TIDAL_FINAL_READINESS_20261125.md'
READINESS_ARTIFACTS = ['notes/SG_TIDAL_STAGE44_REPORT_20261125.md', 'logs/tidal_stage44_public_declarations_20261125.json', 'notes/SG_TIDAL_N_FROZEN_C2_20261125.md', 'notes/SG_TIDAL_G1_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md', 'notes/SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md', 'logs/tidal_literature_stage44_provenance_20261125.json', 'logs/tidal_g2_stage44_allline_independent_review_20261125.md', 'logs/tidal_g2_stage44_allline_review_snapshot_20261125.json', 'logs/tidal_g2_stage44_allline_review_readback_20261125.json', 'notes/SG_TIDAL_STAGE45_REPORT_20261125.md', 'logs/tidal_stage45_public_declarations_20261125.json', 'logs/tidal_g123_stage45_independent_review_20261125.md', 'logs/tidal_g123_stage45_independent_review_20261125_snapshot.json', 'logs/tidal_g123_stage45_independent_review_20261125_readback.json']
FINAL_CONSUMERS = ['audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean']
FROZEN_N_SOURCE = 'SingularityLab/Geometry/C2TidalHPBranchTotal.lean'
FROZEN_N_SHA256 = '19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f'
MATHEMATICAL_GATE = 'invoking_root_has_accepted_G1_G2_G3_math_and_independent_review'

NEGS = {
    'null_chord': ('SG36NegNullChord.lean', [
        r'SG36NegNullChord\.lean:\d+:\d+: error: unsolved goals', r'(?m)^⊢ False$']),
    'weighted': ('SG36NegWeighted.lean', [
        r'SG36NegWeighted\.lean:\d+:\d+: error: unsolved goals', r'(?m)^⊢ False$']),
    'false_dep': ('SG36NegFalseDep.lean', [
        r'SG36-NEGDEP true edge reached: true',
        r'SG36NegFalseDep\.lean:\d+:\d+: error: SG36-NEGDEP false edge not reached']),
    'sorry_axiom': ('SG36NegSorryAxiom.lean', [
        r'SG36NegSorryAxiom\.lean:\d+:\d+: error: SG36-NEGAX nonstandard axiom: \[sorryAx\]']),
    'kernel_check': ('SG36NegKernel.lean', [
        r"leanchecker found a problem in SG36NegKernel",
        r"\(kernel\) declaration type mismatch, 'SG36Neg\.bad' has type\s+True\s+but it is expected to have type\s+False"]),
}
INFRA = re.compile(r'unknown (?:identifier|namespace|constant|module)|object file|failed to read|'
                   r'incompatible header|permission denied|command not found|no such file|'
                   r'failed to synthesize|failed to fetch|could not resolve|out of memory|'
                   r'stack overflow|maximum recursion depth|maximum number of heartbeats', re.I)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def out(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True, stderr=subprocess.STDOUT).strip()


def git(tree, *arguments):
    return out(['git', *arguments], tree)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def write_x(path, value):
    with path.open('x') as handle:
        handle.write(value)


def json_x(path, value):
    write_x(path, json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + '\n')


def safe_relative(name):
    path = Path(name)
    require(not path.is_absolute() and '..' not in path.parts and '\n' not in name and '\t' not in name,
            'unsafe relative evidence/source path: ' + name)
    return path


def source_paths(tree, version, readiness):
    paths = git(tree, 'ls-tree', '-r', '--name-only', version).splitlines()
    selected = []
    for name in paths:
        if name.startswith(('SingularityLab/', 'audit/', 'scripts/', 'review/sg36/negctl/')) or name in {
            'SingularityLab.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
            'CLAUDE.md', 'AGENTS.md', readiness,
        }:
            selected.append(name)
    require(readiness == READINESS_REPORT, 'wrong G1/G2/G3 readiness report')
    for name in READINESS_ARTIFACTS:
        safe_relative(name)
        require(name in paths, 'readiness artifact is not tracked at V: ' + name)
        if name not in selected:
            selected.append(name)
    require(readiness in selected, 'readiness report is not tracked at V')
    for mandatory in POSITIVE_AUDITS + ['scripts/sg_tidal_final_verify.sh',
            'scripts/sg_tidal_final_support.py', 'scripts/sg_tidal_final_integrity.py']:
        require(mandatory in selected, 'missing committed final consumer/validator: ' + mandatory)
    return sorted(selected)


def snapshot(tree, version, run, target):
    names = (run / 'SOURCE_PATHS.txt').read_text().splitlines()
    rows = []
    for name in names:
        path = tree / safe_relative(name)
        sha = digest(path) if path.is_file() and not path.is_symlink() else 'MISSING_OR_SYMLINK'
        rows.append(sha + '  ' + name)
    text = '\n'.join(rows) + '\n'
    write_x(run / target, text)
    require(git(tree, 'rev-parse', 'HEAD') == version, 'current HEAD is not V')
    require(text == (run / 'sources_pre.sha256').read_text(), 'source snapshot differs from pre')
    print('SOURCE SNAPSHOT PASS', target, len(rows), hashlib.sha256(text.encode()).hexdigest())


def bind_pre(tree, version, run, readiness):
    safe_relative(readiness)
    require(re.fullmatch('[0-9a-f]{40}', version), 'V must be explicit 40 lowercase hex')
    require(git(tree, 'rev-parse', 'HEAD') == version, 'HEAD is not V')
    paths = source_paths(tree, version, readiness)
    extras = git(tree, 'ls-files', '--others', '--exclude-standard', '--',
                 'SingularityLab', 'audit', 'scripts', 'SingularityLab.lean').splitlines()
    require(not [p for p in extras if p.endswith('.lean') or
                 (p.startswith('scripts/') and p.endswith(('.py', '.sh')))],
            'untracked production/audit/validator source present')
    rows = []
    for name in paths:
        path = tree / safe_relative(name)
        require(path.is_file() and not path.is_symlink(), 'nonregular committed source: ' + name)
        data = path.read_bytes()
        committed = subprocess.check_output(['git', 'show', version + ':' + name], cwd=tree)
        require(data == committed, 'source bytes differ from V: ' + name)
        rows.append(hashlib.sha256(data).hexdigest() + '  ' + name)
    spec = importlib.util.spec_from_file_location('tidal_final_source_tokenizer', tree / 'scripts/lean_source_scan.py')
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    for name in FINAL_CONSUMERS:
        body = scanner.blank((tree / name).read_text())
        imports = re.findall(r'^\s*(?:public\s+)?import\s+(.+)$', body, re.M)
        require(imports == ['SingularityLab'], 'final consumer must import only SingularityLab: ' + name)
    require(digest(tree / FROZEN_N_SOURCE) == FROZEN_N_SHA256, 'formal frozen N source changed')
    json_x(run / 'RUN_CONTRACT.json', {
        'schema': 'SG_TIDAL_FINAL_V_31_STEPS_V1', 'V': version,
        'mathematical_gate': MATHEMATICAL_GATE, 'readiness_report': readiness,
        'final_consumers': FINAL_CONSUMERS,
        'readiness_artifacts': READINESS_ARTIFACTS,
        'bound_artifact_sha256': {name:digest(tree / name) for name in [readiness, *READINESS_ARTIFACTS, *FINAL_CONSUMERS]},
        'frozen_N_source': FROZEN_N_SOURCE, 'frozen_N_sha256': FROZEN_N_SHA256,
        'scope': 'new formal isolated/fresh evidence only; literature status is not inferred or silently closed'})
    write_x(run / 'SOURCE_PATHS.txt', '\n'.join(paths) + '\n')
    write_x(run / 'sources_pre.sha256', '\n'.join(rows) + '\n')
    json_x(run / 'BINDING.json', {'V': version, 'source_count': len(paths),
        'source_manifest_sha256': digest(run / 'sources_pre.sha256'),
        'readiness_report': readiness, 'readiness_sha256': digest(tree / readiness),
        'semantic_gate_scope': 'invoking root accepted mathematical readiness; script does not infer it'})
    print('SOURCE BINDING PASS', version, len(paths))


def package_revisions(tree):
    manifest = json.loads((tree / 'lake-manifest.json').read_text())
    require(manifest['packagesDir'] == '.lake/packages', 'unexpected package directory')
    results = []
    for package in manifest['packages']:
        name = package['name']
        require(re.fullmatch(r'[A-Za-z0-9_]+', name), 'unsafe package name')
        folder = tree / '.lake/packages' / name
        require((folder / '.git').is_dir(), 'package git directory missing or externally linked: ' + name)
        require(not (folder / '.git/objects/info/alternates').exists(), 'external git alternates: ' + name)
        rev = git(folder, 'rev-parse', 'HEAD')
        require(rev == package['rev'], 'package revision differs from locked manifest: ' + name)
        require(subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=folder).returncode == 0,
                'tracked package source differs from locked revision: ' + name)
        if name == 'mathlib':
            require(rev == MATHLIB_REV, 'Mathlib is not the fixed revision')
        results.append({'name': name, 'rev': rev})
    require(any(item['name'] == 'mathlib' for item in results), 'Mathlib package missing')
    return results


def immutable_cache_path(relative):
    name = relative.name
    return name.endswith(('.lean', '.ilean', '.ir', '.o', '.so')) or bool(re.search(r'\.olean(?:\.(?:private|server))?$', name)) or name in {
        'lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean',
    }


def cache_manifest(base, immutable=False):
    rows = []
    for parent, directories, files in os.walk(base, followlinks=False):
        candidates = files + [name for name in directories if (Path(parent) / name).is_symlink()]
        for name in candidates:
            path = Path(parent) / name
            relative = path.relative_to(base)
            if immutable and not immutable_cache_path(relative):
                continue
            safe_relative(str(relative))
            if path.is_symlink():
                sha = hashlib.sha256(b'SYMLINK\0' + os.readlink(path).encode()).hexdigest()
                rows.append('symlink\t' + sha + '\t' + str(relative))
            elif path.is_file():
                rows.append('file\t' + digest(path) + '\t' + str(relative))
            else:
                raise RuntimeError('nonregular cache entry: ' + str(relative))
    return '\n'.join(sorted(rows)) + '\n'


def clone(tree, isolated, version):
    require(tree.resolve() == tree, 'project must be its physical path')
    require((tree / '.lake').resolve() == tree / '.lake', 'project .lake symlink escape')
    require(isolated.parent == tree / '.lake' and isolated.parent.resolve() == tree / '.lake'
            and isolated.name.startswith('tidal-final-isolated-'), 'isolated clone must stay inside project .lake')
    isolated.mkdir()  # exclusive; never remove or reuse an old isolated tree
    subprocess.run(['git', 'clone', '-q', '--no-hardlinks', '--no-checkout', str(tree),
                    str(isolated / 'tree')], check=True)
    destination = isolated / 'tree'
    subprocess.run(['git', 'checkout', '-q', '--detach', version], cwd=destination, check=True)
    subprocess.run(['git', 'remote', 'remove', 'origin'], cwd=destination, check=True)
    require(git(destination, 'rev-parse', 'HEAD') == version, 'isolated HEAD differs from V')
    require(not git(destination, 'remote'), 'isolated remotes remain')
    require(not (destination / '.git/objects/info/alternates').exists(), 'isolated git object alternates remain')
    require(not (destination / '.lake').exists(), 'fresh clone contains project cache')
    print('ISOLATED CLONE PASS', version, 'remotes=0 no_project_cache=true')


def packages(tree, isolated, run):
    source = tree / '.lake/packages'
    destination_tree = isolated / 'tree'
    destination = destination_tree / '.lake/packages'
    revs = package_revisions(tree)
    source_full = cache_manifest(source)
    write_x(run / 'dependencies_source_full.tsv', source_full)
    (destination_tree / '.lake').mkdir()
    # New physical files; no hardlinks to the source and no shared mutable cache.
    subprocess.run(['cp', '-a', '--reflink=never', str(source), str(destination)], check=True)
    require(not (destination_tree / '.lake/build').exists(), 'project build products were copied')
    copied_full = cache_manifest(destination)
    write_x(run / 'dependencies_iso_full.tsv', copied_full)
    require(source_full == copied_full, 'copied dependency bytes differ from source cache')
    hardlinks = []
    symlinks = []
    for row in source_full.splitlines():
        kind, sha, relative = row.split('\t', 2)
        first, second = source / relative, destination / relative
        if kind == 'file':
            a, b = first.stat(), second.stat()
            if (a.st_dev, a.st_ino) == (b.st_dev, b.st_ino):
                hardlinks.append(relative)
        else:
            require(not Path(os.readlink(second)).is_absolute(), 'absolute isolated cache symlink')
            require(second.resolve().is_relative_to(destination.resolve()),
                    'isolated cache symlink escapes copied cache: ' + relative)
            symlinks.append(relative)
    require(not hardlinks, 'source/isolated cache hardlinks remain')
    require(package_revisions(destination_tree) == revs, 'copied package revisions differ')
    before = cache_manifest(source, immutable=True)
    require(before == cache_manifest(destination, immutable=True), 'immutable dependency copy differs')
    write_x(run / 'dependencies_immutable_pre.tsv', before)
    json_x(run / 'PACKAGE_COPY.json', {'packages': revs, 'physical_copy': True,
        'shared_source_inodes': hardlinks, 'internal_symlinks': symlinks,
        'full_copy_sha256': hashlib.sha256(source_full.encode()).hexdigest(),
        'full_entries': len(source_full.splitlines()),
        'immutable_entries': len(before.splitlines()),
        'immutable_scope': 'all Lean sources, package config and compiled olean/private/server/ilean/ir/native objects; trace metadata is not frozen'})
    print('PHYSICAL PACKAGE COPY PASS', len(revs), 'shared_inodes=0 Mathlib_rev=' + MATHLIB_REV)


def dependencies_end(tree, isolated, run):
    before = (run / 'dependencies_immutable_pre.tsv').read_text()
    source_after = cache_manifest(tree / '.lake/packages', immutable=True)
    isolated_after = cache_manifest(isolated / 'tree/.lake/packages', immutable=True)
    write_x(run / 'dependencies_source_post.tsv', source_after)
    write_x(run / 'dependencies_iso_post.tsv', isolated_after)
    require(before == source_after == isolated_after, 'fixed dependency source/proof artifacts changed')
    revs = package_revisions(tree)
    require(revs == package_revisions(isolated / 'tree'), 'final package revision mismatch')
    project_after = project_objects(isolated / 'tree')
    write_x(run / 'project_objects_post_fresh.tsv', project_after)
    require(project_after == (run / 'project_objects_pre_fresh.tsv').read_text(),
            'project proof objects changed during final checks/fresh replay')
    print('DEPENDENCIES UNCHANGED PASS', len(before.splitlines()))


def toolchain(phase, tree, run):
    require((tree / 'lean-toolchain').read_text().strip() == TOOLCHAIN, 'toolchain lock changed')
    tools = {}
    for name in ['lean', 'lake', 'leanchecker']:
        path = Path(out(['elan', 'which', name], tree)).resolve()
        require(path.is_file(), 'toolchain executable missing: ' + name)
        tools[name] = {'path': str(path), 'sha256': digest(path)}
    record = {'lock': TOOLCHAIN, 'tools': tools}
    if phase == 'pre':
        versions = {name: out([tools[name]['path'], '--version'], tree) for name in ['lean', 'lake']}
        require('4.33.1' in versions['lean'], 'wrong actual Lean version')
        record['versions'] = versions
        json_x(run / 'TOOLCHAIN_PRE.json', record)
    else:
        initial = json.loads((run / 'TOOLCHAIN_PRE.json').read_text())
        require(record['lock'] == initial['lock'] and tools == initial['tools'], 'toolchain executable changed')
        json_x(run / 'TOOLCHAIN_POST.json', record)
    print('TOOLCHAIN PASS', phase, TOOLCHAIN)


def lexical(tree):
    command = [sys.executable, '-I', 'scripts/sg_abv_source_scan.py', *POSITIVE_AUDITS]
    subprocess.run([*command, 'audit/C2HP1970GeometricCheck.lean',
                    'audit/C2HP1970CausalCoreCheck.lean'], cwd=tree, check=True)
    print('NEGATIVE FIXTURES EXCLUDED FROM PRODUCTION SCAN: review/sg36/negctl only')


def root_closure(tree):
    spec = importlib.util.spec_from_file_location('sg_source_tokenizer', tree / 'scripts/lean_source_scan.py')
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    pending, reached = ['SingularityLab'], set()
    while pending:
        module = pending.pop()
        if module in reached:
            continue
        reached.add(module)
        path = tree / (module.replace('.', '/') + '.lean')
        require(path.is_file(), 'project import source missing: ' + module)
        source = scanner.blank(path.read_text())
        for line in source.splitlines():
            match = re.match(r'^\s*(?:public\s+)?import\s+(.+)$', line)
            if match:
                for dependency in match.group(1).split():
                    if dependency == 'SingularityLab' or dependency.startswith('SingularityLab.'):
                        pending.append(dependency)
    return reached


def project_objects(tree):
    base = tree / '.lake/build/lib/lean'
    rows = []
    for path in base.rglob('*'):
        if path.is_file() and re.search(r'\.olean(?:\.(?:private|server))?$', path.name):
            require(not path.is_symlink(), 'project proof object symlink')
            rows.append(digest(path) + '  ' + str(path.relative_to(base)))
    return '\n'.join(sorted(rows)) + '\n'


def build_facts(isolated, run):
    tree = isolated / 'tree'
    text = (run / 'iso_lake_build.log').read_text()
    text = re.sub(r'\x1b\[[0-9;]*m', '', text)
    mathlib_built = re.findall(r'\bBuilt\s+Mathlib(?:\.|\b)', text)
    require(not mathlib_built, 'Mathlib was rebuilt (fixed cache rule violated)')
    require(text.count('Build completed successfully') == 1, 'clean root build did not complete')
    require(not re.search(r'(^|: )error', text, re.M), 'root build diagnostics contain an error')
    closure = root_closure(tree)
    built = set(re.findall(r'\bBuilt\s+(SingularityLab(?:\.[A-Za-z0-9_]+)*)', text))
    require(closure <= built, 'cold build omitted source-import closure modules: ' + str(sorted(closure-built)))
    missing = [name for name in closure if not (tree / '.lake/build/lib/lean' /
                                               (name.replace('.', '/') + '.olean')).is_file()]
    require(not missing, 'missing actual root closure objects: ' + str(missing))
    json_x(run / 'BUILD_FACTS.json', {'mathlib_built': len(mathlib_built),
        'root_source_closure_count': len(closure), 'built_project_modules': len(built),
        'root_source_closure': sorted(closure), 'warning_lines': len(re.findall('warning', text, re.I)),
        'cold_build': True, 'complete': True})
    write_x(run / 'project_objects_pre_fresh.tsv', project_objects(tree))
    print('BUILD FACTS PASS MathlibBuilt=0 root_closure=' + str(len(closure)))


def global_audit_facts(run):
    text = (run / 'iso_global_audit.log').read_text()
    matches = re.findall(r'SG-AUDIT PASS: (\d+) constants checked \((\d+) public listed\); '
                         r'every axiom closure ⊆ \[([^]]*)\]', text, re.S)
    require(len(matches) == 1, 'expected one actual global axiom audit summary')
    count, public, axioms = matches[0]
    names = re.findall(r'[A-Za-z_.]+', axioms)
    require(set(names) == {'propext', 'Classical.choice', 'Quot.sound'}, 'wrong allowed axiom set')
    require(0 < int(public) <= int(count), 'invalid actual audit counts')
    require(len(re.findall(r'SG-AUDIT-LOCAL PASS:', text)) == 1, 'audit-local gate missing')
    require('SG-AUDIT FAIL' not in text and 'SG-AUDIT-LOCAL FAIL' not in text, 'audit failure present')
    json_x(run / 'GLOBAL_AUDIT_FACTS.json', {'constants': int(count), 'public': int(public),
        'allowed_axioms': sorted(set(names)), 'actual_global_log_sha256': digest(run / 'iso_global_audit.log')})
    print('GLOBAL AXIOM FACTS PASS constants=' + count + ' public=' + public)


def negative(kind, isolated, run):
    fixture, required = NEGS[kind]
    tree = isolated / 'tree'
    if kind == 'kernel_check':
        command = ['lake', 'env', 'bash', '-c',
                   'LEAN_PATH="$LEAN_PATH:$1" exec leanchecker SG36NegKernel',
                   'abv-negkernel', str(isolated / 'negbuild')]
    else:
        command = ['lake', 'env', 'lean', '-DautoImplicit=false', 'review/sg36/negctl/' + fixture]
    raw = run / ('negout_' + kind + '.txt')
    with raw.open('xb') as handle:
        completed = subprocess.run(command, cwd=tree, stdout=handle, stderr=subprocess.STDOUT)
    text = raw.read_text(errors='replace')
    matched = [bool(re.search(pattern, text, re.S if kind == 'kernel_check' else 0)) for pattern in required]
    infrastructure = bool(INFRA.search(text))
    passed = completed.returncode > 0 and all(matched) and not infrastructure
    json_x(run / ('neg_' + kind + '.json'), {'kind': kind, 'fixture': fixture,
        'argv': command, 'actual_nonzero_rc': completed.returncode, 'raw_output': raw.name,
        'raw_output_sha256': digest(raw), 'required_patterns': required,
        'matched': matched, 'infrastructure_failure': infrastructure, 'pass': passed})
    require(passed, 'negative control failed its real-exit/required-reason/infrastructure gate: ' + kind)
    # Do not copy actual diagnostics into a successful sg_step log.
    print('EXPECTED-FAIL PASS', kind, 'actual_nonzero_rc=' + str(completed.returncode))


def negkernel_build(isolated):
    folder = isolated / 'negbuild'
    folder.mkdir()
    os.chdir(isolated / 'tree')
    os.execvp('lake', ['lake', 'env', 'lean', '-DautoImplicit=false', '-o',
                      str(folder / 'SG36NegKernel.olean'), 'review/sg36/negctl/SG36NegKernel.lean'])


def tree_clean(isolated, version):
    tree = isolated / 'tree'
    require(git(tree, 'rev-parse', 'HEAD') == version, 'isolated HEAD differs from V')
    require(not git(tree, 'status', '--porcelain'), 'isolated tracked/untracked tree changed')
    require(not git(tree, 'remote'), 'isolated remotes appeared')
    print('ISOLATED TREE CLEAN PASS AT V', version)


def main():
    command, *arguments = sys.argv[1:]
    if command == 'bind_pre':
        bind_pre(Path(arguments[0]), arguments[1], Path(arguments[2]), arguments[3])
    elif command in {'snapshot', 'assert_binding'}:
        snapshot(Path(arguments[0]), arguments[1], Path(arguments[2]), arguments[3])
    elif command == 'clone':
        clone(Path(arguments[0]), Path(arguments[1]), arguments[2])
    elif command == 'packages':
        packages(*(Path(item) for item in arguments))
    elif command == 'dependencies_end':
        dependencies_end(*(Path(item) for item in arguments))
    elif command == 'toolchain':
        toolchain(arguments[0], Path(arguments[1]), Path(arguments[2]))
    elif command == 'lexical':
        lexical(Path(arguments[0]))
    elif command == 'iso':
        isolated, *argv = arguments
        os.chdir(Path(isolated) / 'tree')
        os.execvp(argv[0], argv)
    elif command == 'cold':
        require(not (Path(arguments[0]) / 'tree/.lake/build').exists(), 'project build cache already exists')
        print('ISOLATED COLD PROJECT STATE PASS')
    elif command == 'build_facts':
        build_facts(Path(arguments[0]), Path(arguments[1]))
    elif command == 'global_audit_facts':
        global_audit_facts(Path(arguments[0]))
    elif command == 'negative':
        negative(arguments[0], Path(arguments[1]), Path(arguments[2]))
    elif command == 'negkernel_build':
        negkernel_build(Path(arguments[0]))
    elif command == 'tree_clean':
        tree_clean(Path(arguments[0]), arguments[1])
    else:
        raise RuntimeError('unknown support subcommand: ' + command)


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(type(exc).__name__ + ': ' + str(exc), file=sys.stderr)
        sys.exit(1)
