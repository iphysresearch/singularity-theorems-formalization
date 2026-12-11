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
POSITIVE_AUDITS = ['audit/C2HP1970PrimaryCheck.lean', 'audit/C2HP1970PrimaryDependencyCheck.lean', 'audit/C2A3RepairCheck.lean', 'audit/P07PlusGoalWitnessCheck.lean', 'audit/BounceWindowGoalCheck.lean', 'audit/SingularityLabAudit.lean', 'audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']
READINESS_REPORT = 'notes/SG_TIDAL_EXTENDED_FINAL_READINESS_20261126.md'
READINESS_ARTIFACTS = ['notes/SG_TIDAL_STAGE44_REPORT_20261125.md', 'logs/tidal_stage44_public_declarations_20261125.json', 'notes/SG_TIDAL_N_FROZEN_C2_20261125.md', 'notes/SG_TIDAL_G1_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md', 'notes/SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md', 'logs/tidal_literature_stage44_provenance_20261125.json', 'logs/tidal_g2_stage44_allline_independent_review_20261125.md', 'logs/tidal_g2_stage44_allline_review_snapshot_20261125.json', 'logs/tidal_g2_stage44_allline_review_readback_20261125.json', 'notes/SG_TIDAL_STAGE45_REPORT_20261125.md', 'logs/tidal_stage45_public_declarations_20261125.json', 'logs/tidal_g123_stage45_independent_review_20261125.md', 'logs/tidal_g123_stage45_independent_review_20261125_snapshot.json', 'logs/tidal_g123_stage45_independent_review_20261125_readback.json', 'notes/SG_TIDAL_ACTIVE_GOAL_CONTRACT_20261125.md', 'notes/SG_TIDAL_HP_GOAL_20261124.txt', 'notes/SG_ABV_FINAL_CLOSEOUT_20261124.md', 'notes/SG_TIDAL_FINAL_V_REPORT_20261125.md', 'notes/SG_TIDAL_FULL_GOAL_COMPLETION_AUDIT_20261125.md', 'notes/SG_HP_C2_MATHEMATICAL_MANUSCRIPT_D1_20261125.md', 'notes/SG_HP_C2_D1_LEAN_MAP_20261125.md', 'logs/hp_c2_d1_source_type_map_20261125.json', 'notes/SG_HP_C2_D1_CLOSEOUT_20261126.md', 'logs/hp_c2_d1_acceptance_20261126.json', 'logs/hp_c2_d1_independent_review_20261126.md', 'logs/hp_c2_d1_independent_review_20261126_snapshot.json', 'logs/hp_c2_d1_independent_review_20261126_readback.json', 'notes/SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md', 'notes/SG_TIDAL_D2_INDEPENDENT_BORDE_PRIMARY_20261125.md', 'notes/SG_TIDAL_D2_FINAL_COMPARISON_MATRIX_20261126.md', 'notes/SG_TIDAL_D2_FINAL_COMPARISON_ACCEPTED_SOURCE_MAP_20261126.json', 'logs/tidal_d2_final_comparison_independent_review_20261126.md', 'notes/SG_TIDAL_BORDE_STAGE46_20261126.md', 'logs/tidal_borde_stage46_actual_inventory_20261126.json', 'logs/tidal_borde_stage46_independent_review_20261126.md', 'logs/tidal_borde_stage46_independent_review_20261126_snapshot.json', 'logs/tidal_borde_stage46_independent_review_20261126_readback.json', 'notes/SG_TIDAL_HOMOTHETY_STAGE47_20261126.md', 'logs/tidal_homothety_stage47_actual_inventory_20261126.json', 'logs/tidal_homothety_stage47_acceptance_20261126.json', 'logs/tidal_homothety_stage47_independent_review_20261126.md', 'logs/tidal_homothety_stage47_independent_review_20261126_snapshot.json', 'logs/tidal_homothety_stage47_independent_review_20261126_readback.json', 'notes/SG_TIDAL_NORMAL_STAGE48_20261126.md', 'logs/tidal_normal_stage48_actual_inventory_20261126.json', 'logs/tidal_normal_stage48_acceptance_20261126.json', 'notes/SG_TIDAL_D2_NORMAL_SRAY_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_ac_length_independent_review_20261126.md', 'logs/tidal_d2_ac_length_independent_review_20261126_snapshot.json', 'logs/tidal_d2_ac_length_independent_review_20261126_readback.json', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126.md', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126_snapshot.json', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126_readback.json', 'notes/SG_TIDAL_KR_CAUCHY_STAGE49_20261126.md', 'logs/tidal_kr_cauchy_stage49_actual_inventory_20261126.json', 'logs/tidal_kr_cauchy_stage49_acceptance_20261126.json', 'notes/SG_TIDAL_D2_KR4_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_kr4_independent_review_20261126.json', 'logs/tidal_d2_kr4_independent_review_readback_20261126.json', 'logs/tidal_d2_cauchy_compact_independent_review_20261126.md', 'logs/tidal_d2_cauchy_compact_independent_review_20261126_snapshot.json', 'logs/tidal_d2_cauchy_compact_independent_review_20261126_readback.json', 'notes/SG_TIDAL_NORMAL_LITERATURE_STAGE50_20261126.md', 'logs/tidal_normal_literature_stage50_actual_inventory_20261126.json', 'logs/tidal_normal_literature_stage50_acceptance_20261126.json', 'logs/tidal_d2_fk44_fk21_independent_review_20261126.md', 'logs/tidal_d2_fk44_fk21_independent_review_20261126_snapshot.json', 'logs/tidal_d2_fk44_fk21_independent_review_20261126_readback.json', 'notes/SG_TIDAL_D2_FK_SMOOTH_QEI_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_fk_smooth_qei_independent_review_20261126.json', 'logs/tidal_d2_fk_smooth_qei_independent_review_readback_20261126.json', 'notes/SG_TIDAL_D2_NORMAL_LITERATURE_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_normal_literature_independent_review_20261126.json', 'logs/tidal_d2_normal_literature_independent_review_readback_20261126.json', 'notes/SG_TIDAL_HE_ENVELOPE_STAGE51_20261126.md', 'logs/tidal_he_envelope_stage51_actual_inventory_20261126.json', 'logs/tidal_he_envelope_stage51_acceptance_20261126.json', 'notes/SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md', 'notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md', 'notes/SG_TIDAL_D2_HE_ENVELOPE_BRIDGE_REPORT_20261126.md', 'sources/HawkingPenrose1970.pdf', 'sources/Borde1987_Geodesic_focusing_energy_conditions_and_singularities.pdf', 'sources/KannarRacz1992_tidal_20261124.pdf', 'sources/GallowaySenovilla2010_tidal_20261124.pdf', 'sources/FewsterGalloway2011_tidal_20261124.pdf', 'sources/FewsterKontou2020_tidal_20261124.pdf', 'sources/FewsterKontou2022_arxiv2021_tidal_20261124.pdf', 'notes/SG_TIDAL_EXTENDED_FINAL_V_PATCH_PLAN_20261126.md', 'logs/tidal_extended_final_script_independent_review_20261126.md', 'logs/tidal_d2_he_within_c1_independent_review_20261126.json', 'logs/tidal_d2_he_within_c1_independent_review_readback_20261126.json', 'notes/SG_TIDAL_D2_HE_WITHIN_C1_ADAPTER_REPORT_20261126.md', 'notes/SG_TIDAL_EXTENDED_IMPORT_DAG_IMPLEMENTATION_20261126.md', 'notes/SG_TIDAL_EXTENDED_FINAL_ARTIFACT_SELECTION_20261126.json', 'notes/SG_TIDAL_D2_HE_BASE_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_he_base_independent_review_seal_20261126.json', 'logs/tidal_d2_he_base_independent_review_readback_20261126.json']
FINAL_CONSUMERS = ['audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']
FROZEN_N_SOURCE = 'SingularityLab/Geometry/C2TidalHPBranchTotal.lean'
FROZEN_N_SHA256 = '19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f'
MATHEMATICAL_GATE = 'invoking_root_has_accepted_G1_G2_G3_D1_D2_D3_math_and_independent_review'

LEGACY_VALIDATORS_SHA256 = {'scripts/sg_tidal_final_verify.sh': '3709ee41138f6345ac62f172927207d9596b84d99393b0e93621828d0a2f6a5b', 'scripts/sg_tidal_final_support.py': 'bc1b037f147e5fdf44e7a3e04d73832259e2782634f47a45095477d3acf8c057', 'scripts/sg_tidal_final_integrity.py': '66e6ada8678837ee93a416acde8fe25d6e85072dfef31380d006c07a54ba3fcd'}
STEP_AUDIT_MAP = {'iso_borde_consumer': 'audit/Borde1987Check.lean', 'iso_homothety_consumer': 'audit/HomothetyFamilyCheck.lean', 'iso_homothety_dependencies': 'audit/HomothetyDependencies.lean', 'iso_normal_consumer': 'audit/NormalRayCheck.lean', 'iso_normal_dependencies': 'audit/NormalRayDependencies.lean', 'iso_kr_cauchy_consumer': 'audit/KRCauchyCheck.lean', 'iso_kr_cauchy_dependencies': 'audit/KRCauchyDependencies.lean', 'iso_normal_literature_consumer': 'audit/NormalLiteratureCheck.lean', 'iso_normal_literature_dependencies': 'audit/NormalLiteratureDependencies.lean', 'iso_he_envelope_consumer': 'audit/HEEnvelopeCheck.lean', 'iso_he_envelope_dependencies': 'audit/HEEnvelopeDependencies.lean', 'iso_extended_root_dependencies': 'audit/TidalExtendedRootDependencies.lean'}
ROOT_DEPENDENCY_AUDIT = 'audit/TidalExtendedRootDependencies.lean'
STEPS = ['source_binding_pre', 'toolchain_pre', 'lexical_scan', 'iso_clone', 'iso_packages', 'iso_binding_pre', 'iso_nobuild_mathlib', 'iso_cold_state', 'iso_lake_build', 'iso_build_facts', 'iso_primary_check', 'iso_primary_dependencies', 'iso_a3_repair', 'iso_goal_witness', 'iso_bounce_goal', 'iso_tidal_consumer', 'iso_tidal_dependencies', 'iso_borde_consumer', 'iso_homothety_consumer', 'iso_homothety_dependencies', 'iso_normal_consumer', 'iso_normal_dependencies', 'iso_kr_cauchy_consumer', 'iso_kr_cauchy_dependencies', 'iso_normal_literature_consumer', 'iso_normal_literature_dependencies', 'iso_he_envelope_consumer', 'iso_he_envelope_dependencies', 'iso_extended_root_dependencies', 'iso_extended_root_dependencies_facts', 'iso_global_audit', 'iso_global_audit_facts', 'neg_null_chord', 'neg_weighted', 'neg_false_dep', 'neg_sorry_axiom', 'neg_kernel_build', 'neg_kernel_check', 'iso_leanchecker_fresh', 'iso_tree_clean', 'source_binding_end', 'iso_binding_end', 'dependencies_end', 'toolchain_end']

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
    require(readiness == READINESS_REPORT, 'wrong G1/G2/G3/D1/D2/D3 readiness report')
    for name in READINESS_ARTIFACTS:
        safe_relative(name)
        require(name in paths, 'readiness artifact is not tracked at V: ' + name)
        if name not in selected:
            selected.append(name)
    require(readiness in selected, 'readiness report is not tracked at V')
    for mandatory in POSITIVE_AUDITS + ['scripts/sg_tidal_extended_final_verify.sh',
            'scripts/sg_tidal_extended_final_support.py', 'scripts/sg_tidal_extended_final_integrity.py', *LEGACY_VALIDATORS_SHA256]:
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
    for name, sha in LEGACY_VALIDATORS_SHA256.items():
        require(digest(tree / name) == sha, 'historical validator changed: ' + name)
    json_x(run / 'RUN_CONTRACT.json', {
        'schema': 'SG_TIDAL_EXTENDED_FINAL_V_44_STEPS_V1', 'V': version,
        'mathematical_gate': MATHEMATICAL_GATE, 'readiness_report': readiness,
        'final_consumers': FINAL_CONSUMERS,
        'positive_audits': POSITIVE_AUDITS, 'steps': STEPS, 'step_audit_map': STEP_AUDIT_MAP,
        'root_dependency_audit': ROOT_DEPENDENCY_AUDIT,
        'legacy_validator_sha256': LEGACY_VALIDATORS_SHA256,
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
            and isolated.name.startswith('tidal-extended-final-isolated-'), 'isolated clone must stay inside project .lake')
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
    root_dependencies_post(isolated, run)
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


# NOTES-ONLY complete helper candidate; NOT EXECUTED or validated.
# Paste read-only helpers into BOTH new support/integrity files independently.
# Paste the two writer entrypoints ONLY into the new support file.
# Existing support helpers are intentionally not imported or trusted here.
from pathlib import Path
import hashlib
import json
import re
import sys
sys.dont_write_bytecode = True

_DAG_SCHEMA = 'SG_TIDAL_EXT_ROOT_IMPORT_DAG_V1'
_DAG_FACT_SCHEMA = 'SG_TIDAL_EXT_ROOT_OBJECT_BINDINGS_V1'
_DAG_LOG = 'iso_extended_root_dependencies.log'
_DAG_MODULE = 'TIDAL-EXT-ROOT-MODULE '
_DAG_EDGE = 'TIDAL-EXT-ROOT-EDGE '
_DAG_SUMMARY = 'TIDAL-EXT-ROOT-SUMMARY '
_DAG_TARGET = 'TIDAL-EXT-BORDE-TARGET '
_DAG_VALUE = 'TIDAL-EXT-BORDE-VALUE '
_DAG_FINAL = 'TIDAL-EXT-IMPORT-DAG PASS actual-root-closure; Borde=2targets/5VALUE; not final V'
_DAG_BORDE_GENERIC = 'SingularityLab.Analysis.IndependentEndRicci.'
_DAG_BORDE_ACTUAL = 'SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.'
_DAG_G2 = 'SingularityLab.Geometry.RadialWarp.G2Strict.'
_DAG_BORDE_TARGETS = [
    _DAG_BORDE_GENERIC + 'not_Borde1987RepeatedIntervals_of_negative_total',
    _DAG_BORDE_ACTUAL + 'negativeNullLine_Borde_failure_and_actual_focusing',
]
_DAG_BORDE_EDGES = [
    (_DAG_BORDE_GENERIC + 'not_Borde1987RepeatedIntervals_of_negative_total',
     _DAG_BORDE_GENERIC + 'independentIntegral_uniform_negative_gap'),
    (_DAG_BORDE_ACTUAL + 'negativeNullLine_not_Borde1987RepeatedIntervals',
     _DAG_BORDE_GENERIC + 'not_Borde1987RepeatedIntervals_of_negative_total'),
    (_DAG_BORDE_ACTUAL + 'negativeNullLine_Borde_failure_and_actual_focusing',
     _DAG_BORDE_ACTUAL + 'negativeNullLine_not_Borde1987RepeatedIntervals'),
    (_DAG_BORDE_ACTUAL + 'negativeNullLine_Borde_failure_and_actual_focusing',
     _DAG_G2 + 'negativeNullLine_sixMatrix_negative'),
    (_DAG_BORDE_ACTUAL + 'negativeNullLine_Borde_failure_and_actual_focusing',
     _DAG_G2 + 'negativeNullLine_actual_conjugate_pair'),
]


def _dag_need(ok, message):
    if not ok:
        raise RuntimeError('EXTENDED ROOT DEPENDENCIES: ' + message)


def _dag_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def _dag_json(path):
    return json.loads(Path(path).read_text())


def _dag_regular(path):
    path = Path(path)
    _dag_need(path.is_file() and not path.is_symlink(), 'missing/symlink object: ' + str(path))
    return path.resolve(strict=True)


def _dag_safe_name(name):
    _dag_need(isinstance(name, str) and bool(name) and
              not any(c in name for c in '\r\n\t/\\') and
              all(part and part not in {'.', '..'} for part in name.split('.')),
              'unsafe/empty module name: ' + repr(name))
    return name


def _dag_manifest(path):
    rows = {}
    for line in Path(path).read_text().splitlines():
        sha, sep, name = line.partition('  ')
        _dag_need(bool(sep) and bool(re.fullmatch('[0-9a-f]{64}', sha)), 'bad source manifest row')
        _dag_need(name not in rows, 'duplicate source manifest path: ' + name)
        p = Path(name)
        _dag_need(not p.is_absolute() and '..' not in p.parts, 'unsafe source manifest path: ' + name)
        rows[name] = sha
    return rows


def _dag_parse(run):
    log_path = Path(run) / _DAG_LOG
    text = log_path.read_text()
    plain = re.sub(r'\x1b\[[0-9;]*m', '', text)
    modules, edges, summaries, targets, values = [], [], [], [], []
    for line in plain.splitlines():
        if line.startswith(_DAG_MODULE):
            modules.append(json.loads(line[len(_DAG_MODULE):]))
        elif line.startswith(_DAG_EDGE):
            edge = json.loads(line[len(_DAG_EDGE):])
            _dag_need(set(edge) == {'from', 'to'}, 'unexpected edge fields')
            edges.append((_dag_safe_name(edge['from']), _dag_safe_name(edge['to'])))
        elif line.startswith(_DAG_SUMMARY):
            summaries.append(json.loads(line[len(_DAG_SUMMARY):]))
        elif line.startswith(_DAG_TARGET):
            targets.append(line[len(_DAG_TARGET):])
        elif line.startswith(_DAG_VALUE):
            parts = line[len(_DAG_VALUE):].split(' -> ')
            _dag_need(len(parts) == 2, 'malformed Borde VALUE record')
            values.append(tuple(parts))
    _dag_need(plain.splitlines().count(_DAG_FINAL) == 1, 'missing/duplicate final audit marker')
    _dag_need(targets == _DAG_BORDE_TARGETS, 'Borde target records differ')
    _dag_need(values == _DAG_BORDE_EDGES, 'Borde actual VALUE records differ')
    _dag_need(len(summaries) == 1 and bool(modules), 'missing/duplicate import summary or empty graph')
    summary = summaries[0]
    _dag_need(set(summary) == {'schema', 'root', 'module_count', 'edge_count', 'audit_direct_imports'},
              'unexpected summary fields')
    _dag_need(summary['schema'] == _DAG_SCHEMA and summary['root'] == 'SingularityLab', 'wrong import schema/root')
    names = [_dag_safe_name(row['name']) for row in modules]
    _dag_need(names == sorted(set(names)), 'modules not canonical/unique')
    _dag_need(summary['module_count'] == len(modules), 'actual module count mismatch')
    _dag_need(summary['edge_count'] == len(edges), 'actual edge count mismatch')
    direct = summary['audit_direct_imports']
    _dag_need(direct == sorted(set(direct)) and 'SingularityLab' in direct and
              set(direct) <= {'Init', 'SingularityLab'}, 'extra/missing direct audit import')
    n = len(modules)
    _dag_need([row['ordinal'] for row in modules] == list(range(n)), 'canonical ordinal mismatch')
    _dag_need(sorted(row['header_ordinal'] for row in modules) == list(range(n)), 'header ordinal not a permutation')
    expected_edges = []
    for row in modules:
        _dag_need(set(row) == {'name', 'ordinal', 'header_ordinal', 'direct_imports',
                              'raw_direct_import_count', 'olean_path', 'has_data'}, 'unexpected module fields')
        _dag_need(type(row['ordinal']) is int and type(row['header_ordinal']) is int and
                  type(row['raw_direct_import_count']) is int and type(row['has_data']) is bool,
                  'wrong module field types')
        deps = [_dag_safe_name(name) for name in row['direct_imports']]
        _dag_need(deps == sorted(set(deps)), 'direct import list not canonical/unique: ' + row['name'])
        _dag_need(row['raw_direct_import_count'] >= len(deps), 'raw import count too small')
        _dag_need(isinstance(row['olean_path'], str) and bool(row['olean_path']) and
                  not any(c in row['olean_path'] for c in '\r\n\t'), 'unsafe object path')
        expected_edges.extend((row['name'], name) for name in deps)
    _dag_need(edges == expected_edges, 'edge table differs from actual per-module imports')
    graph = {row['name']: row['direct_imports'] for row in modules}
    _dag_need('SingularityLab' in graph, 'actual root missing')
    reached, todo = set(), ['SingularityLab']
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        _dag_need(name in graph, 'dangling actual dependency: ' + name)
        reached.add(name)
        todo.extend(graph[name])
    _dag_need(reached == set(names), 'actual loaded set differs from root transitive closure')
    return {'summary': summary, 'modules': modules, 'edges': [list(edge) for edge in edges],
            'borde_targets': targets, 'borde_value_edges': [list(edge) for edge in values],
            'log_sha256': _dag_sha(log_path)}


def _dag_project_source_closure(tree):
    # Independent project-source traversal. All actual external dependencies
    # come from the real loaded DAG above, NOT from this project-only helper.
    import importlib.util
    spec = importlib.util.spec_from_file_location('sg_extended_root_readonly_tokenizer',
                                                 Path(tree) / 'scripts/lean_source_scan.py')
    tokenizer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tokenizer)
    reached, todo = set(), ['SingularityLab']
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        reached.add(name)
        source = Path(tree) / (name.replace('.', '/') + '.lean')
        _dag_regular(source)
        body = tokenizer.blank(source.read_text())
        for match in re.finditer(r'^\s*(?:public\s+)?import\s+(.+)$', body, re.M):
            for dep in match[1].split():
                if dep == 'SingularityLab' or dep.startswith('SingularityLab.'):
                    todo.append(dep)
    return reached


def _dag_package_manifest(run):
    found = {}
    for line in (Path(run) / 'dependencies_immutable_pre.tsv').read_text().splitlines():
        parts = line.split('\t', 2)
        _dag_need(len(parts) == 3, 'malformed immutable dependency row')
        kind, sha, name = parts
        _dag_need(kind in {'file', 'symlink'} and name not in found, 'bad/duplicate immutable dependency row')
        found[name] = (kind, sha)
    return found


def _dag_object_parts(main):
    # Presence AND absence are re-evaluated at closing; an added companion
    # changes the record and fails the equality check.
    choices = [main, Path(str(main) + '.private'), Path(str(main) + '.server'),
               main.with_suffix('.ilean'), main.with_suffix('.ir')]
    return [p for p in choices if p.exists() or p.is_symlink()]


def _dag_record(isolated, run):
    isolated, run = Path(isolated).resolve(), Path(run).resolve()
    tree = isolated / 'tree'
    project_base = (tree / '.lake/build/lib/lean').resolve(strict=True)
    package_base = (tree / '.lake/packages').resolve(strict=True)
    tc = _dag_json(run / 'TOOLCHAIN_PRE.json')
    _dag_need(tc.get('lock') == 'leanprover/lean4:v4.33.1', 'wrong pinned toolchain')
    lean_binary = _dag_regular(tc['tools']['lean']['path'])
    core_base = (lean_binary.parent.parent / 'lib/lean').resolve(strict=True)
    binding = _dag_json(run / 'BINDING.json')
    contract = _dag_json(run / 'RUN_CONTRACT.json')
    version = binding.get('V')
    _dag_need(bool(re.fullmatch('[0-9a-f]{40}', str(version))) and contract.get('V') == version,
              'V not bound consistently')
    source_manifest_sha = _dag_sha(run / 'sources_pre.sha256')
    _dag_need(binding.get('source_manifest_sha256') == source_manifest_sha, 'source manifest hash differs')
    source_manifest = _dag_manifest(run / 'sources_pre.sha256')
    parsed = _dag_parse(run)
    graph_project = {row['name'] for row in parsed['modules']
                     if row['name'] == 'SingularityLab' or row['name'].startswith('SingularityLab.')}
    source_project = _dag_project_source_closure(tree)
    build = _dag_json(run / 'BUILD_FACTS.json')
    _dag_need(graph_project == source_project == set(build.get('root_source_closure', [])),
              'actual project import graph differs from source/cold-built closure')
    _dag_need(build.get('root_source_closure_count') == len(source_project), 'build source closure count differs')
    _dag_need(build.get('mathlib_built') == 0 and build.get('cold_build') is True and
              build.get('complete') is True, 'cold/no-Mathlib-build facts missing')
    package_manifest = _dag_package_manifest(run)
    records = []
    for row in parsed['modules']:
        p = Path(row['olean_path'])
        _dag_need(p.suffix == '.olean', 'findOLean did not name an olean: ' + str(p))
        if not p.is_absolute():
            p = tree / p
        main = _dag_regular(p)
        name = row['name']
        expected_suffix = Path(name.replace('.', '/') + '.olean').parts
        _dag_need(main.parts[-len(expected_suffix):] == expected_suffix,
                  'object module/path suffix mismatch: ' + name)
        if main.is_relative_to(project_base):
            owner, base = 'project', project_base
            _dag_need(name in graph_project, 'external module loaded from project output')
        elif main.is_relative_to(package_base):
            owner, base = 'package', package_base
            _dag_need(name not in graph_project, 'project module substituted by package object')
        elif main.is_relative_to(core_base):
            owner, base = 'toolchain', core_base
            _dag_need(name not in graph_project, 'project module substituted by toolchain object')
        else:
            raise RuntimeError('EXTENDED ROOT DEPENDENCIES: foreign/original-cache object: ' + str(main))
        objects = []
        for part in _dag_object_parts(main):
            actual = _dag_regular(part)
            _dag_need(actual.is_relative_to(base), 'object companion escapes owner root')
            digest = _dag_sha(actual)
            relative = str(actual.relative_to(base))
            if owner == 'package':
                _dag_need(package_manifest.get(relative) == ('file', digest),
                          'actual package object differs from copied immutable manifest: ' + relative)
            objects.append({'path': str(actual), 'owner_relative': relative, 'sha256': digest})
        source = None
        if owner == 'project':
            relative = name.replace('.', '/') + '.lean'
            path = _dag_regular(tree / relative)
            digest = _dag_sha(path)
            _dag_need(source_manifest.get(relative) == digest, 'actual project source not bound at V: ' + relative)
            source = {'path': relative, 'sha256': digest}
        records.append({'name': name, 'owner': owner, 'main_olean': str(main),
                        'objects': objects, 'project_source': source})
    return {'schema': _DAG_FACT_SCHEMA, 'V': version,
            'source_manifest_sha256': source_manifest_sha,
            'actual_import_graph': parsed, 'project_source_closure': sorted(source_project),
            'owner_roots': {'project': str(project_base), 'package': str(package_base), 'toolchain': str(core_base)},
            'module_bindings': records, 'module_count': len(records),
            'object_count': sum(len(row['objects']) for row in records)}


def _dag_write_json_x(path, data):
    with Path(path).open('x') as handle:
        json.dump(data, handle, ensure_ascii=False, indent=2, sort_keys=True)
        handle.write('\n')


# SUPPORT ONLY: dispatch from the new step-30 support subcommand.
def root_dependencies_facts(isolated, run):
    record = _dag_record(isolated, run)
    run = Path(run)
    _dag_write_json_x(run / 'ROOT_DEPENDENCIES_PRE.json', record)
    with (run / 'root_dependencies.tsv').open('x') as handle:
        for row in record['module_bindings']:
            for obj in row['objects']:
                handle.write(row['name'] + '\t' + row['owner'] + '\t' + obj['sha256'] + '\t' + obj['path'] + '\n')
    print('EXTENDED ROOT DEPENDENCY FACTS PASS modules=' + str(record['module_count']) +
          ' objects=' + str(record['object_count']) + ' actual-full-import-DAG=true')


# SUPPORT ONLY: append this call INSIDE old dependencies_end, after its current checks.
def root_dependencies_post(isolated, run):
    record = _dag_record(isolated, run)
    before = _dag_json(Path(run) / 'ROOT_DEPENDENCIES_PRE.json')
    _dag_need(record == before, 'actual import/core/package/project object bindings changed')
    _dag_write_json_x(Path(run) / 'ROOT_DEPENDENCIES_POST.json', record)
    print('EXTENDED ROOT DEPENDENCIES UNCHANGED PASS modules=' + str(record['module_count']))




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
    elif command == 'root_dependencies_facts':
        root_dependencies_facts(Path(arguments[0]), Path(arguments[1]))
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
