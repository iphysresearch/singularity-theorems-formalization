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

STEPS = ['source_binding_pre', 'toolchain_pre', 'lexical_scan', 'iso_clone', 'iso_packages', 'iso_binding_pre', 'iso_nobuild_mathlib', 'iso_cold_state', 'iso_lake_build', 'iso_build_facts', 'iso_primary_check', 'iso_primary_dependencies', 'iso_a3_repair', 'iso_goal_witness', 'iso_bounce_goal', 'iso_tidal_consumer', 'iso_tidal_dependencies', 'iso_borde_consumer', 'iso_homothety_consumer', 'iso_homothety_dependencies', 'iso_normal_consumer', 'iso_normal_dependencies', 'iso_kr_cauchy_consumer', 'iso_kr_cauchy_dependencies', 'iso_normal_literature_consumer', 'iso_normal_literature_dependencies', 'iso_he_envelope_consumer', 'iso_he_envelope_dependencies', 'iso_extended_root_dependencies', 'iso_extended_root_dependencies_facts', 'iso_global_audit', 'iso_global_audit_facts', 'neg_null_chord', 'neg_weighted', 'neg_false_dep', 'neg_sorry_axiom', 'neg_kernel_build', 'neg_kernel_check', 'iso_leanchecker_fresh', 'iso_tree_clean', 'source_binding_end', 'iso_binding_end', 'dependencies_end', 'toolchain_end']
READINESS_REPORT = 'notes/SG_TIDAL_EXTENDED_FINAL_READINESS_20261126.md'
READINESS_ARTIFACTS = ['notes/SG_TIDAL_STAGE44_REPORT_20261125.md', 'logs/tidal_stage44_public_declarations_20261125.json', 'notes/SG_TIDAL_N_FROZEN_C2_20261125.md', 'notes/SG_TIDAL_G1_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md', 'notes/SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md', 'notes/SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md', 'logs/tidal_literature_stage44_provenance_20261125.json', 'logs/tidal_g2_stage44_allline_independent_review_20261125.md', 'logs/tidal_g2_stage44_allline_review_snapshot_20261125.json', 'logs/tidal_g2_stage44_allline_review_readback_20261125.json', 'notes/SG_TIDAL_STAGE45_REPORT_20261125.md', 'logs/tidal_stage45_public_declarations_20261125.json', 'logs/tidal_g123_stage45_independent_review_20261125.md', 'logs/tidal_g123_stage45_independent_review_20261125_snapshot.json', 'logs/tidal_g123_stage45_independent_review_20261125_readback.json', 'notes/SG_TIDAL_ACTIVE_GOAL_CONTRACT_20261125.md', 'notes/SG_TIDAL_HP_GOAL_20261124.txt', 'notes/SG_ABV_FINAL_CLOSEOUT_20261124.md', 'notes/SG_TIDAL_FINAL_V_REPORT_20261125.md', 'notes/SG_TIDAL_FULL_GOAL_COMPLETION_AUDIT_20261125.md', 'notes/SG_HP_C2_MATHEMATICAL_MANUSCRIPT_D1_20261125.md', 'notes/SG_HP_C2_D1_LEAN_MAP_20261125.md', 'logs/hp_c2_d1_source_type_map_20261125.json', 'notes/SG_HP_C2_D1_CLOSEOUT_20261126.md', 'logs/hp_c2_d1_acceptance_20261126.json', 'logs/hp_c2_d1_independent_review_20261126.md', 'logs/hp_c2_d1_independent_review_20261126_snapshot.json', 'logs/hp_c2_d1_independent_review_20261126_readback.json', 'notes/SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md', 'notes/SG_TIDAL_D2_INDEPENDENT_BORDE_PRIMARY_20261125.md', 'notes/SG_TIDAL_D2_FINAL_COMPARISON_MATRIX_20261126.md', 'notes/SG_TIDAL_D2_FINAL_COMPARISON_ACCEPTED_SOURCE_MAP_20261126.json', 'logs/tidal_d2_final_comparison_independent_review_20261126.md', 'notes/SG_TIDAL_BORDE_STAGE46_20261126.md', 'logs/tidal_borde_stage46_actual_inventory_20261126.json', 'logs/tidal_borde_stage46_independent_review_20261126.md', 'logs/tidal_borde_stage46_independent_review_20261126_snapshot.json', 'logs/tidal_borde_stage46_independent_review_20261126_readback.json', 'notes/SG_TIDAL_HOMOTHETY_STAGE47_20261126.md', 'logs/tidal_homothety_stage47_actual_inventory_20261126.json', 'logs/tidal_homothety_stage47_acceptance_20261126.json', 'logs/tidal_homothety_stage47_independent_review_20261126.md', 'logs/tidal_homothety_stage47_independent_review_20261126_snapshot.json', 'logs/tidal_homothety_stage47_independent_review_20261126_readback.json', 'notes/SG_TIDAL_NORMAL_STAGE48_20261126.md', 'logs/tidal_normal_stage48_actual_inventory_20261126.json', 'logs/tidal_normal_stage48_acceptance_20261126.json', 'notes/SG_TIDAL_D2_NORMAL_SRAY_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_ac_length_independent_review_20261126.md', 'logs/tidal_d2_ac_length_independent_review_20261126_snapshot.json', 'logs/tidal_d2_ac_length_independent_review_20261126_readback.json', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126.md', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126_snapshot.json', 'logs/tidal_normal_stage48_independent_acceptance_review_20261126_readback.json', 'notes/SG_TIDAL_KR_CAUCHY_STAGE49_20261126.md', 'logs/tidal_kr_cauchy_stage49_actual_inventory_20261126.json', 'logs/tidal_kr_cauchy_stage49_acceptance_20261126.json', 'notes/SG_TIDAL_D2_KR4_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_kr4_independent_review_20261126.json', 'logs/tidal_d2_kr4_independent_review_readback_20261126.json', 'logs/tidal_d2_cauchy_compact_independent_review_20261126.md', 'logs/tidal_d2_cauchy_compact_independent_review_20261126_snapshot.json', 'logs/tidal_d2_cauchy_compact_independent_review_20261126_readback.json', 'notes/SG_TIDAL_NORMAL_LITERATURE_STAGE50_20261126.md', 'logs/tidal_normal_literature_stage50_actual_inventory_20261126.json', 'logs/tidal_normal_literature_stage50_acceptance_20261126.json', 'logs/tidal_d2_fk44_fk21_independent_review_20261126.md', 'logs/tidal_d2_fk44_fk21_independent_review_20261126_snapshot.json', 'logs/tidal_d2_fk44_fk21_independent_review_20261126_readback.json', 'notes/SG_TIDAL_D2_FK_SMOOTH_QEI_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_fk_smooth_qei_independent_review_20261126.json', 'logs/tidal_d2_fk_smooth_qei_independent_review_readback_20261126.json', 'notes/SG_TIDAL_D2_NORMAL_LITERATURE_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_normal_literature_independent_review_20261126.json', 'logs/tidal_d2_normal_literature_independent_review_readback_20261126.json', 'notes/SG_TIDAL_HE_ENVELOPE_STAGE51_20261126.md', 'logs/tidal_he_envelope_stage51_actual_inventory_20261126.json', 'logs/tidal_he_envelope_stage51_acceptance_20261126.json', 'notes/SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md', 'notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md', 'notes/SG_TIDAL_D2_HE_ENVELOPE_BRIDGE_REPORT_20261126.md', 'sources/HawkingPenrose1970.pdf', 'sources/Borde1987_Geodesic_focusing_energy_conditions_and_singularities.pdf', 'sources/KannarRacz1992_tidal_20261124.pdf', 'sources/GallowaySenovilla2010_tidal_20261124.pdf', 'sources/FewsterGalloway2011_tidal_20261124.pdf', 'sources/FewsterKontou2020_tidal_20261124.pdf', 'sources/FewsterKontou2022_arxiv2021_tidal_20261124.pdf', 'notes/SG_TIDAL_EXTENDED_FINAL_V_PATCH_PLAN_20261126.md', 'logs/tidal_extended_final_script_independent_review_20261126.md', 'logs/tidal_d2_he_within_c1_independent_review_20261126.json', 'logs/tidal_d2_he_within_c1_independent_review_readback_20261126.json', 'notes/SG_TIDAL_D2_HE_WITHIN_C1_ADAPTER_REPORT_20261126.md', 'notes/SG_TIDAL_EXTENDED_IMPORT_DAG_IMPLEMENTATION_20261126.md', 'notes/SG_TIDAL_EXTENDED_FINAL_ARTIFACT_SELECTION_20261126.json', 'notes/SG_TIDAL_D2_HE_BASE_INDEPENDENT_REVIEW_20261126.md', 'logs/tidal_d2_he_base_independent_review_seal_20261126.json', 'logs/tidal_d2_he_base_independent_review_readback_20261126.json']
FINAL_CONSUMERS = ['audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']
FROZEN_N_SOURCE = 'SingularityLab/Geometry/C2TidalHPBranchTotal.lean'
FROZEN_N_SHA256 = '19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f'
MATHEMATICAL_GATE = 'invoking_root_has_accepted_G1_G2_G3_D1_D2_D3_math_and_independent_review'

LEGACY_VALIDATORS_SHA256 = {'scripts/sg_tidal_final_verify.sh': '3709ee41138f6345ac62f172927207d9596b84d99393b0e93621828d0a2f6a5b', 'scripts/sg_tidal_final_support.py': 'bc1b037f147e5fdf44e7a3e04d73832259e2782634f47a45095477d3acf8c057', 'scripts/sg_tidal_final_integrity.py': '66e6ada8678837ee93a416acde8fe25d6e85072dfef31380d006c07a54ba3fcd'}
STEP_AUDIT_MAP = {'iso_borde_consumer': 'audit/Borde1987Check.lean', 'iso_homothety_consumer': 'audit/HomothetyFamilyCheck.lean', 'iso_homothety_dependencies': 'audit/HomothetyDependencies.lean', 'iso_normal_consumer': 'audit/NormalRayCheck.lean', 'iso_normal_dependencies': 'audit/NormalRayDependencies.lean', 'iso_kr_cauchy_consumer': 'audit/KRCauchyCheck.lean', 'iso_kr_cauchy_dependencies': 'audit/KRCauchyDependencies.lean', 'iso_normal_literature_consumer': 'audit/NormalLiteratureCheck.lean', 'iso_normal_literature_dependencies': 'audit/NormalLiteratureDependencies.lean', 'iso_he_envelope_consumer': 'audit/HEEnvelopeCheck.lean', 'iso_he_envelope_dependencies': 'audit/HEEnvelopeDependencies.lean', 'iso_extended_root_dependencies': 'audit/TidalExtendedRootDependencies.lean'}
ROOT_DEPENDENCY_AUDIT = 'audit/TidalExtendedRootDependencies.lean'
POSITIVE_AUDITS = ['audit/C2HP1970PrimaryCheck.lean', 'audit/C2HP1970PrimaryDependencyCheck.lean', 'audit/C2A3RepairCheck.lean', 'audit/P07PlusGoalWitnessCheck.lean', 'audit/BounceWindowGoalCheck.lean', 'audit/SingularityLabAudit.lean', 'audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']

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



def inspect_root_dependencies(isolated, run):
    run = Path(run)
    before = _dag_json(run / 'ROOT_DEPENDENCIES_PRE.json')
    after = _dag_json(run / 'ROOT_DEPENDENCIES_POST.json')
    current = _dag_record(isolated, run)
    _dag_need(before == after == current, 'PRE/POST/current all-root bindings differ')
    expected_rows = ''.join(row['name'] + '\t' + row['owner'] + '\t' + obj['sha256'] + '\t' + obj['path'] + '\n'
                            for row in current['module_bindings'] for obj in row['objects'])
    _dag_need((run / 'root_dependencies.tsv').read_text() == expected_rows, 'actual dependency TSV differs')
    return {'actual_full_root_import_modules': current['module_count'],
            'actual_full_root_bound_object_parts': current['object_count'],
            'root_import_dag_log_sha256': current['actual_import_graph']['log_sha256']}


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
    need(fields.get('mathematical_gate') == 'invoking_root_has_accepted_G1_G2_G3_D1_D2_D3_math_and_independent_review',
         'missing invoking-root semantic gate record')
    isolated = Path(fields.get('isolated_dir', '/MISSING-ISOLATED-DIRECTORY'))
    need(isolated.is_absolute(), 'isolated directory is not absolute')
    need(isolated == project / '.lake' / ('tidal-extended-final-isolated-' + run.name),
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
    need(contract.get('schema') == 'SG_TIDAL_EXTENDED_FINAL_V_44_STEPS_V1', 'wrong final run contract schema')
    need(contract.get('V') == version, 'contract V differs')
    need(contract.get('mathematical_gate') == MATHEMATICAL_GATE, 'contract mathematical gate differs')
    need(contract.get('readiness_report') == READINESS_REPORT, 'contract readiness report differs')
    need(contract.get('final_consumers') == FINAL_CONSUMERS, 'contract new consumers differ')
    need(contract.get('positive_audits') == POSITIVE_AUDITS, 'contract positive audits differ')
    need(contract.get('steps') == STEPS, 'contract step protocol differs')
    need(contract.get('step_audit_map') == STEP_AUDIT_MAP, 'contract stage audit map differs')
    need(contract.get('root_dependency_audit') == ROOT_DEPENDENCY_AUDIT, 'contract full DAG audit differs')
    need(contract.get('legacy_validator_sha256') == LEGACY_VALIDATORS_SHA256, 'contract legacy validator hashes differ')
    for step, path in STEP_AUDIT_MAP.items():
        need('lake env lean -DautoImplicit=false ' + path + ' ' in logs.get(step, ''),
             'actual stage audit command missing: ' + step)
    need('EXTENDED ROOT DEPENDENCY FACTS PASS ' in logs.get('iso_extended_root_dependencies_facts', ''),
         'all-root facts marker missing')
    need('EXTENDED ROOT DEPENDENCIES UNCHANGED PASS ' in logs.get('dependencies_end', ''),
         'all-root closing marker missing')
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
        for name, sha in LEGACY_VALIDATORS_SHA256.items():
            need(digest(tree / name) == sha, 'CURRENT historical validator changed: ' + name)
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
    try:
        facts.update(inspect_root_dependencies(isolated, run))
    except Exception as exc:
        failures.append('extended all-root comparison failed: ' + type(exc).__name__ + ': ' + str(exc))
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
    facts.update({'scope': 'new G1/G2/G3/D1/D2/D3 formal structure/current byte identity only; actual isolated/fresh commands are new recorded steps; literature readiness is not inferred',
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
