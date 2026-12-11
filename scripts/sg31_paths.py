#!/usr/bin/env python3
"""SG-31 single source of truth for the member paths of the SG-31 core (new file, derived from the
frozen scripts/sg30_paths.py).

Imported (never executed) by scripts/sg31_package.py and scripts/sg31_omitted_logs.py so that the
"omitted logs" table and the actual package members are computed from the SAME path list (SG-29 review:
the SG-29 omitted table listed 772 paths that were in fact shipped, because the two tools used separate
hand-written lists).  `shipped_prefixes(tag, log_names)` returns the path prefixes; a tracked file is a
member iff it equals a prefix or lies under one.
"""
import re

BASE_PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean',
              'SingularityLab', 'audit', 'scripts', 'CLAUDE.md', 'notes', 'history']
# historical inputs named in the SG-29R verify SRC list: shipped as SINGLE files (their run directories are
# members of the earlier cores and are listed, with previous-core presence, in review/SG31_OMITTED_LOGS.tsv)
BASELINE_INPUTS = ['logs/sg30_run1/audit.log', 'logs/sg29r_run1/audit.log', 'logs/sg29_run3/audit.log', 'logs/sg28_run2/audit.log', 'logs/sg27_run3/audit.log',
                   'logs/sg26_run1/audit.log', 'logs/sg25_run1/audit.log', 'logs/sg24_run2/audit.log',
                   'logs/sg23_run4/audit.log', 'logs/sg22_run1/audit.log', 'logs/sg21_run2/audit.log',
                   'logs/sg20_run2/audit.log', 'logs/sg19_run1/audit.log', 'logs/sg18_run2/audit.log']
REVIEW = ['review/SG31_SOURCE_DIFF.patch', 'review/SG31_DOCS_DIFF.patch', 'review/SG31_DIFF_STAT.txt',
          'review/SG31_GIT_LOG.txt', 'review/SG31_DIFF_REPLAY_CHECK.txt',
          'review/SG31_DOCS_REPLAY_CHECK.txt', 'review/SG31_REPLAY_PATHS.txt',
          'review/SG31_SOURCE_BASE.tar', 'review/SG31_DOCS_BASE.tar', 'review/SG31_LOCK_CONTROLS.txt',
          'review/SG31_OMITTED_LOGS.tsv', 'review/SG31_MATHLIB_DIRTY_READONLY.txt',
          'review/SG31_PACKAGER_SELFTEST.txt']


def shipped_prefixes(tags, log_names):
    """`log_names`: the entries directly under logs/ at the delivery commit.  Every SG-31 run
    (`sg31_run*`) and every P-07+ run (`p07plus_run*`), including failed / aborted / superseded ones, is
    shipped with its structure report and console; the effective run tags (`tags`: one tag or a list,
    the SG-31 run and the P-07+ run) must be among them.  `logs/sg29r_run1/audit.log` is an identity
    input of both runs (sources_pre) and is therefore a baseline input."""
    p = list(BASE_PATHS)
    for tag in ([tags] if isinstance(tags, str) else list(tags)):
        p += [f'logs/{tag}', f'logs/{tag}.integrity.json', f'logs/{tag}.console.log']
    p += ['logs/sg31_dev']
    for n in sorted(log_names):
        if re.fullmatch(r'(?:sg31|p07plus)_run\d+', n):
            p.append(f'logs/{n}')
            if f'{n}.integrity.json' in log_names: p.append(f'logs/{n}.integrity.json')
            if f'{n}.console.log' in log_names: p.append(f'logs/{n}.console.log')
    p += BASELINE_INPUTS
    p += REVIEW
    return list(dict.fromkeys(p))


def is_member(path, prefixes):
    return any(path == q or path.startswith(q + '/') for q in prefixes)
