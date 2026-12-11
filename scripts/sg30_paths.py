#!/usr/bin/env python3
"""SG-30 single source of truth for the member paths of the SG-30 core (new file, derived from the
frozen scripts/sg29r_paths.py).

Imported (never executed) by scripts/sg30_package.py and scripts/sg30_omitted_logs.py so that the
"omitted logs" table and the actual package members are computed from the SAME path list (SG-29 review:
the SG-29 omitted table listed 772 paths that were in fact shipped, because the two tools used separate
hand-written lists).  `shipped_prefixes(tag, log_names)` returns the path prefixes; a tracked file is a
member iff it equals a prefix or lies under one.
"""
import re

BASE_PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean',
              'SingularityLab', 'audit', 'scripts', 'CLAUDE.md', 'notes', 'history']
# historical inputs named in the SG-29R verify SRC list: shipped as SINGLE files (their run directories are
# members of the earlier cores and are listed, with previous-core presence, in review/SG29R_OMITTED_LOGS.tsv)
BASELINE_INPUTS = ['logs/sg29r_run1/audit.log', 'logs/sg29_run3/audit.log', 'logs/sg28_run2/audit.log', 'logs/sg27_run3/audit.log',
                   'logs/sg26_run1/audit.log', 'logs/sg25_run1/audit.log', 'logs/sg24_run2/audit.log',
                   'logs/sg23_run4/audit.log', 'logs/sg22_run1/audit.log', 'logs/sg21_run2/audit.log',
                   'logs/sg20_run2/audit.log', 'logs/sg19_run1/audit.log', 'logs/sg18_run2/audit.log']
REVIEW = ['review/SG30_SOURCE_DIFF.patch', 'review/SG30_DOCS_DIFF.patch', 'review/SG30_DIFF_STAT.txt',
          'review/SG30_GIT_LOG.txt', 'review/SG30_DIFF_REPLAY_CHECK.txt',
          'review/SG30_DOCS_REPLAY_CHECK.txt', 'review/SG30_REPLAY_PATHS.txt',
          'review/SG30_SOURCE_BASE.tar', 'review/SG30_DOCS_BASE.tar', 'review/SG30_LOCK_CONTROLS.txt',
          'review/SG30_OMITTED_LOGS.tsv', 'review/SG30_MATHLIB_DIRTY_READONLY.txt',
          'review/SG30_PACKAGER_SELFTEST.txt']


def shipped_prefixes(tag, log_names):
    """`log_names`: the entries directly under logs/ at the delivery commit.  Every SG-30 run
    (`sg30_run*`, including failed / aborted / superseded ones) is shipped with its structure report and
    console; the effective run `tag` must be one of them."""
    p = list(BASE_PATHS)
    p += [f'logs/{tag}', f'logs/{tag}.integrity.json', f'logs/{tag}.console.log', 'logs/sg30_dev']
    for n in sorted(log_names):
        if re.fullmatch(r'sg30_run\d+', n):
            p.append(f'logs/{n}')
            if f'{n}.integrity.json' in log_names: p.append(f'logs/{n}.integrity.json')
            if f'{n}.console.log' in log_names: p.append(f'logs/{n}.console.log')
    p += BASELINE_INPUTS
    p += REVIEW
    return list(dict.fromkeys(p))


def is_member(path, prefixes):
    return any(path == q or path.startswith(q + '/') for q in prefixes)
