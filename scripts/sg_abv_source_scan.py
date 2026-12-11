"""Scan production Lean sources with the existing comment/string-aware tokenizer.

Unlike the historical SG08 scanner, explicitly disabling autoImplicit is permitted. Enabling it,
using relaxedAutoImplicit, or skipping kernel checking is rejected. Historical negative fixtures
are outside this production-source scan. This is a lexical gate, not the semantic or kernel audit.
"""
import importlib.util
import pathlib
import re
import sys

sys.dont_write_bytecode = True

spec = importlib.util.spec_from_file_location('sg_scan', 'scripts/lean_source_scan.py')
scanner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scanner)
paths = sorted(pathlib.Path('SingularityLab').rglob('*.lean')) + [pathlib.Path('SingularityLab.lean')]
paths += [pathlib.Path(p) for p in sys.argv[1:]]
failures = []
for path in paths:
    text = scanner.blank(path.read_text())
    for token in scanner.TOKEN.finditer(text):
        for part in token.group().split('.'):
            if part in scanner.FORBIDDEN:
                failures.append(f'{path}:{text.count(chr(10), 0, token.start())+1}: {part}')
    for option in scanner.OPTION.finditer(text):
        name = option[1]
        value = text[option.end():].lstrip().split(maxsplit=1)[0]
        if name.endswith('relaxedAutoImplicit') or (
            name.endswith('autoImplicit') and value != 'false'
        ) or ('skipKernel' in name and value != 'false'):
            failures.append(f'{path}: forbidden option {name} {value}')
for failure in failures:
    print(failure)
print(f'ABV-SOURCE-SCAN: {len(paths)} production/audit files, {len(failures)} findings; '
      'explicit autoImplicit=false allowed; negative fixtures excluded')
sys.exit(bool(failures))
