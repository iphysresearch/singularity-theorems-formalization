# Release candidate isolated validation — passed

Date: 2026-12-11 (Asia/Shanghai). Export commit: `71bfd054da07a745863f0e1afdb08415dc7d9966`. Development source commit: `071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`.

A new independent clone bound 2,115 tracked export files and all 820 production Lean modules. Nine dependency packages were physically copied; no source/copy file inode was shared. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` remained locked.

All 22 sequential steps returned real exit code 0. The cold production build completed 9,526 jobs, actually built all 820 root source modules, and rebuilt zero Mathlib modules. Existing linter warnings were retained in the full log. Actual `lake env leanchecker --fresh SingularityLab` checked the entire imported root/dependency closure and returned 0 after 43 minutes 46 seconds.

The actual import graph bound 11,833 modules and 56,705 object parts. The fullroot axiom audit checked 16,860 constants and printed 12,999 public entries, allowing only `propext`, `Classical.choice`, and `Quot.sound`. The 13,120-declaration/820-module inventory reproduced the accepted original types and spans exactly. The production lexical gate reported 820 files and zero findings.

Postchecks verified the clean isolated tree, export/original source bytes, validation controls, original entire dependency tree, copied/original immutable dependency artifacts, actual root DAG/object bindings, project proof objects, and the entire toolchain tree. External structural integrity passed. The supervising shell returned real exit code 0.

This receipt concerns the frozen candidate and its formal artifacts. It does not create a final tag or publish externally, reexecute every historical negative fixture, or strengthen any mathematical theorem. Historical semantic reviews and negative-control receipts retain their original provenance.

Machine receipt: `release_isolated_20261211_r1.receipt.json`. Full exclusive run: `logs/release_isolated_20261211_r1/`. The frozen candidate's source SHA256 manifest is `aa7193f955bd556870620fface23565327a38d260564ce064c46e42133ea940d`.
