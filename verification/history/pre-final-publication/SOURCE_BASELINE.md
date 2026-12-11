# Source provenance

Frozen development source commit: `071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`.

This publication uses a new Git history and preserves all 820 production Lean modules byte-for-byte. PRODUCTION_SOURCES.json and DECLARATIONS.jsonl bind the baseline to exact source hashes and Lean types. Historical receipts refer to their original development commit; they are provenance, not a new clean-archive receipt.

Included: production source, tracked audit fixtures and scripts, tracked mathematical notes, release manifests and selected verification receipts. Excluded: build caches, credentials, downloaded third-party papers/images, bulk runtime logs and unresolved untracked research. Audit fixtures deliberately contain negative examples and are not production-library imports. Chinese manuscripts in the notes are historical appendices; no author-owned PDF has yet been selected for this candidate.

## Verified source and subsequent metadata amendment

The independent isolated validation passed all 22 steps for original export `71bfd054da07a745863f0e1afdb08415dc7d9966`, including a cold 820-module build and actual entire-root/dependency `--fresh` replay. See [the portable receipt](verification/isolated_release_20261211/release_isolated_20261211_r1.receipt.json) and [report](verification/isolated_release_20261211/ISOLATED_VALIDATION_REPORT_20261211.md).

The metadata-only child commit containing this amendment changes licensing wording, documentation, manifests/status snapshots and portable evidence. All 820 production Lean modules and pinned Lean/Lake configuration remain byte-identical to original 71bfd and development baseline. Its archive checksums are checked independently; the old fresh receipt is not relabeled as a replay of changed metadata/archive bytes. [Metadata amendment status](notes/SG_RELEASE_DRAFT_20261210/METADATA_AMENDMENT_STATUS_20261211.md) records that boundary.
