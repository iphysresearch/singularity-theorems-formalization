# Source provenance

Frozen development source commit: `071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`.

This publication uses a new Git history and preserves all 820 production Lean modules byte-for-byte. PRODUCTION_SOURCES.json and DECLARATIONS.jsonl bind the baseline to exact source hashes and Lean types. Historical receipts refer to their original development commit; they are provenance, not a new clean-archive receipt.

Included: production source, tracked audit fixtures and scripts, tracked mathematical notes, release manifests and selected verification receipts. Excluded: build caches, credentials, downloaded third-party papers/images, bulk runtime logs and unresolved untracked research. Audit fixtures deliberately contain negative examples and are not production-library imports. Chinese manuscripts in the notes are historical appendices; no author-owned PDF has yet been selected for this candidate.

## Verified source and subsequent metadata amendment

The independent isolated validation passed all 22 steps for original export `71bfd054da07a745863f0e1afdb08415dc7d9966`, including a cold 820-module build and actual entire-root/dependency `--fresh` replay. See [the portable receipt](verification/isolated_release_20261211/release_isolated_20261211_r1.receipt.json) and [report](verification/isolated_release_20261211/ISOLATED_VALIDATION_REPORT_20261211.md).

The metadata-only child commit containing this amendment changes licensing wording, documentation, manifests/status snapshots and portable evidence. All 820 production Lean modules and pinned Lean/Lake configuration remain byte-identical to original 71bfd and development baseline. Its archive checksums are checked independently; the old fresh receipt is not relabeled as a replay of changed metadata/archive bytes. [Metadata amendment status](notes/SG_RELEASE_DRAFT_20261210/METADATA_AMENDMENT_STATUS_20261211.md) records that boundary.

## Final publication 0.1.0

All 820 production modules and pinned Lean/Lake configuration remain byte-identical to the verified baseline. This final publication adds exact accepted platform sources, current mission-only manifests and a selected hash-bound evidence set. The original 22-step isolated validation remains bound to export `71bfd054da07a745863f0e1afdb08415dc7d9966`. The C² transplant was checked through explicitly recorded V3/V4/V5/V8 runs and an R12 repair overlay: 92 remaining server-stub interfaces and two strict source-type/standard-axiom proof checks. These are not described as one new full fresh run.

The final read-only server audit independently fetched 121 new public definitions and all 460 C² theorem/verification/returned-proof records; its latest submission statuses are all ACCEPTED. Both live mission structures were unchanged and all goals/milestones completed. See `verification/prove2me/README.md` and `projects/`.

Original evidence is copied without rewriting embedded paths, dates, statuses or commit IDs. `verification/prove2me/ARCHIVE_PATH_MAP.json` maps selected exact files to their archive paths. Historical pre/post receipts describe the original complete local receipt set; only selected evidence is redistributed here. Prior local commit URLs remain historical citations, not a claim that those commits are present in the newly published GitHub history.

## Published version and post-publication receipts

Version tag `v0.1.0` points to archived source commit `e165d388c21250272b45e7e0982f85ead27a63f5`, tree `4d1d56fe0ea4c55ce99ea776f93a59efb9b9421e`. Initial public main commit `296e941e35030634271b942860d707cbd9042ee6` has that exact tree and preserves the original verified export in its ancestry. The native Git push made those original commits reachable on GitHub. This later main-branch metadata update adds final publication receipts and updates current publication status; all production and accepted platform Lean files and both mission manifests remain byte-identical to the immutable tagged source.
