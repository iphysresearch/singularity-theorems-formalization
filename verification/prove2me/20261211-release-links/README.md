# Mission release-link updates and three-platform consistency

The two live missions were updated on 2026-12-11 to cite the published [GitHub v0.1.0 source](https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0) and [Zenodo DOI 10.5281/zenodo.25089525](https://doi.org/10.5281/zenodo.25089525).

| Official live mission | Visible references | Final status | Goals / milestones |
| --- | --- | --- | --- |
| [Singularity Theorems I: C∞ Lorentzian Geometry and Focusing](https://prove2.me/missions/17332fdb-654e-43e7-9b1f-e11b0c8f01fd) | Six theorems + one definition | Proved | 5 / 1, all Proved |
| [Singularity Theorems II: C² Causal Geometry and Hawking–Penrose Interfaces](https://prove2.me/missions/abbb63f4-088c-4f77-bbf3-c1f53956315d) | Nine theorems + eight definitions | Proved | 2 / 7, all Proved |

Both introductions, all 24 displayed public-reference source citations, and two resources per mission include the release links. All mathematical statements, hypotheses, preambles, definition code, reference ordering, goals, milestones and confirmation states were preserved. The reviewed proposal descriptions remain historical snapshots; the links above open the updated live missions. Separately published supporting theorem nodes were not targeted by these source updates.

## Verification receipts

- [Final fresh API readback](final_readback_r1/FINAL_READBACK.json): both live missions remain Proved; all 15 displayed theorems remain Proved; nine definition bundles and all mathematical fields are unchanged.
- [Independent final review](INDEPENDENT_FINAL_REVIEW.json): PASS; 30 successful authorized metadata writes, 90 action receipts and 34 final raw entity/structure snapshots checked. Actual object diffs were exactly `/source`; actual live-mission diffs were exactly `/description`.
- [Three-platform metadata comparison](METADATA_CONSISTENCY.md) and its [independent summary review](INDEPENDENT_METADATA_SUMMARY_ADDENDUM.json): sole author He Wang, approved ICTP-AP/UCAS affiliation and ORCID, software version 0.1.0 and Apache-2.0 agree. CC BY 4.0 applies only to separately enumerated author-owned PDF appendices; this software version contains no PDF.
- [Frozen mutation plan](MUTATION_PLAN.json), [completed state](STATE.json) and [task closeout](CLOSEOUT.json) retain the individual source/response/readback bindings. The original task is complete; no mission changes are pending.
- [Receipt path and SHA256 index](RECEIPT_INDEX.json) identifies every verbatim copied file. [Bundle checksums](SHA256SUMS) cover every package file other than the checksum file itself.

All original JSON receipts, before/final snapshots, per-action pending/response/immediate-readback receipts, and the planned introductions are copied byte for byte. An action's `pending` file is an append-only record made before its request; the completed state and final readback determine its final outcome. Historical local paths and log hashes inside these JSON records are preserved as provenance. Operating scripts, terminal logs, cached bytecode, credentials, and third-party API manuals/HTML are not part of this public bundle. The first local apply attempt failed before API mutation, then the corrected review gate completed all 30 writes; no uncertain write was automatically retried.

No theorem proof was changed and no Lean build or kernel replay was rerun for this metadata-only update. The immutable v0.1.0 tag and Zenodo source archive are unchanged. Historical mathematical verification receipts retain their original source bindings.

## GitHub About configuration

The requested wording is recorded in [the About plan](github-about/ABOUT_PLAN.json): a description of singularity theorems, smooth focusing and C² Hawking–Penrose causal geometry; the published Zenodo DOI as Website; and ten subject topics.

The current token's attempt to set description/homepage returned HTTP 403, `Resource not accessible by personal access token`, with GitHub's required permission `administration=write`. A fresh public readback confirmed that Description, Website and Topics remained unset; no unrelated setting changed. See [the actual result](github-about/ABOUT_WRITE_RECEIPT.json) and [GitHub's permission documentation](https://docs.github.com/en/rest/repos/repos#update-a-repository). This distinct repository-settings operation still needs Administration: write on this repository or an owner applying the recorded values through GitHub's About editor. It does not affect the completed mission update or the receipt publication.
