# Three-platform metadata consistency — completed 2026-12-11

The two live Prove2Me missions now cite the published software release in their introductions, public-reference source citations, and mission resources:

- [GitHub v0.1.0](https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0)
- [Zenodo DOI 10.5281/zenodo.25089525](https://doi.org/10.5281/zenodo.25089525)
- [Mission I: C∞ Lorentzian Geometry and Focusing](https://prove2.me/missions/17332fdb-654e-43e7-9b1f-e11b0c8f01fd)
- [Mission II: C² Causal Geometry and Hawking–Penrose Interfaces](https://prove2.me/missions/abbb63f4-088c-4f77-bbf3-c1f53956315d)

## Identity and release

| Metadata | GitHub v0.1.0 | Zenodo published record | Both live Prove2Me missions |
| --- | --- | --- | --- |
| Sole author | He Wang | Wang, He | He Wang |
| Software version | 0.1.0 (tag v0.1.0) | 0.1.0 | Cited software release 0.1.0 |
| Source and documentation license | Apache-2.0 | Apache-2.0 | Apache-2.0 |
| ORCID | 0000-0002-1353-391X | 0000-0002-1353-391X | 0000-0002-1353-391X |

Affiliation: International Centre for Theoretical Physics Asia-Pacific (ICTP-AP), University of Chinese Academy of Sciences (UCAS), Beijing, China.

Contact: hewang@ucas.ac.cn. Acknowledgment: Li Li (李理), Institute of Theoretical Physics, Chinese Academy of Sciences. Li Li is acknowledged, not listed as a coauthor.

The name order “Wang, He” in Zenodo is the bibliographic family-name-first representation of He Wang. GitHub's metadata identifier `apache-2.0`, Zenodo's legacy identifier `apache2.0`, and Prove2Me's “Apache 2.0” terms refer to the same Apache License, Version 2.0. The Prove2Me contributor's applicable public-content license was already accepted; no new licensing consent was submitted.

CC BY 4.0 applies only to separately enumerated author-owned PDF appendices. No PDF is included in this software release or in this mission metadata update. Third-party material retains its own licenses. The PDF exception does not change the software archive's Apache-2.0 license.

Prove2Me version, authorship, and release licensing are explicit citations in the introductions, source information, and resources. No unsupported custom mission version or license fields were invented.

## Exact metadata-only change

- Two live-mission descriptions were updated. Their mathematical exposition and author/affiliation/acknowledgment paragraphs were retained; stale draft/upload-status paragraphs were corrected to the previously accepted and published state.
- All 24 displayed public references received release source citations: 15 theorems and nine definition bundles. Only their `source` field was PATCHed. This does not claim to update the source fields of all 451 separately published supporting theorems.
- Four resources were added: one versioned GitHub source link and one Zenodo DOI link per mission. No previous resources existed; final readback found exactly two per mission, without duplicates.
- Live Mission I remains Proved: seven original references, five goals, one milestone, seven confirmed references. Live Mission II remains Proved: 17 original references, two goals, seven milestones, 17 confirmed references.
- The formal statements, preambles, definition code, natural-language mathematical statements, hypotheses, item order, goals, milestones, and confirmation states were compared against the before snapshots. They are unchanged. All 15 displayed theorem nodes remain Proved.

Reviewed mission-proposal descriptions are historical wrappers and are not editable after launch through the official API. They were preserved. The live mission descriptions, public-reference sources, and mission resources are the updated publication surfaces. No proposal lifecycle, confirmation, theorem proof, or mathematical-structure mutation was submitted.

## Evidence and limits

`final_readback_r1/FINAL_READBACK.json` records the successful fresh API readback at 2026-12-11T13:19:58.520411+00:00 (21:19:58 Asia/Shanghai); SHA256 `75c117ee3a3139aeac8c1cfb869194c047e88a3ab8e6608d45e4f87b35982a03`. Before/after snapshots, the frozen 30-action mutation plan, and individual response/readback receipts are retained alongside it. The read-only verification process exited with code 0.

The GitHub tag remains bound to source commit `e165d388c21250272b45e7e0982f85ead27a63f5`. GitHub and Zenodo were read only for this task. No tag, commit, archive file, Zenodo metadata, or proof source was changed. No Lean build or kernel replay was rerun for this metadata-only update; historical verification remains bound to its original source and receipts.

The first local apply attempt failed before network mutation because of an incorrect review-status field check. Its log is preserved as `apply_r1.log`. The corrected gate checked the review's actual PASS status and matching plan hash; `apply_r2.log` completed all 30 authorized actions. No write was retried after an uncertain response; the final state has no pending action.
