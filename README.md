# Singularity Theorems Formalization

[![Conceptual illustration of geodesic focusing on a spacetime surface beside a formal proof structure](docs/media/singularity-theorems-cover.png)](https://iphysresearch.github.io/blog/project/singularity-theorems-formalization/)

*Conceptual illustration of Lorentzian focusing and formal proof structure. [Project overview](https://iphysresearch.github.io/blog/project/singularity-theorems-formalization/).*

Lean formalizations of Lorentzian focusing and causal geometry, by **He Wang**. Version **0.1.0**.

Published as [v0.1.0](https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0) and archived at [Zenodo DOI 10.5281/zenodo.25089525](https://doi.org/10.5281/zenodo.25089525). [Final publication receipts](releases/v0.1.0/README.md) record the exact source/tag, GitHub tree, public record and verification scope. The version tag and archive preserve the original 5896-file source snapshot; later main-branch changes are limited to publication records and repository documentation.

| Official live mission | Platform references | Final live status | Theorem manifest |
| --- | --- | --- | --- |
| [Singularity Theorems I: C∞ Lorentzian Geometry and Focusing](https://prove2.me/missions/17332fdb-654e-43e7-9b1f-e11b0c8f01fd) | 6 proved theorems + 1 definition | Proved; 5 goals and 1 milestone complete | [Part I manifest](projects/mission-i/README.md) |
| [Singularity Theorems II: C² Causal Geometry and Hawking–Penrose Interfaces](https://prove2.me/missions/abbb63f4-088c-4f77-bbf3-c1f53956315d) | 9 proved theorems + 8 definitions | Proved; 2 goals and 7 milestones complete | [Part II manifest](projects/mission-ii/README.md) |

Mission II also has 451 separately listed proved dependency nodes. These supporting results do not add mission assumptions or visible mission items. Each declaration retains its complete quantified hypotheses. The broader source inventories include accessors, local results, controls and conditional results; their counts are not a novelty claim.

## Build

Pinned to Lean **4.33.1**, Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**, and `autoImplicit = false`.

```sh
lake exe cache get
lake build SingularityLab
lake env lean -DautoImplicit=false SingularityLab/Scalar/BudgetFocusing.lean
```

## Theorems, exact platform proofs and evidence

- [Mission release-link receipts and three-platform metadata audit](verification/prove2me/20261211-release-links/README.md): the official mission introductions, 24 visible source citations and four resources reference v0.1.0 and the Zenodo DOI; authorship, version and licensing agree, with statements and mission structures preserved.
- [Current mission manifests](projects/README.md) preserve the original 7/17 reference structures, with theorem IDs, actual submissions, complete accepted solution hashes and dependency edges.
- [Platform source layout](platform/README.md): 167 definition modules, 466 proof-bearing mirrors and 466 accepted solutions. The 466 problem templates are isolated statement interfaces and contain explicit placeholders; they are never production imports or complete proofs.
- [Final server acceptance](verification/prove2me/README.md): all 460 C² submissions were `ACCEPTED`, all original nine targets were `Proved`, and both live missions and their goals/milestones were `Proved` in the final 2026-12-11 readback.
- [Full production source inventory](notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json) and [declaration inventory](notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl) bind all 820 production modules, printed types, axiom closures and source spans.
- [Source provenance and verification scope](SOURCE_BASELINE.md) distinguish the original 22-step isolated cold build/full-root fresh replay from later metadata and exact proof-transplant validation.
- [Repository checksums](SOURCE_SHA256SUMS) and [license file map](LICENSE_FILE_CLASS_MAP.json) cover this publication snapshot.

Historical notes, Chinese manuscript sources and earlier status records are appendices. Earlier pending/Open descriptions are preserved as history; current platform status is in `projects/` and the final server receipts. Original platform citation URLs and commit IDs are retained in frozen receipts. The published tree contains byte-identical production files and explicit provenance; older local commit IDs are not asserted to be reachable on GitHub.

## Mathematical scope

The library separates actual maximal affine domains, local focusing, focal and conjugate-point arguments, causal continuation, and Hawking–Penrose endpoint consumers. Read the full Lean types and their hypotheses. This release makes no claim about Einstein–matter initial-data existence, arbitrary initial data, MGHD, SCC or WCCC. Control models and distinct same-spacetime witnesses remain separate results.

## Author and acknowledgment

**He Wang** — International Centre for Theoretical Physics Asia-Pacific (ICTP-AP), University of Chinese Academy of Sciences (UCAS), Beijing, China. [ORCID 0000-0002-1353-391X](https://orcid.org/0000-0002-1353-391X); hewang@ucas.ac.cn.

The author thanks **Li Li (李理), Institute of Theoretical Physics, Chinese Academy of Sciences**.

## License

Project-owned code, manifests, verification records, documentation and historical Markdown/plain-text manuscript sources: [Apache-2.0](LICENSE). Only separately enumerated author-owned PDF appendices use [CC BY 4.0](LICENSES/CC-BY-4.0.txt); this software version includes no PDF. Third-party materials retain their own rights. See [LICENSING.md](LICENSING.md).
