# Singularity Theorems Formalization

A Lean formalization of Lorentzian focusing and causal geometry, by **He Wang**.

| Project | Scope |
|---|---|
| Smooth Lorentzian Geometry and Focusing | Scalar and matrix focusing, Jacobi and index geometry, smooth spacetime interfaces, averaged criteria and explicit witnesses |
| C² Actual Causal Geometry and Hawking–Penrose Interfaces | Actual maximal affine domains, trapped carriers, post-focal causal exits, causal contradiction and typed finite affine endpoints |

The two Projects share one library and overlapping dependencies. Each declaration retains all its hypotheses. The source inventory distinguishes theorem-kind accessors from independent mathematical results; its row counts are not a novelty claim.

## Build

Pinned to Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake build SingularityLab
# A single-file check must pass the option explicitly:
lake env lean -DautoImplicit=false SingularityLab/Scalar/BudgetFocusing.lean
```

## Inventories and verification

See [the release plan](notes/SG_RELEASE_DRAFT_20261210/RELEASE_PLAN_DRAFT.md), [C∞ theorem manifest](notes/SG_RELEASE_DRAFT_20261210/CINF_THEOREM_MANIFEST.tsv), [C² theorem manifest](notes/SG_RELEASE_DRAFT_20261210/C2_THEOREM_MANIFEST.tsv), [inventory method](notes/SG_RELEASE_DRAFT_20261210/MANIFEST_METHOD.md), and [pre-release checklist](notes/SG_RELEASE_DRAFT_20261210/RELEASE_VERIFICATION_CHECKLIST.md). The machine-readable declaration inventory includes exact qualified names, printed types, axiom closures, source spans, and statement/proof dependency edges. See also [selected theorem highlights](notes/SG_RELEASE_DRAFT_20261210/THEOREM_HIGHLIGHTS.md), [platform transfer status](notes/SG_RELEASE_DRAFT_20261210/PLATFORM_STATUS.json), and [metadata amendment scope](notes/SG_RELEASE_DRAFT_20261210/METADATA_AMENDMENT_STATUS_20261211.md). Current receipts are in [verification/](verification/); [SOURCE_BASELINE.md](SOURCE_BASELINE.md) states their precise scope. Version 0.1.0 remains a release candidate. The original export commit `71bfd054da07a745863f0e1afdb08415dc7d9966` passed the independent 22-step cold-build/full-root-fresh run; see [the portable report](verification/isolated_release_20261211/ISOLATED_VALIDATION_REPORT_20261211.md). Later metadata-only commits retain exactly the same 820 production source files. The fresh receipt continues to bind original 71bfd, while each later archive has separate content/checksum checks. No DOI or public-project approval is claimed.

This work does not assert an Einstein–matter existence theorem, arbitrary initial-data result, MGHD, SCC or WCCC. A local focusing result is not by itself a global singularity theorem. Control models and distinct same-spacetime witnesses remain separate.

## Author

He Wang — International Centre for Theoretical Physics Asia-Pacific (ICTP-AP), University of Chinese Academy of Sciences (UCAS), Beijing, China. [ORCID 0000-0002-1353-391X](https://orcid.org/0000-0002-1353-391X); hewang@ucas.ac.cn.

## Acknowledgments

The author thanks Li Li (李理), Institute of Theoretical Physics, Chinese Academy of Sciences.

## License

Project-owned code, documentation and historical Markdown/plain-text manuscript sources: [Apache-2.0](LICENSE). Only separately enumerated author-owned PDF appendices use [CC BY 4.0](LICENSES/CC-BY-4.0.txt); this software candidate contains no PDF. Third-party materials retain their own licenses; see [LICENSING.md](LICENSING.md).
