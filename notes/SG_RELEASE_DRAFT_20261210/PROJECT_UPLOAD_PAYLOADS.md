# Project upload status (2026-12-11)

## Smooth Lorentzian Geometry and Focusing

- Slug: `cinf-focusing`
- Project proposal: https://prove2.me/mission-proposals/8fbb11a7-cf7c-4367-a069-a153bd6228d1
- Container state: **Draft**, requested visibility public; not launched
- Current items: **3 references to public Proved nodes**, two scalar goal items and one supporting milestone
- Full source view: 20 entry modules, 228 project modules, 3123 source-spanned public theorem-kind constants (including accessors)
- Manifest: `CINF_THEOREM_MANIFEST.tsv`; actual dependency closure: `CINF_DEPENDENCIES.json`

## C² Actual Causal Geometry and Hawking–Penrose Interfaces

- Slug: `c2-causal-geometry`
- Project proposal: https://prove2.me/mission-proposals/3450cbfe-32ff-4344-839c-c60e7b56ffde
- Container state: **Draft**, requested visibility public; not launched
- Current headline items: **not yet transplanted or accepted**; no scalar node is substituted for a causal-core target
- Full source view: 25 entry modules, 635 project modules, 6395 source-spanned public theorem-kind constants (including accessors)
- Manifest: `C2_THEOREM_MANIFEST.tsv`; actual dependency closure: `C2_DEPENDENCIES.json`
- Exact next-target graph: `C2_PLATFORM_TRANSFER_PLAN.json` (source graph, not server-verified graph)

## Public theorem batch

| Declaration | Accepted public node |
|---|---|
| `SingularityLab.Scalar.deriv_neg_of_pos` | https://prove2.me/theorems/fad13857-29a8-54d1-87da-98703ec18b55 |
| `SingularityLab.Scalar.budget_focusing` | https://prove2.me/theorems/d372306d-9dc2-5122-8955-64a8cd85a233 |
| `SingularityLab.Scalar.classical_focusing` | https://prove2.me/theorems/4b0eb8f7-6da0-5e4b-8189-2517b1ccda4d |

All three publish jobs are PUBLISHED, proof submissions ACCEPTED, theorem readbacks Proved/public. Returned proof SHA256 values match exact uploaded bytes. The source citation explicitly identifies the frozen source and states that the GitHub mirror push is awaiting authentication. `PLATFORM_STATUS.json` is the authoritative per-node overlay; all unlisted declarations are not yet transferred.

The two Projects share the same Lean4.33.1/Mathlib0df444 baseline. Independent witness/control results retain their exact scope. Unresolved P456/P457/Einstein–matter research and downloaded third-party papers are not inserted into this production release.
