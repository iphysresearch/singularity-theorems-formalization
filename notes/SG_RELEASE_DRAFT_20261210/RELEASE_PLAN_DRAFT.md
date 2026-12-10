# Singularity Theorems Formalization release plan

Status (2026-12-11): metadata confirmed; production-root and semantic inventory checks passed. Both Prove2Me proposal containers have been created as Drafts. The public GitHub repository exists; the first source push and all final release tags/Zenodo deposition remain pending.

## Recommended public structure

One repository with two visible Prove2Me Projects and one research archive.

- `cinf-focusing` — Singularity Theorems I: C∞ Lorentzian Geometry and Focusing
- `c2-causal-geometry` — Singularity Theorems II: C² Causal Geometry and Hawking–Penrose Interfaces
- `research/` — P456/P457, prospective Einstein–matter bridges, historical logs, and open obligations

Controls such as BounceWindow, G2, Brinkmann, PlaneWave, Gowdy, RadialWarp, FLRW, and Minkowski remain attached to the relevant Project as control collections. They are not presented as the main theorem.

## Recommended repository

- Owner: `iphysresearch`
- Repository slug: `singularity-theorems-formalization`
- Display name: `Singularity Theorems Formalization`
- Proposed URL: `https://github.com/iphysresearch/singularity-theorems-formalization`
- Local Lean namespace: `SingularityLab`
- Frozen source baseline: `071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`

## Version lines

The release candidate is version `0.1.0`; this is not a verified release until the checklist is complete.

- `cinf-v0.1.0` for the smooth focusing Project
- `c2-v0.1.0` for the C² causal Project
- `research-2026-12-10` for the research archive

The repository can later publish a combined release after both Project manifests have independent verification records.

## Proposed release boundaries

The C∞ Project contains the smooth Lorentzian, Jacobi, Raychaudhuri, Riccati, index, conjugate and focal interfaces together with explicit control examples.

The C² Project contains actual C² causal geometry, compact normalized directions, fixed-scale expansion, focal/post-focal exits, two-sided maximal geodesic development, p.538 causal-core consumers and typed p.544 endpoint consumers.

The research archive contains P456/P457 and later research files. P457 currently has a fixed-coordinate Gamma quadratic jet, actual local/geodesic and origin-Ricci consumers, while moving-jet alignment and the global Einstein–matter chain remain open.

## Required verification before release

Each Project receives its own source manifest, theorem index, dependency closure, Lean command log, axiom report, forbidden-token scan, fresh-kernel result, and SHA256 manifest. The full repository release also receives an archive extraction check.

The frozen 2026-11-26 full-root receipt is evidence for the frozen commit only. It is not reused as the sole proof of a new Project-specific archive.

## Author and acknowledgments

- Author: He Wang
- GitHub: `iphysresearch`
- Affiliation: International Centre for Theoretical Physics Asia-Pacific (ICTP-AP), University of Chinese Academy of Sciences (UCAS), Beijing, China
- ORCID: `0000-0002-1353-391X`
- Contact: `hewang@ucas.ac.cn`
- Acknowledgment: Li Li (李理), Institute of Theoretical Physics, Chinese Academy of Sciences

## Confirmed licenses

Project-owned source code, scripts, manifests, verification records, repository documentation, and historical manuscript Markdown/plain-text sources are licensed under Apache-2.0. Only separately enumerated author-owned PDF appendices use CC BY 4.0; this software candidate contains no PDF. A future PDF deposit will use a separate linked CC BY 4.0 publication/supplement record. Third-party dependencies and reference materials retain their original licenses.

## External release order

1. Record the confirmed plan and metadata (completed by user instruction).
2. Export an allowlisted publication snapshot from the frozen baseline, preserving the development checkout.
3. Generate and verify both Project manifests.
4. Add repository metadata and license files.
5. Create the GitHub repository and push the approved branches and tags.
6. Create the Zenodo concept record and deposit the approved tagged archive.
7. Upload the two Project manifests and evidence links to Prove2Me.
8. Download and verify every public archive and record the resulting DOI and checksums.
