# Release verification checklist draft

Repository slug	singularity-theorems-formalization
Author	He Wang
Frozen baseline	071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7

## Per-project source checks

- [x] Bind all 820 production source files byte-for-byte to the exact frozen source commit and manifest hashes
- [x] Generate CINF/C2 theorem manifests from Lean environment metadata, including actual types, dependencies, axioms and source hashes
- [x] Compile C∞20/C²25 exact entry modules with `lake env lean -DautoImplicit=false` (expanded-entry receipt)
- [x] Cold-build the root `SingularityLab` in the independent clone of export 71bfd (820 own modules, 9,526 jobs)
- [x] Generate both entry import closures from actual Lean module metadata; shared dependencies are explicit
- [x] Audit all 13,120 exported declaration constants: only `propext`, `Classical.choice`, and `Quot.sound` occur
- [x] Scan all 820 production modules: zero findings; historical negative audit fixtures remain separately identified
- [x] Run actual `lake env leanchecker --fresh SingularityLab` over the entire original 71bfd root/dependency closure (real rc0)
- [x] Check original frozen export SHA256 coverage; metadata-amended archive gets its own extraction/hash receipt

## Metadata checks

Release candidate: `0.1.0`. Draft publication date: `2026-12-11`; replace with the actual publication date at deposition.


- [x] Record user-confirmed He Wang, ICTP-AP/UCAS, ORCID `0000-0002-1353-391X`, and `hewang@ucas.ac.cn`
- [x] Record acknowledgment institution for Li Li: Institute of Theoretical Physics, Chinese Academy of Sciences
- [x] Record user-confirmed Apache-2.0 for project-owned source/docs and CC BY 4.0 for author-owned PDFs
- [x] Record two Project titles and slugs in PROJECT_CINF.md and PROJECT_C2.md
- [x] Record that no Zenodo community is designated
- [x] Record repository owner `iphysresearch` and slug `singularity-theorems-formalization`
- [ ] Verify remote repository existence and authenticated write access

## External release checks

- [x] Verify the public remote repository `iphysresearch/singularity-theorems-formalization` exists (created by the author)
- [ ] Push the source-candidate branch; create release tags only after release-specific validation
- [ ] Create the Zenodo concept record and upload the approved archive
- [ ] Record DOI, release URL, and public checksums
- [ ] Upload the two Project manifests and evidence links to Prove2Me
- [ ] Download and recheck every public archive

Two Prove2Me proposal containers now exist with status Draft and requested visibility public. This is not public launch, proof acceptance or Project completion. GitHub existence is confirmed; authenticated write access still needs a successful push. Zenodo deposition has not been executed.

## First platform batch

- [x] Compile the exact three publication statements and three sorry-free solutions
- [x] Compare all original and transformed types: byte-identical printed types
- [x] Verify the three proved dependency mirrors use only standard axioms
- [x] Record server publish-job and proof-verification acceptance for first six nodes plus one definition; download and match all proof bytes
- [x] Add the accepted six-node/one-definition references to the C∞ proposal, set its scalar goals and supporting milestone
- [ ] Finish the C² declaration transplant and its own server verification
- [ ] Human self-audit and submit complete proposal items for platform review

## Isolated verification binding

All 22 exclusive validation steps passed for original export commit `71bfd054da07a745863f0e1afdb08415dc7d9966`; the cold build built 820 project modules, MathlibBuilt0, and the full-root `--fresh` returned real rc0. The portable receipt is `verification/isolated_release_20261211/release_isolated_20261211_r1.receipt.json` in the export. Later metadata-only commits preserve all 820 production source bytes and the Lean/Mathlib pins. This is not a claim that the old receipt replayed newly changed metadata/archive bytes. Platform progress remains the separate snapshot in PLATFORM_STATUS.json.

Final source-wide verification is bound to 71bfd, not a claim of kernel checking newly changed archive metadata. Source equality and archive/metadata checks for descendants are explicit in their separate receipts. The complete platform Project transfer/public launch, GitHub push, final tags and Zenodo deposition remain open.
