# License scope clarification — post-freeze metadata recommendation

Status: recommendation only. Do not edit frozen export `71bfd054da07a745863f0e1afdb08415dc7d9966` or receipt-bound inputs while the isolated/fresh verifier is running. This recommendation changes no mathematical source and no current license file.

The user confirmed Apache-2.0 for code/documentation and CC BY 4.0 for PDFs. The frozen `LICENSING.md:5` says “Author-owned papers and PDFs”, which also appears in Zenodo notes and the two Project descriptions. “Papers” can include `notes/SG_HP_C2_MATHEMATICAL_MANUSCRIPT_D1_20261125.md`, producing an avoidable overlap with the Apache-2.0 documentation default. The precise recommendation is to keep historical Markdown/plain-text manuscript sources with documentation under Apache-2.0 and reserve the CC BY 4.0 exception for explicitly enumerated author-owned PDF files.

The software snapshot currently contains **zero PDF files**. A separate future author-owned PDF should use a linked CC BY 4.0 publication/supplement deposit. The current software deposit can retain one record-wide Apache-2.0 license without mixing in differently licensed paper PDFs. Third-party references, quotations and legal license texts keep their own rights; consulted papers are not automatically included or relicensed.

## Proposed replacement wording

Project-owned Lean source, scripts, theorem manifests, verification records, repository documentation, and historical manuscript source files (including Markdown and plain text) are licensed under Apache License 2.0. Separately enumerated author-owned PDF appendices are licensed under Creative Commons Attribution 4.0 International. No PDF is included in this software release candidate. Third-party works and quoted/reference materials retain their original rights and licenses. A future PDF deposit will use a separate CC BY 4.0 publication or supplement record linked to the Apache-2.0 software record.

## File classes

| Class | Recommended scope | Current export |
|---|---|---|
| Lean production source and audit fixtures | Apache-2.0 | Included |
| Scripts, configuration, theorem/dependency manifests, verification records | Apache-2.0 | Included |
| README, mathematical notes, historical manuscript Markdown/plain text | Apache-2.0 | Included; manuscript status remains historical/unreviewed where stated |
| Author-owned PDF appendix explicitly listed by path/hash | CC BY 4.0 | None selected or included |
| Third-party paper, dependency, quotation/reference artifact | Original rights/license | No downloaded third-party PDF in export |
| Standard license legal texts | Preserve their original text/notices | Apache and CC BY legal texts included |

`LICENSE_FILE_CLASS_MAP_PROPOSED.json` enumerates all 2,115 current tracked export files with source SHA256 and the recommended class. It is a proposed clarification map, not a representation that the ambiguous frozen prose has already been amended.

## Apply after the current freeze gate

1. Keep the original fresh receipt anchored to its original commit/source/bytes.
2. Make a separate metadata-only amendment commit after the verifier completes. Do not change any of the 820 production Lean source files.
3. Harmonize `LICENSING.md`, `.zenodo.json`/REST notes, both public Project descriptions, and the relevant release drafts.
4. Regenerate source checksums and archive extraction/content checks for that new metadata commit; rerun metadata and credential scans. Preserve the source-only mathematical verification relationship explicitly instead of claiming the old receipt validates newly changed archive bytes.

No amendment is applied by this document.
