# Inventory method

The authoritative input is the Lean environment imported from the production root, exported by ExtractReleaseInventory.lean. Names, types (all binders), axiom closures, source spans and type/proof dependency edges come from elaborated declarations. Module imports come from environment metadata.

The TSV files list public, source-spanned theorem-kind constants; this includes structure accessors and is not a count of independent mathematical results. Compiler auxiliaries and private helpers remain in DECLARATIONS.jsonl. Both Projects are overlapping thematic views, not a disjoint partition by file name or regularity. Every production module is retained in the repository master source inventory; modules outside the current entry closures are listed in REPOSITORY_SUPPORT_MODULES.txt.

The source hash for each module was checked byte-for-byte against the frozen Git commit. The project-specific platform transformations, server acceptance, clean release archive and fresh verification are separate gates. A Lean theorem proves its type with all hypotheses; it does not assert that those hypotheses hold in every spacetime. Independent control witnesses and open research obligations retain their own status.
