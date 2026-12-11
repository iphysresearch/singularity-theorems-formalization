# Exact accepted platform sources

`definitions/Definitions` contains 167 public definition modules: one scalar definition from Mission I and 166 C² context modules (45 earlier modules plus 121 proof-context modules). The eight C² mission definition references are a subset of the earlier 45, not extra modules.

`theorems/Theorems` contains 466 complete proof-bearing mirrors: 460 C² results and six scalar Mission I results, all with their original statements. `solutions/Solutions` contains 466 exact accepted solution files: six from Mission I and 460 from Mission II's proof closure. The two repaired R12 solution files were selected from the final manifest; the other 458 solutions retain their individually bound original paths and bytes.

`problem-templates/Theorems` contains 466 intentionally incomplete platform statement interfaces (460 C² and six scalar) (`by sorry`). These preserve the actual published problems, are isolated from the production root and are not proofs. Complete accepted solutions and mirrors do not use these placeholders to claim closure. The production library builds from `SingularityLab.lean`; platform imports use their own `Definitions`/`Theorems` module paths.

Current module, source-path, ID, dependency and hash mappings are in `../projects/`. Historical local type/value/standard-three-axiom verification lineage and exact server responses are in `../verification/prove2me/`.
