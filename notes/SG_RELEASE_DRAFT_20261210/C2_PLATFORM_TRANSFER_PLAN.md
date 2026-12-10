# C² platform transfer plan — offline preflight

Source baseline: `071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`. This plan reads accepted semantic inventory only. It runs no Lean process and changes no platform state. The C² target transfer remains **not yet generated, compiled, uploaded, or server verified**. A source dependency graph is not a server-verified node graph.

## Exact targets

- **headline_causal_core**: `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves` — `SingularityLab/Geometry/C2HP1970PrimaryCurves.lean:61–71`.
  Its module import closure has 400 project modules; declaration reachability with that closure’s 13 instance roots has 1274 constants (1255 source-spanned).

- **headline_primary_curve_finite_endpoint**: `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_geometric_primaryCurves` — `SingularityLab/Geometry/C2HP1970PrimaryCurves.lean:73–86`.
  Its module import closure has 400 project modules; declaration reachability with that closure’s 13 instance roots has 2161 constants (2114 source-spanned).

- **headline_typed_ricci_finite_endpoint**: `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_ricci` — `SingularityLab/Geometry/C2HP1970RicciProof.lean:22–32`.
  Its module import closure has 363 project modules; declaration reachability with that closure’s 13 instance roots has 2005 constants (1961 source-spanned).

- **support_typed_causal_core**: `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore` — `SingularityLab/Geometry/C2HP1970CausalCoreProof.lean:56–63`.
  Its module import closure has 353 project modules; declaration reachability with that closure’s 13 instance roots has 1203 constants (1186 source-spanned).

- **support_no_compact_causal_disconnection**: `SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP` — `SingularityLab/Geometry/C2HP1970CausalCoreProof.lean:29–39`.
  Its module import closure has 353 project modules; declaration reachability with that closure’s 13 instance roots has 1132 constants (1115 source-spanned).

The primary-curves causal core retains connectedness, four-dimensionality, primary-curve chronology, all-maximal-causal conjugacy and the future-or-past trapped-set disjunction. The primary-curves endpoint target retains primary-curve chronology, unit-timelike Ricci and antisymmetric causal genericity predicates, plus its typed area initial alternatives. It exhibits an actual maximal causal geodesic with domain D and a finite upper or lower affine bound not attained in D. The Ricci target proves the exact `C2HP1970RicciStatement`; its Jacobi/expansion initial predicate is not silently replaced by the primary area predicate. Exact printed Lean types and direct dependencies are preserved in the JSON. No assumed global-core provider replaces any target; no `GlobalCore`-named provider occurs in this computed closure.

## Reachability and provisional bundle scale

- 400 participating project modules; 13 explicit instance roots.
- 2194 reachable constants, including 47 spanless companions kept until traversal is complete; 2147 source-spanned candidates.
- 287 modules own source-spanned surviving declarations; 110 imported modules have no reachable constants, and 113 have no source-spanned survivors (the latter also includes spanless-only modules).
- 534 non-private definition/inductive/instance candidates in 115 source modules. This is a provisional per-module grouping, not the final bundle count.
- 1590 source-spanned theorem-kind constants include 124 candidates contained in structure spans; such accessors must be supplied by the enclosing bundle rather than re-declared.
- 13 source-spanned private helpers are proof-only candidates; 0 private type/definition blockers were found. Spanless private companions regenerate automatically.
- 82 theorem dependencies of definition material require proved bundle treatment or further authoritative classification; 7 theorem-valued type-dependency edges are recorded for review.
- 63 public names need an ASCII/platform-name decision through Stage2 reference ranges. All five chosen target names are already conservative ASCII.
- Final platform node and bundle counts are deliberately unset: Stage2 proof lengths, wrappers, complete spans and references have not been obtained.

One spanless generated congruence lemma is attributed in the full-root environment to SG40Ctl outside the actual target import closure; it is traversed and then regenerated, not treated as an independent source module or platform node. All source-spanned survivors belong to the 400 participating modules.

Constructors are explicitly traversed because structure field types live in constructor types. Every inventoried constructor’s semantic parent is checked to be an inductive direct type dependency. Instances are rooted across the whole participating import closure even when elaborated proof terms omit them. No declaration is selected or split with source regex.

## Next official Stage2 extraction

2 scalar oracle files are present inside the participating set; they require source/hash receipt confirmation before reuse. The other **398 modules** need official Stage2 extraction. The JSON contains the complete dependency order, module waves, sizes, source hashes and all blockers. The next foundation batch is:

- `SingularityLab.Analysis.C1FlowGronwall` → `SingularityLab/Analysis/C1FlowGronwall.lean`
- `SingularityLab.Analysis.LinearODE` → `SingularityLab/Analysis/LinearODE.lean`
- `SingularityLab.Analysis.Nemytskii` → `SingularityLab/Analysis/Nemytskii.lean`
- `SingularityLab.Analysis.ParamIntegral` → `SingularityLab/Analysis/ParamIntegral.lean`
- `SingularityLab.Analysis.ParamIntegralS` → `SingularityLab/Analysis/ParamIntegralS.lean`
- `SingularityLab.Analysis.Partial` → `SingularityLab/Analysis/Partial.lean`
- `SingularityLab.Geometry.C2SlowSmoothCutoff` → `SingularityLab/Geometry/C2SlowSmoothCutoff.lean`
- `SingularityLab.Geometry.C2SmoothVelocityIntegral` → `SingularityLab/Geometry/C2SmoothVelocityIntegral.lean`
- `SingularityLab.Geometry.Lorentz` → `SingularityLab/Geometry/Lorentz.lean`
- `SingularityLab.MatrixODE.Calculus` → `SingularityLab/MatrixODE/Calculus.lean`
- `SingularityLab.Analysis.C1FlowLocal` → `SingularityLab/Analysis/C1FlowLocal.lean`
- `SingularityLab.Analysis.FlowSmooth` → `SingularityLab/Analysis/FlowSmooth.lean`
- `SingularityLab.Geometry.C2SmoothPhaseCorner` → `SingularityLab/Geometry/C2SmoothPhaseCorner.lean`
- `SingularityLab.Geometry.LeviCivita` → `SingularityLab/Geometry/LeviCivita.lean`
- `SingularityLab.MatrixODE.Riccati` → `SingularityLab/MatrixODE/Riccati.lean`
- `SingularityLab.Scalar.LocalBudget` → `SingularityLab/Scalar/LocalBudget.lean`
- `SingularityLab.Analysis.C1FlowVar` → `SingularityLab/Analysis/C1FlowVar.lean`
- `SingularityLab.Geometry.C2Defs` → `SingularityLab/Geometry/C2Defs.lean`
- `SingularityLab.Geometry.Curvature` → `SingularityLab/Geometry/Curvature.lean`
- `SingularityLab.MatrixODE.Amplitude` → `SingularityLab/MatrixODE/Amplitude.lean`

The run template, to be used only by the designated verifier, is:

```sh
lake env lean --run release/publish_20261211/tools/extract_sketch_info.lean <source-file.lean> SingularityLab
```

Stage2 must cover every participating module, not just the three target files or modules with surviving declarations. Re-run it after any source transformation. Its command/proof/ref/private-token ranges govern all subtraction, proof cuts and renames.

## Required completion gates

1. Run official Stage2 oracle for every remaining participating module on exact source bytes; obtain command/proof/ref/private-token ranges.
2. Join semantic rows to Stage2 command facts by containment and userName for privates. Treat structure-contained accessors as provided by their enclosing bundle.
3. Use oracle proof lengths, cross-file usage and other official promotion signals to choose nodes/helpers; preserve any theorem needed by def bodies as proved definition material; compute bundle dependency fixpoint.
4. Apply subtraction and conservative name changes only through official ranges; retain section variables, local notation, wrappers, and union of transitive external imports.
5. Build exact Definitions/Thm/Sol bytes, check top-level solution and no own-target import, compare every transformed printed type with original (only universe display names may differ), and audit actual axioms.
6. Publish definitions then theorem stubs then solutions in dependency order; record terminal PUBLISHED and successful proof-verification job IDs. Proposal Draft state is not theorem/proof acceptance.
7. Set exact primary targets/milestones only after their server-verified node graph exists; retain all mathematical hypotheses and both finite-endpoint directions.

Original source links must use the actually pushed export commit; the old development commit is absent from the new public repository history. This plan allocates no immutable theorem name, publishes no definition or theorem, verifies no solution, and completes no Project.
