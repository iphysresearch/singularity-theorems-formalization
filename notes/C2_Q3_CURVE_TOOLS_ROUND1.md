# C² Q3 curve tools round 1 (2026-11-15)

## Scope and acceptance

Advance arbitrary-C² Q3 toward push-up by adding reusable facts for the registered finite
piecewise causal/timelike curve class: continuity on its closed parameter segment and restriction
to a strictly shorter closed subsegment. These are prerequisites used explicitly by the smooth
push-up proof's supremum argument. They do not assert openness of C² chronology, push-up, a
limit-curve theorem, or global HP.

Budget: one existing Lean source module, one focused audit, and small logs only; no full root build,
fresh closure, dependency update, cache cleaning, or worktree cleanup. Positive control: compile the
changed C² causal-curve module and focused API/type examples. Negative control: retain a check that
the Q4-only data still cannot discharge Q5, without reusing stale imported declarations as source
verification. Reuse older closure evidence only for the source revision named in its receipt.

## Mathematical dependency

The smooth push-up proof uses `PW.continuousOn`, `PW.restrict`, and openness of chronology. The
first two already exist generically for the older `PW` predicate, but were not exposed for the C²
`PWC2` predicates. This round specializes them without adding assumptions. C² chronology openness
and the resulting push-up theorem remain the next separate targets.

## Verification results

- Direct `C2CausalPW.lean` elaboration: rc=0, no diagnostics.
- Explicit OLean emit with `-o/-i`: rc=0; source and emitted OLean hashes are recorded in the round logs.
- `audit/C2Q3CurveToolsCheck.lean`: rc=0; all six public helpers use only `propext`, `Classical.choice`, and `Quot.sound`.
- Existing Q4/Q5 positive expected-type check: rc=0. Q4-only negative control: expected rc=1 with a type mismatch showing `C2Q4CompactnessData` cannot construct `C2Q5Data`.
- Early source and stale-OLean audit attempts failed and remain in the round directory; they were not treated as passes. No full-project build, fresh closure, or formal P-03 acceptance run was performed.
