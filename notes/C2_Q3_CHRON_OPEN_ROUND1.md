# C² Q3 chronology openness round 1

Registered before production edits, from relation-algebra checkpoint 328c29dc.
Scope: prove actual C² chronology openness with actual finite piecewise timelike curves:

`∀ {x y}, S.C2Chron x y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
  ∀ x' ∈ U, ∀ y' ∈ V, S.C2Chron x' y'`.

The space-time S is arbitrary LorentzSpacetimeC2; no smooth source, no global bridge or new
assumptions. Prove one-sided endpoint stability using localComparisonAt_exists and a short
initial/final curve segment; then compose using C2Chron.trans. Definitions remain unchanged.
Push-up, limit curves, Q4/Q5 and B remain separate open targets.

Budget: one new production module C2ChronOpen, one root import, focused audit/negative control,
under 20 MiB tracked evidence and under 100 MiB build output; no dependency update, clean build
or fresh whole closure. A single Lean/compiler/checker process at a time in this project.

Positive control: source elaboration, exact target on arbitrary C² S, actual open I+/I- consumers,
explicit artifact emission, printed axiom closure, non-fresh module kernel replay and root import.
Negative control: an overstrong missing-initial-relation attempt must fail for its intended
missing premise. Independent review checks the finite-curve class, endpoints, chart containment,
open neighborhoods, and lack of smooth/global-premise dependence. Evidence binds current SHA.

Current resources checked at prior checkpoint: disk 87%, about 1.4 TiB available memory, no project
lock/heavy verification process. Independent agent drafting/compiling only its /tmp file; parent
will serialize any project compile with it. The previous relation-algebra receipt is preserved.

## Draft preservation checkpoint (2026-11-15)

The independently drafted source and both development logs are now preserved under
`logs/c2_q3_chron_open_round1/draft/`, with SHA256 and provenance in
`preservation_receipt.json`. The drafting agent observed single-file elaboration rc=0
(session 61483, empty v2 log); this preservation step did not rerun Lean.
No production module, explicit OLean emission, new-module kernel replay, negative control
or independent semantic acceptance has been completed for chronology openness.
This is a compilable draft, not a library-level or final A acceptance.
Next: integrate the saved draft within this round's existing budget, then complete scoped
verification; push-up/limit curves, Q4/Q5 and nonvacuous B remain open.

## Scoped production results

- Added `C2ChronOpen.lean` and root import; C² is metric regularity, curves are the existing
  actual finite piecewise C¹ future-timelike class. Definitions unchanged.
- Source elaboration with explicit OLean/ILean emission, arbitrary-C² exact-type/consumer audit,
  non-fresh module kernel replay and root import all rc=0.
- Nine axiom closures contain only propext, Classical.choice and Quot.sound.
- The missing-chronology negative control returns rc=1 for True versus C2Chron, as intended.
- Independent semantic review ACCEPT: actual arbitrary C² scope, endpoints, inner/outer chart
  containment, neighborhood stability and non-circular use of committed transitivity checked.
- Exact source/artifact/log hashes and commands are in `logs/c2_q3_chron_open_round1/receipt.json`.
- No clean/fresh whole-closure run; this closes chronology openness only, not full Q3 or A/B.

Next: actual mixed push-up in both directions using the existing local comparison, then limit
curves/boundary generation.
