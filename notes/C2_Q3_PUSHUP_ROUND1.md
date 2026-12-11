# Actual C² mixed push-up round 1

Registered after chronology openness checkpoint `ed01ce1f`, before production edits. An
independent uncompiled `/tmp/C2PushUpDraft.lean` already exists; this is disclosed draft work,
not a claim that registration preceded discovery of the proof.

Scope: for arbitrary `LorentzSpacetimeC2`, with its existing finite piecewise C¹ curve classes,
prove both actual global relations:

```
C2Caus x y → C2Chron y z → C2Chron x z
C2Chron x y → C2Caus y z → C2Chron x z
```

No smooth-source metric, dimension restriction, curvature assumption, causality assumption,
global bridge or time-reversal interface may be added. Definitions remain unchanged.
Use the now-proved chronology openness, compact parameter interval extrema of the closed bad
time set, and `localComparisonAt_exists` to propagate closed/strict log-cone relations along
short actual timelike/causal subcurves. `C2Chron.trans` joins the remaining curve segments.

Budget: one new production module `C2PushUp`, one root import, one exact-type/consumer/axiom
audit and one negative control, under 20 MiB tracked evidence and under 100 MiB new build
output. No dependency changes, isolated clean build or fresh whole-closure run in this round.
One project Lean/compiler/checker process at a time.

Acceptance: explicit source/artifact emission, arbitrary-C² exact theorem types, a three-step
actual mixed consumer, printed axiom closures restricted to the registered standard three,
non-fresh new-module kernel replay, root import, negative missing-timelike-premise failure for
the intended type mismatch, independent semantic review of relative closedness, extrema,
inner/outer chart containment, endpoints and proof dependency. Bind commands, rc and hashes.

This closes mixed push-up only. Limit curves, boundary generation, the full Q3/Q4/Q5 bridge,
the final A theorem and the B nonvacuous witness remain open.

## Scoped production results

Both `C2Caus.trans_chron` and `C2Chron.trans_caus` are proved for arbitrary actual C² metrics.
The exploratory draft elaborated rc=0 on its first check; production proof bodies are unchanged.
Source emit, arbitrary-C² exact-type/three-step consumer audit, non-fresh module kernel replay
and root import all rc=0. Both axiom closures contain only the registered standard three.
The missing-timelike control fails rc=1 for C2Caus versus C2Chron as intended.
Independent semantic review ACCEPT; exact production/draft hashes and findings in
`logs/c2_q3_pushup_round1/semantic_review.json`, full receipt in that directory.
No clean/fresh whole closure. Next: causal limit curves and boundary generation; Q4/Q5 remain
open, A OPEN, B OPEN_WITH_CONTROLS.
