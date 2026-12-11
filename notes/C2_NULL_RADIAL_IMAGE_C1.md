# Actual C² single-piece null radial image

Registered before production source and compiler runs, 2026-11-18.
Continue the same A/B/V Goal; completion criteria are unchanged.

For any actual `LorentzSpacetimeC2`, internally available `LocalComparisonAt`
data, and an actual `CCPiece c a b` which stays in the outer ball and whose
endpoints are in the inner ball and are not chronologically related, prove:

* A continuous, strictly increasing `theta` on `[a,b]`, with values in `[0,1]`
  and endpoint values `0,1`, satisfies `c t = radialC ... (theta t)` everywhere
  on the closed interval, including both endpoints.
* This very same `radialC` is an actual nonzero future causal piece, an actual
  spacetime geodesic on `(-kappa,1+kappa)`, and has null velocity on `[0,1]`.
* The original and radial closed-interval images are exactly equal.

Use positive radial log derivative from `C2NullRadialRigidity`. Normalize by
the fixed-base log time, differentiate to zero on the connected interior,
and use strict monotonicity of log time and continuity to handle endpoints.
Do not add non-return, nonzero-log, or pre-existing-geodesic assumptions.
The audit must instantiate actual local data and use actual frontier
achronality; omitting endpoint nonchronology is the negative control.

This proves one C¹ piece follows one null geodesic up to increasing
reparametrization. It does not prove original affine parametrization, PW
corner removal, a global boundary generator, or the HP global contradiction.
An inherited finite-splice wrapper is reviewed separately and is not a
substitute for this original-curve result.

Verify source, actual consumer, expected-failure negative, module kernel
replay, standard public axiom closure, independent source-bound semantics.
Run one monitored Lean/checker at a time with unique logs; preserve failures.
At most four source attempts; 5 MiB evidence and 30 MiB new artifacts.
No prohibited proof mechanism, smooth conversion, external global bridge,
obligation field, extra global hyperbolicity or Cauchy assumption.
A/B/final V remain open; no final clean build or fresh whole closure this round.
