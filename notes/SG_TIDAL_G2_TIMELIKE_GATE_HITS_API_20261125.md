# G2 actual fast timelike family hits BOTH prescribed gates

2026-11-25 +08. **NOTCOMPILED. Pure notes proof candidate only.**
No Lean/lake/leanchecker/scanner/validator was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler. Candidate
`notes/SG_TIDAL_G2_TIMELIKE_GATE_HITS_20261125.lean.txt`, intended module
`RadialWarpTimelikeGateHits`, 15 proposed public declarations.

Prerequisites: the sealed `RadialWarpGateComponent` topology and `RadialWarpGateGeometry`
actual restriction candidates. Their former timelike two-gate premise is discharged here by a
concrete analysis proof; neither candidate has been relabeled as compiled by this note.
The pure gate estimate does NOT depend on the uncompiled normalized-frame/matrix stability modules.

## Actual points, clocks and norm

The actual prescribed cosmic height is `height=1/32`. The reference points are exactly

`pointPlus = nullCirclePoint height (angularClock collarWarp height)`,
`pointMinus = nullCirclePoint (-height) (angularClock collarWarp (-height))`.

Here `angularClock a t=∫₀ᵗ1/a(u)du` is the canonical null **cosmic-time** angular primitive;
it is not the null affine angle evaluated at the same numeric t. The actual timelike cosmic point is

`timelikeCosmicPoint p t = nullCirclePoint t (timelikeAngularClock collarWarp p t)`,
`Bp(t)=∫₀ᵗp/[a(u)sqrt(a(u)²+p²)]du`.

The common coordinate formula is `nullCirclePoint(t,θ)=exp(t)(cosθ,sinθ,0,0)` in the actual
`Minkowski.E4 = Fin 4 → ℝ` with its existing **Pi/sup norm**. No Euclidean norm is silently
substituted; gate balls use this same existing Metric.dist.

## Explicit scalar rationalization and signed integral estimate

For p>0, 1≤A≤sqrt2, let R=sqrt(A²+p²). The draft first proves R≥p>0 and the exact identity

`1/A − p/(A R) = A/[R(R+p)]`.

Only after proving all denominator factors nonzero does it clear fractions, using the actual
square-root identity R²=A²+p². Since R(R+p)≥2p² and A≤sqrt2, it derives

`0 ≤ 1/A − p/(A R) ≤ sqrt2/(2p²)`.

For a genuine smooth warp with the actual two bounds, both angular densities are continuous and
interval-integrable on [0,t] for **every signed real t**. The proof rewrites the actual difference
of primitive integrals using `intervalIntegral.integral_sub` and then the true finite-interval
integral norm estimate. It obtains

`|Bp(t)−Bnull(t)| ≤ |t|sqrt2/(2p²)`.

Consequently at both t=height and t=-height the explicit bound is precisely

`|Bp(±h)−Bnull(±h)| ≤ h sqrt2/(2p²)`.

The negative gate is not inferred by assuming evenness of a or oddness of Bp. It follows from the
same signed integral theorem, so no unstated warp symmetry is needed.

## True coordinate Lipschitz estimates and actual gate distances

The draft applies the Mathlib real sin/cos 1-Lipschitz inequalities coordinate by coordinate and
proves in the actual E4 Pi/sup norm

`dist(nullUnitPoint θ,nullUnitPoint φ)≤|θ−φ|`,
`dist(nullCirclePoint(t,θ),nullCirclePoint(t,φ))≤exp(t)|θ−φ|`.

Together with the signed angular estimate this yields the actual raw-point distance bound

`dist(timelikeCosmicPoint(p,t),cosmicNullPoint(t)) ≤ exp(t)|t|sqrt2/(2p²)`.

Since exp(-h)≤exp(h), one actual explicit positive constant works for both gates:

`C = exp(h) h sqrt2 / 2 > 0`,
`dist(timelikeCosmicPoint(p,h),pointPlus)≤C/p²`,
`dist(timelikeCosmicPoint(p,-h),pointMinus)≤C/p²`.

Every t/profile/point here is the actual collarWarp and actual Gate point definition.
The estimate never treats the two gate points as arbitrary control variables.

## Two controls are proved simultaneously, at arbitrarily large p

For every ε>0 and every real lower target P, the explicit choice

`p=max(1,max(P,sqrt(C/ε)))+1`

is positive, exceeds P and has p²>C/ε. Therefore C/p²<ε and both prescribed open gate ball
inequalities hold. `exists_fastTimelikeGateControl_above` proves

`∃p>0, P<p ∧ FastTimelikeGateControl ε p`.

The ordinary existence wrapper sets P=0. The inverse-parameter wrapper sets P=δ⁻¹ and, for any
proved δ>0, supplies the SAME p satisfying both gate controls and

`0<q=p⁻¹<δ`.

Thus one may intersect these actual gate controls with the already drafted normalized-matrix
stability interval. That later matrix conclusion depends on the NOTCOMPILED normalized clocks/
identities/full3-frame/actual-principal2-tidal/stability candidates and the positive-affine matrix
transport; this module does not claim their compilation, actual timelike negative M or focusing.
Here δ is an ordinary explicit scalar argument to the pairing theorem, not an unproved gate
control or a final witness field. Gate control existence itself has no such δ premise.

## Actual same gated spacetime timelike witness

`exists_actualGateTimelikeLine` invokes the existing actual GateGeometry whole-image/restriction
consumer with the proved two-gate control, and returns an actual unit-family member with its
actual complete-timelike-line test predicate. Its p is positive and the actual proof of the two
controls is included as a dependent witness. No unresolved gate-control hypothesis remains.

`gateSpacetime_nonemptyTimelike` removes that dependent packaging and supplies the actual complete
family nonemptiness. `gateSpacetime_nonemptyBoth` combines it with the already actual canonical null
line consumer on exactly the SAME `gateSpacetime ε`, for every ε>0. The topology/geometry candidate
already proves the carrier is the actual anchor connected component and retains the whole S³;
this note does not replace those proofs by a fictitious witness-transfer assumption.

## Exact remaining obligations

This entire source and both GateComponent prerequisites still need root-only Lean elaboration,
root imports, actual public-type/axiom receipts and independent semantic review. Compiler/tactic
issues are not excluded by the source-only derivation. No command here is a validation receipt.
The normalized finite-matrix high-p pairing, actual complete-line crossing/gate rigidity and
ALL prescribed lines satisfying proposed N remain OPEN. These complete test-family witnesses do
not by themselves prove those universal conditions or a final G2 strictness instance. The total
G1/G2/G3/new final V goal remains ACTIVE; no old ABV receipt is reused.
