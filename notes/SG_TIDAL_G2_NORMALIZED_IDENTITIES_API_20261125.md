# Positive-q normalized clocks and the actual unit-p family

2026-11-25 +08. **NOTCOMPILED. Pure notes draft; no Lean, lake or verification run.**
Only the new draft, this API and its own readback metadata are written. Production, root imports,
audit, scripts and HEAD are untouched. Root remains sole serial compiler.

Candidate: `notes/SG_TIDAL_G2_NORMALIZED_IDENTITIES_20261125.lean.txt`.
Intended module: `SingularityLab.Geometry.RadialWarpNormalizedIdentities`.
It imports the NOTCOMPILED normalized-clock candidate and the actual compiled
`RadialWarpTimelikeClocks`. Promote/check normalized clocks first.

## Exact mathematical identities

Let `a : ℝ → ℝ`, with actual `C∞` regularity, `1 ≤ a(t) ≤ sqrt 2` for all t.
For q > 0 set p = q⁻¹ and

`α(q)=q/[sqrt2 sqrt(1+q²)] > 0`.

The draft proves the elementary square-root identity by nonnegative squares:

`q sqrt(A²+q⁻²)=sqrt(1+A²q²)`.

This is where positive q is used; no sign of q is silently discarded. Therefore

`ν_q(t)=timelikeClockDensity(a,p,t)/α(q)`.

The actual global forward clocks satisfy a **whole-function equality**

`F_q(t)=Ψ_p(t)/α(q)`.

The proof rewrites the actual primitive integral using the density identity and
`intervalIntegral.integral_div`. Both functions are the already constructed genuine
homeomorphisms with positive smooth densities, not unspecified primitives or default-zero
integrals. Inverting the two actual homeomorphisms yields, again as a whole-function equality,

`τ_q(s)=τ_p(α(q)s)`.

The proof uses both actual inverse identities and injectivity; it does not infer derivative
or inverse equality from pointwise initial values.

For all q, including q=0, define the actual angular primitive

`B_q(t)=∫₀ᵗ [a(u) sqrt(1+a(u)²q²)]⁻¹ du`,
`φ_q(s)=B_q(τ_q(s))`.

Their actual C∞ regularity and derivatives are supplied. For q>0,

`B_q = timelikeAngularClock(a,q⁻¹)`,
`φ_q(s) = timelikeAngle(a,q⁻¹,α(q)s)`.

The latter is a whole-function identity on the entire signed real line.
The angular-density identity holds even at A=0 as an identity of Lean's total division;
its smoothness and the geometric clock consumers use the actual proved A≥1 bound.

## Explicit normalized velocities

Writing `A=a(τ_q(s))`, the actual derivatives are

`τ'_q(s)=sqrt(1+A²q²)/[sqrt2 A sqrt(1+q²)]`,
`φ'_q(s)=1/[sqrt2 sqrt(1+q²) A²]`.

For positive q these are exactly

`τ'_q(s)=α(q) timelikeTimeSpeed(a,q⁻¹,α(q)s)`,
`φ'_q(s)=α(q) timelikeAngleSpeed(a,q⁻¹,α(q)s)`.

The draft exposes these equality declarations and also `α(q)²=q²/[2(1+q²)]`.
They are the required scalar inputs for the actual timelike screen-tidal formula;
they do not assert continuity of curvature or negativity of the finite matrix.

At q=0 the new angle and both actual speeds agree with the actual canonical null
angle and speeds as whole functions. These wrappers use the previously drafted actual
`normalizedTime_zero_parameter`, not an asymptotic identification.

## Public declarations and hypotheses

There are 28 intended public declarations. Elementary scale/root/density identities
use q>0 only where explicitly displayed. Global clock/inverse/angle/speed identities use
only actual a, its C∞ regularity, its two pointwise bounds and, for positive-q comparison,
`hq : 0<q`. There is no frame, geodesic, Jacobi, K, genericity, focal, allN, gate,
connectedness or endpoint hypothesis in this module.

`normalizedTimeSpeed` is the inverse of the already actual normalized density at its
actual inverse time. It is not an unproved velocity input. `normalizedAngleSpeed` is the
explicit algebraic scalar above, with its derivative theorem proved by the actual primitive
chain rule and the nonzero denominator bounds.

## Consumer and exact remaining obligations

The intended consumer is the actual principal two-screen tidal expression from
`SG_TIDAL_G2_FAST_TIMELIKE_SCREEN_TIDAL_20261125.lean.txt`. Substitute the whole inverse
identity and the two velocity identities before passing q→0. The already sealed
normalized inverse stability gives `|τ_q(s)−τ_0(s)|≤q²|s|`, but no uniform matrix or
curvature limit is claimed in this draft.

Still OPEN: compiling both prerequisite normalized modules and this draft; actual frame/tidal
modules; joint/compact-window continuity of the actual normalized K entries and their finite
matrix integrals; preset negative-M persistence for some positive q (large p); gate membership;
connected component; all prescribed lines satisfying N; global G2/G3/final V closure.
No new actual spacetime witness, finite endpoint or final verification is claimed.

## Evidence boundary

No command invoking Lean/lake/leanchecker/source scanner was run by this agent. The readback
JSON records actual HEAD/branch and SHA256 of the draft, API and read-only dependencies.
All declaration types here are proposed source types, not Lean-elaborated receipt types.
