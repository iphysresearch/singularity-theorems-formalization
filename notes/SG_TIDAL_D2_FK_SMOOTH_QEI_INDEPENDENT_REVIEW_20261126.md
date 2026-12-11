# FK smooth-QEI eight-module DAG: independent review

Reviewer: project AI `/root/d3_homothety_family`, a different author from
all eight FK candidates. **This is not external peer review, a compiler
receipt, or acceptance of D2.** No Lean, Lake, scanner or validator was
run. Only this new review and its new logs were written.

Conclusion: **SUPPORTED_GENERIC_ANALYTIC_BRIDGE_PENDING_KERNEL**.
I found no substantive ordinary mathematical counterexample to the eight
active modules. In particular, the explicit all-m smoothing, required jet
bounds, DCT, original all-smooth-test QEI passage, support margins, actual
norm costs, closed top endpoints, and positive-infimum argument form a
valid chain at their stated types. No mathematical repair of these
statements is requested. The exact geometric and representation boundaries
at the end must remain visible.

The reviewed snapshot is
`logs/tidal_d2_fk44_smooth_qei_full_dag_seal_20261126.json`, in its complete
topological order:

| Module | Reviewed role |
|---|---|
| FK20ScalarCertificate | original cap discrepancy/repair, actual-integral conditional algebra |
| FK44SharpApprox | genuine AC/FTC sharp margin, true-infimum order argument, limit consumer |
| FK20BetaEndpointsNorms | actual all-m polynomial profile, endpoint jets, actual norms/scales |
| FK20BetaQEIComposite | actual repaired-trial cost, sharp margin, actual norm-defined threshold |
| FK20SmoothDensityConstruction | explicit smooth density/profile/trial and strict support |
| FK20SmoothDensityBounds | actual joint smooth blow-up, vertical jets, uniform required bounds |
| FK20SmoothDensityConvergence | actual mass/profile/norm limits by DCT |
| FK20SmoothQEIBridge | all-smooth QEI to the actual trial, top endpoints, infimum contradiction |

All remain **NOT COMPILED by this reviewer**. A proof-shaped note is not
treated as an elaborated declaration.

## Primary quantifiers and norms

I read the local FK20 primary text at Eq35/36/38 and Scenario2 Eq57–69,
and visually inspected PDF16/20 (printed14/18). The primary requires all
smooth real-valued functions supported in the interior of a compact
interval, with line constants Qm>0 and Q0≥0 independent of the test. It
explicitly assumes the density continuous on that compact interval when
passing to Sobolev tests. The theorem's m≥1, shared uniform normal
constants, closed past interval, and non-strict contraction threshold are
not replaced by weaker conditions in the final generic analytic theorem.

The coefficient 3 in J is the intended four-dimensional specialization
of the source's n−1. The final candidate does not state a general-n
version. Eq36 defines A/B/C by the actual profile's squared L2 norms.
`weight=t^(m−1)(1−t)^(m−1)`, its actual positive integral, and its normalized
primitive are exactly the Eq35 profile. Thus `actualA`, `actualB`, and
`actualC` implement the primary's norm definitions, not arbitrary control
constants. The Eq37 factorial evaluations are not used to close a norm
identity by assumption.

The known printed past-cap reversal is kept explicit. The repaired
argument `p(1+t/v)` has the required values zero at −v and one at zero.
Its unweighted jet-square integrals are the reflected printed cap's same
integrals. No invariance of a rho-WEIGHTED integral under reflection is
claimed. The weighted term is instead handled directly with the same rho
and a genuine past lower bound.

## Explicit smoothing and joint compact blow-up

For each fixed m, let q=m−1. The constructed sequence is

\[
 w_n(t)=t^q(1-t)^q\eta(t/\varepsilon_n)
                         \eta((1-t)/\varepsilon_n),\qquad
 \varepsilon_n=\frac1{8(n+1)}.
\]

The existing actual step is globally C-infinity, lies in [0,1], and is
identically zero/one on the stated half-lines. Consequently every w_n is
genuinely globally smooth and has the proved compact support. Its mass
has a fixed positive lower bound from `[1/4,3/4]`, where both step factors
are one for EVERY n, including n=0. No postulated nonzero limiting mass or
eventual-only normalization is used to control early terms.

The rescaling argument was checked at the critical derivative order.
On the left boundary layer set t=epsilon*s and use the explicit

\[
 H(e,s)=s^q(1-es)^q\eta(s).
\]

H is jointly smooth through e=0 because it has no inverse e. The recursive
`partialJet` is the actual Frechet derivative evaluated in direction
`(0,1)`; induction and the actual slice chain rule identify it with the
one-variable s-jet. Compactness of `[0,1/8]×[0,1]` therefore gives a finite
bound for each fixed m,k. The exact rescaling factor is
`epsilon^(q−k)`, with k≤q. Its exponent is nonnegative, and the factor is
at most one. This is the substantive uniform-in-n estimate; smoothness
merely for positive epsilon would not have sufficed.

The right boundary layer is handled by an equality of the whole actual
functions under `t↦1−t`, so their actual iterated derivatives have the
correct sign factor and equal absolute values. In the middle, equality
holds as a genuine neighborhood germ before taking derivatives. Thus no
pointwise equality is differentiated without a germ argument.

The resulting uniform orders are exactly `0≤k≤m−1` for density and
`0≤j≤m` for the normalized profile. Constants may depend on m and j;
the theorem does not need one constant uniform over ALL m. No uniform
bound or L2 limit is claimed for j>m. The m=1 case has q=0 and needs only
the bounded zeroth density jet, so it is not lost to a false positive
exponent or endpoint-vanishing premise.

## DCT, joining points, and the weighted density term

At a fixed strict interior point, epsilon is eventually smaller than
both distances to the endpoints. Both cutoffs are then locally one, and
every actual density jet equals the polynomial weight jet. The proved
uniform bounds, continuity/integrability of each term, and the actual
Mathlib interval DCT provide the density integral limits. They also give
the actual masses tending to the positive Beta mass.

Profile values converge by primitive integral convergence divided by the
actual masses. The identity `D^(k+1)p_n=D^k w_n/b_n` is derived from the
actual derivative of the primitive. The fixed positive central-mass
lower bound gives the uniform denominators needed for all required
profile jet-square integrals. This closes actual squared-norm limits;
the desired three final limits are not fields supplied by the caller.

High-order pointwise convergence at the joining endpoints is deliberately
NOT used. For example top derivatives of the flat smooth profiles can
vanish at an endpoint where the polynomial profile's top jet does not.
The DCT hypotheses only require interior pointwise convergence; the
excluded endpoint is a null singleton. This is the correct use of a.e.
convergence, including m=1 and the joining point zero of the whole trial.

The whole-function equality between the smooth product trial and
`extendedTrial(smoothProfile)` is valid because a smooth profile is
identically one above one and zero below zero. It is not asserted for
the untruncated polynomial profile outside [0,1]. This equality allows
actual iterated derivatives and the already computed affine norm formulas
to be rewritten before taking limits.

For the rho-weighted term, rho is continuous on the actual compact
interval, hence bounded there. The actual smooth trials satisfy
`0≤F_n≤1` everywhere, and their zeroth-order values converge even at
the joins. Therefore `|rho F_n²|≤sup|rho|` is a genuine integrable
dominator on the fixed finite interval. The proof does not infer
weighted convergence merely from unweighted norm convergence, and it
works when rho has either sign.

## Original all-smooth QEI and support boundary

Every F_n is a global C-infinity function and has actual topological
support contained in `[-v,u]`. For `0<u<tau` and `0<v<tau0` that CLOSED
support is a compact subset of the ORIGINAL open test interval. The
`hSmoothQEI` premise quantifies over ALL such smooth compact tests;
the final theorem invokes it on these constructed F_n one at a time.
It has no external density theorem, desired trial QEI, norm limit, J-bound
or focal conclusion as a hypothesis.

At u=tau or v=tau0, value zero at the boundary would not by itself give
support in the open interval: the closure of the nonzero set may still
touch it. The candidate correctly does not make that claim. It first
proves the analytic inequality for strict pairs, then uses
`u_n=(1−epsilon_n)u` and `v_n=(1−epsilon_n)v` and actual positive-parameter
continuity of the norm-cost functions. This reaches the closed top
endpoints without applying the original QEI to an inadmissible test.

The smoothing and parameter limits are sequential: first fix an interior
pair and prove its trial inequality; then pass scalar costs to a fixed
positive limiting pair. No joint uniformity in shrinking u or v, no
interchange of limits, and no DCT uniform over every parameter near zero
is required.

## Actual A/B/C scaling, FTC, and infimum equality cases

The actual affine norm factors are
`u*((u^(-1))^j)^2`; negative affine slope on the forward side is canceled
by reversing the integral. At j=0 this is u; at positive j it is
`1/u^(2j−1)`. Finite germ equalities away from the cutoff/join points
justify all classical derivative integrals. At the required order m, the
proved Beta endpoint jets through m−1 are also the appropriate weak-jet
matching conditions. No stronger global C1 claim is used when m=1.

The sharp margin `J≥3/tau` uses genuine AC, integrable derivative and
actual FTC. For the actual forward Beta cutoff the proof constructs a
Lipschitz constant on the relevant compact profile image and composes it
with the actual Lipschitz clamp. Thus AC is proved, even for m=1. It is
not inferred from continuity plus finite classical derivative-square
integral. The older broad strict-positive J theorem uses positive
potential only and does not contradict this sharper theorem's stronger
regularity requirement.

The lower margin is uniform in the independent positive cutoff parameters.
Both parameter sets `(0,tau]` and `(0,tau0]` are actually nonempty. Fixing
one parameter gives a finite lower bound on all values of the other cost,
so the two real infima are legitimate bounded-below infima, not default
values of empty or unbounded sets. Taking the two lower bounds successively
gives `3/tau≤inf Lhat1+inf Lhat2`. No minimizer, strict threshold, or
closed-form stationary point is assumed. Therefore a threshold equal to
zero at K=0 is excluded just as a negative threshold is.

## Adversarial cases and disposition

| Attempt | Outcome against the actual statements |
|---|---|
| Cantor boundary test with classical derivative zero a.e. | Would refute the sharp estimate if only continuity were assumed. The sharp theorem requires genuine AC/FTC, and the actual Beta cutoff is proved Lipschitz, so the attack does not satisfy its hypotheses. |
| m=1 endpoint/peak kink | The target is only C0 at some joins, but is AC; approximation jets are bounded through order one and their L2 limits ignore finite joining points. |
| A profile's top endpoint jet differs from its smooth approximants | Such convergence is not asserted at endpoints; interior a.e. DCT is sufficient. |
| Narrow moving boundary spikes, pointwise vanishing but nonvanishing L2 mass | The explicit epsilon^(m−1−k) factor and compact partial-jet bounds rule out this concentration at every required order. |
| Ask for order m+1 as well | That stronger claim generally fails: for m=1 a second primitive derivative has boundary amplitude of order epsilon^(-1). The candidate's j≤m guard is essential and retained. |
| Mass collapses or early n have a bad denominator | Impossible because the unchanged central interval supplies a positive lower bound for every n. |
| Take u=tau while calling the original compact-support QEI | The candidate does not do so; it reaches that cost by a separate continuity limit. |
| rho changes sign or the repaired past cap reverses rho | Weighted convergence is proved directly for the same bounded rho; no weighted reflection invariance is used. |
| u and v approach zero nonuniformly | No simultaneous smoothing limit is exchanged with this process; the fixed 3/tau margin passes to the actual independent infima. |
| Negative Lhat2 linear coefficient or unattained infimum | The all-pairs margin and nonempty parameter sets already ensure lower bounds; the argument needs no attained min. |
| Final threshold holds with equality | The fixed positive 3/tau margin still contradicts the nonpositive K=0 threshold. |
| Supply only a prepackaged trial-QEI or three-limit hypothesis | Those occur as transparent earlier helper interfaces, but every such input in the final ALL-smooth consumer is proved by the explicit sequence. |

No mathematical repair is requested for these eight stated candidates.
Root must still resolve any actual elaboration/API/tactic failure without
weakening the required derivative-order guards, AC, strict support,
independent parameter quantifiers or non-strict thresholds.

## Remaining exact integration boundaries

This is a generic analytic bridge with explicit rho/rhoExt, K=0 and
uniform coefficient hypotheses. The eight modules do not by themselves
construct the actual same-normal past maximal G/D, prove density agreement
on that SAME extension, instantiate original ALL-normal uniform constants,
or derive the literal FK mean-curvature K=0 from the actual same-carrier
II=0. These remain geometric consumer obligations, exactly as the author's
report records. QEI alone is not denied; only its specified conjunction
with the genuine past bound, future nonnegative density and K=0 contraction
threshold is denied.

`normHat1/2` use the Eq36 actual norm definitions. They must not be silently
rewritten as the earlier `FK20Scalar.A/B/C` FACTORIAL definitions: a Lean
consumer choosing those closed-form constants would need the actual
all-m norm-evaluation identities. The present source-defined norm route
does not need those evaluations. Similarly, a literal existing-minimum
consumer must expose its order relation to the true infimum; the sharp
lower bound does not rely on proving attainment. Eq67's known printed
arithmetic issue is not used in this chain.

Classical all-order cut-function norm formulas do not claim Sobolev
membership at every higher order. Only the required finite-order
approximation limits are used. There is also no inferred smoothness of a
geodesic flow or of its parameter family in the explicit polynomial/step
blow-up proof.

This independent project-AI review advances the recorded status of the
explicit analytic construction from unwritten/external-limit obligation
to supported complete proof attempts. Kernel compilation, actual public
types, imports, standard axioms, geometric consumers and new final V
still belong to root. It is not a declaration that D2 or A∧B∧V is done.
