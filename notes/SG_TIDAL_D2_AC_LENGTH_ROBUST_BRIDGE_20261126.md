# D2 R3: actual AC and locally Lipschitz S-ray length bridge

Status: **NOT COMPILED, complete proof candidates for root serial promotion.**
This package extends the previous regular PW-C1 dictionary. It does not
modify that seal, the independent review, or the original author's five
NormalShape/FutureNormal/S-ray artifacts. No Lean, Lake, scanner or validator
command was run by either notes worker.

## Exact result and actual spacetime

Take the existing same Gate metric, the existing same time orientation,
the existing whole embedded unit S3, and its actual future exponential
normal. Let `z : ℝ → E4`, `a≤b`, and assume exactly:

1. `AbsolutelyContinuousOnInterval z a b` (Mathlib's genuine epsilon-delta
   absolute continuity on `uIcc a b`, hence on `[a,b]`);
2. `∀ t∈Icc a b, z t∈carrierSet ε`;
3. for almost every t in `[a,b]`, the actual raw derivative is either zero
   or nonzero future causal for the actual ControlledTube metric:
   `g(z',z')≤0` and `g(timeVector,z')<0`.

The candidate proves that the actual Lorentzian speed is interval
integrable and

\[
 \int_a^b\sqrt{-g_{z(t)}(z'(t),z'(t))}\,dt
 \le \operatorname{CT}(z(b))-\operatorname{CT}(z(a)).
\]

It includes zero-speed intervals and almost-everywhere derivatives;
two-sided C1 germs at the finite endpoints are not required. The storage
function can be arbitrary away from `[a,b]`. The estimate is on the entire
same ambient Gate, and competitors can start anywhere on the whole S3.
No D(S) restriction, Cauchy condition or global hyperbolicity is added.

For locally Lipschitz raw coordinate curves on `[a,b]`, compactness
constructs a single Lipschitz constant, hence genuine AC, and the same
result follows. An additional companion draft gives the intrinsic closed
interval variant using the actual `Set.IccExtend` and `projIcc`; it does
not assume an initially supplied globally defined curve.

## Proof chain, including the previously missing analytic work

The calculus module is
`SG_TIDAL_D2_AC_CALCULUS_API_DRAFT_20261126.lean.txt`, intended as
`SingularityLab.Geometry.ACChartBridge`. A separate notes worker wrote its
complete proof attempts. It supplies:

- `comp_lipschitzOn_image`, proved directly from the actual AC
  epsilon-delta definition, with epsilon divided by `K+1`;
- `comp_contDiffAt_image`: AC gives continuity and a compact actual image;
  C1 near every image point gives local Lipschitz regularity, and actual
  compactness gives one Lipschitz constant ON THAT IMAGE; then the first
  theorem proves composition AC;
- `locallyLipschitzOn_absolutelyContinuous` on the compact parameter
  interval;
- `coordinate_absolutelyContinuous_E4` and `ae_differentiableAt_E4`:
  FOUR scalar coordinate AC statements give almost-everywhere scalar
  differentiability, then finite `ae_all` and `differentiableAt_pi` give
  actual vector differentiability;
- `scalar_comp_deriv_integrable_FTC`, using Mathlib's actual scalar
  AC derivative integrability and AC fundamental theorem of calculus.

In particular, the available Mathlib AC differentiability and FTC theorems
are scalar. The E4 a.e. derivative is not asserted as an unsupported
vector-valued AC field. There is no pre-existing AC composition theorem
being silently assumed.

The geometry module is
`SG_TIDAL_D2_AC_GATE_LENGTH_DRAFT_20261126.lean.txt`, intended as
`SingularityLab.Geometry.RadialWarpACGateLength`:

1. Actual Gate membership implies Good membership and positive radial
   square. CT is C1 in a genuine open neighborhood of the compact image.
   The calculus composition proof therefore establishes `CT∘z` AC.
2. At almost every actual differentiability point, the production
   `cosmicTime_hasDerivAt_comp` gives
   `(CT∘z)' = radialU z z'`.
3. At a nonzero causal derivative, the production actual
   `Tube.metricField_future_iff` supplies `radialU z z'>0` from the actual
   future pairing. At a zero derivative both speed and clock derivative
   are zero. The sign is not guessed from the metric lower bound.
4. The S-ray author's all-point/all-vector bound
   `normalRay_actual_metric_clock_bound` gives
   `g(z',z')≥−(radialU z z')²`. With the actual sign above, the real square
   root inequality proves `speed≤(CT∘z)'` almost everywhere.
5. Speed measurability is proved: the actual smooth metric composed with
   the continuous image is strongly measurable on the restricted
   interval; raw `deriv z` is measurable; evaluation of the actual
   bilinear form, negation and sqrt preserve a.e. strong measurability.
   No global measurability of a storage extension is assumed.
6. The scalar AC clock derivative is integrable. Nonnegative actual speed
   dominated by that derivative is therefore integrable by
   `Integrable.mono_nonneg`.
7. Actual integral monotonicity on the restricted interval and scalar AC
   FTC give the displayed endpoint estimate.

The module also exports actual Gate-carrier adapters. Its preferred chart
is literally inclusion, so coordinate locally Lipschitz regularity in
that actual chart is the same raw condition. `RawFutureCausalOrZero` is
proved equivalent to `v=0 ∨ (gateSpacetime ε).CCone x v`. The resulting
`gate_AC_causalOrZero_length_bound` and
`gate_locLip_causalOrZero_length_bound` control the project's SAME actual
`properTime`; they do not substitute a new abstract endpoint distance.

## Attainment and the same actual maximal G/D

The consumer module is
`SG_TIDAL_D2_AC_NORMAL_SRAY_CONSUMER_DRAFT_20261126.lean.txt`, intended as
`SingularityLab.Geometry.RadialWarpACNormalSray`.

`RawCoordinateCausLen` records a regularity predicate together with the
actual finite curve, actual same-Gate image, actual a.e. causal-or-zero
derivative, endpoints and exact coordinate integral. It has the original
reflexive zero-length alternative. Its two explicit specializations use
AC and locally Lipschitz regularity. The sole generic parameter is curve
regularity; it supplies no metric estimate or maximizing conclusion.

For every s≥0, every such connection from any point x of the same whole
S3 to the normal endpoint has length at most s, because CT(x)=0 and the
actual normal endpoint has CT=s. Attainment is proved using the actual
raw exponential curve, with its actual derivative, actual all-time metric
unit normalization, actual future pairing, and actual carrier membership
on `[0,s]`. Its coordinate speed equals 1, so its actual integral is s.
The curve is C-infinity and thus AC and locally Lipschitz on every compact
segment. These are derived facts, not witness fields supplying a length.

Consequently both public distance theorems prove a real, nonempty and
bounded supremum equal to s:

```lean
positiveNormalHalf_AC_S_distance
positiveNormalHalf_locLip_S_distance
```

The final same-extension adapter consumes the actual `G,D,hsub,heq`
already selected in the original maximal S-ray package. It adds both broad
distance equalities and the previous no-future-carrier-endpoint theorem
to that SAME future tail on D. It neither chooses a different G nor
assumes `D=ℝ`. The adapter itself needs only halfline extension data; when
used with the old actual-maximal package, root retains that package's
actual maximal-domain, unit normalization, properTime and normality
fields.

## FG literal text versus the stronger bridge

The complete local Fewster–Galloway 2011 PDF was searched for the curve
regularity definitions, not merely the printed pp.12–13 S-ray paragraph.
Its footnote 3 says its geometrical conventions are those of reference
[21], Hawking–Ellis (1973), *The large scale structure of space-time*.
The paper does not itself give a separate regular-piecewise-C1-only
definition of the admissible Lorentzian-length competitors. The S-ray
construction refers to [25] and its no-focal-cut discussion to [26].
Thus this package does not infer that a regular PW-C1 dictionary alone
settles every literal external convention.

The new result independently covers the robust standard coordinate
classes of AC causal-or-zero curves and locally Lipschitz causal curves
on compact parameter segments, including pauses and one-sided endpoint
regularity. It proves the actual integral and the actual maximizing
supremum for those classes. This removes the previously listed AC and
locally Lipschitz length-estimate obligations at the ordinary mathematical
and complete-proof-attempt level. Root kernel verification remains
necessary. If a further external definition permits arbitrary continuous
unparameterized causal curves, its local-Lipschitz reparametrization and
length-invariance dictionary remains a separate explicit external-class
adapter; that additional theorem is not inferred from endpoint causal
relations or claimed by the present AC theorem.

## Genuine closed interval domain and promotion order

`SG_TIDAL_D2_AC_ICC_EXTENSION_DRAFT_20261126.lean.txt`, intended as
`SingularityLab.Geometry.ACClosedIntervalExtension`, proves local
Lipschitz regularity for a map actually given on the compact subtype
`Icc a b` supplies a global Lipschitz constant there. Composing it with the
actual 1-Lipschitz `projIcc` constructs the canonical clamped extension and
proves its AC. Original values, actual carrier image and interior germs
are preserved.

`SG_TIDAL_D2_AC_CLOSED_INTERVAL_GATE_DRAFT_20261126.lean.txt`, intended as
`SingularityLab.Geometry.RadialWarpACClosedInterval`, then proves actual
length, a.e. derivative and AC are independent of outside storage for any
two representatives agreeing on the same closed interval. It supplies
`closedInterval_AC_length_bound` and
`closedInterval_locLip_length_bound` for genuine maps `Icc a b → E4`.
The a.e. causal derivative can be read in the canonical clamped
representative, because any other extension has the same germ at every
interior parameter. No extension regularity is postulated at endpoints.

The five new Lean modules have this promotion order:

1. `ACChartBridge` (existing Mathlib APIs only).
2. `ACClosedIntervalExtension` (imports 1).
3. `RadialWarpACGateLength` (imports 1 and the original author's intended
   `RadialWarpNormalSray`).
4. `RadialWarpACNormalSray` (imports 3 and the previous R2 candidate
   `RadialWarpNormalNoFutureEnd`).
5. `RadialWarpACClosedInterval` (imports 2 and 3).

Root can adapt intended import filenames to its actual promotion names;
the sealed notes are not modified during that work.

## Scope and validation

All geometry/control inputs are the original author's already derived
same-spacetime metric bound, actual future cone equivalence, actual smooth
metric, actual embedded whole S3 and future normal. There is no new
unproved control hypothesis. The metric bound/S-ray module itself and
these new proof terms still await root serial elaboration. No production
entry, axiom result or final A∧B∧V receipt is asserted by this notes worker.

The calculus author independently read the geometry and consumer proof
attempts and found no substantive ordinary mathematical error or known
source/API signature mismatch. That source review is not a kernel check
and is not an external human referee report.
