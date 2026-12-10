# D2 S-ray review R2/R3 follow-up

Status: **NOT COMPILED — full proof candidates for root serial promotion.**
These are new notes only. The original author's NormalShape, FutureNormal,
S-ray and README files are unchanged. No Lean, Lake, scanner or validator
command was run by this worker. This is not an acceptance receipt for A, B
or V.

The two candidates are:

- `SG_TIDAL_D2_NORMAL_NO_FUTURE_END_DRAFT_20261126.lean.txt`, intended as
  `SingularityLab.Geometry.RadialWarpNormalNoFutureEnd`;
- `SG_TIDAL_D2_NORMAL_PW_LENGTH_DICTIONARY_DRAFT_20261126.lean.txt`, intended
  as `SingularityLab.Geometry.RadialWarpPWLengthDictionary`.

The first imports the intended FutureNormal production module. The second
uses only already existing metric/curve/length APIs. Promotion names can be
adapted by root without changing the sealed notes.

## R2: no finite future carrier endpoint on the actual D

Let `D : Set ℝ`, `G : ℝ → GateCarrier ε`, and assume exactly

1. `∀ t ≥ 0, t ∈ D`;
2. `∀ t ≥ 0, cosmicTime (G t : E4) = t`.

Then the helper proves

```lean
¬ ∃ p : GateCarrier ε,
    Tendsto (fun t : D => G (t : ℝ)) atTop (𝓝 p)
```

The inclusion `D → ℝ` tends to `atTop`: for each real threshold `b`, the
element `max b 0` belongs to D and every later subtype element is at least
`b`. This keeps the actual D and needs neither `D=ℝ`, an interval description
of D, nor a claim about the past endpoint. The clock equality holds
eventually on the subtype, since every element eventually lies above the
actual subtype element `0`. Consequently CT∘G tends to `atTop` on D.

CT is continuous on the actual Gate carrier: each point lies in the proved
Good region, hence in the actual punctured radial-warp domain where CT is
smooth. If G had a future carrier endpoint p, CT∘G would also tend to the
finite real number CT(p). Eventually it would be simultaneously at least
CT(p)+1 and strictly less than CT(p)+1, a contradiction. The filter is not
vacuous: D contains 0 and, as an ordered subtype of ℝ, has a nontrivial
`atTop` filter. No continuity of an arbitrary storage extension outside D
is assumed.

Public candidates are:

- `subtype_val_tendsto_atTop_of_future_halfline`;
- `normalEndpoint_cosmicTime_continuous`;
- `noFutureCarrierEndpoint_of_futureClock`;
- `positiveNormalHalf_noFutureEnd_of_same_extension`;
- `positiveNormalHalf_actual_maximal_noFutureEnd`;
- `g2_positiveNormalHalf_actual_maximal_noFutureEnd`.

The **same-extension adapter** is the integration point for the S-ray
candidate. Given the exact `G`, `D`, `hsub`, `heq` already returned by
`positiveNormalHalf_actual_maximal_S_ray`, append

```lean
positiveNormalHalf_noFutureEnd_of_same_extension ε hε G D hsub heq
```

to that same package. This does not choose another maximal geodesic. It
uses the author's actual `positiveNormalDomain = Ioi (-normalEta)` and the
actual raw exponential clock identity to obtain the two assumptions above.
The separate existential wrapper reuses
`positiveNormalHalf_actual_maximal` and preserves its actual maximal-domain
and future-causal fields; it does not itself claim the S-ray maximizing
fields without importing the S-ray proof.

All additional assumptions are explicit. For the abstract clock helper ε
is arbitrary and the existing Gate construction proves nonemptiness and
Good membership. For the concrete normal adapter only `hε : 0<ε` and the
already proved same-extension data are needed. No new geometric control,
global hyperbolicity, Cauchy surface, or completeness premise is supplied.

## R3: actual regular PW-C1 curve and length dictionary

The original definitions are literal, not inferred from endpoint causal
relations:

- `CausalCurve.lean:134`: C1At means the curve is continuous and its chart
  representative is two-sided C1 near the parameter;
- `CausalCurve.lean:234`: a causal piece has `a<b`, C1At at every point of
  the closed interval, and nonzero future causal velocity there;
- `CausalCurve.lean:272`: IsCausalCurve is the finite PW concatenation of
  these pieces, with agreement on each closed piece interval;
- `LengthVariation.lean:197`: properTime is the actual interval integral
  of `sqrt (-gA c (vel c) (vel c))`;
- `StrongCausal.lean:58`: CausLen retains a curve, parameter interval,
  endpoints and exact properTime, or the reflexive zero-length case.

For the actual Gate inclusion chart, set `z(t)=(c(t):E4)` and
`v(t)=deriv z t`. The preferred chart is exactly inclusion, the restricted
metric is the actual ControlledTube metric, and the actual future field is
`timeVector z=z`. Thus the coordinate piece conditions are precisely

\[
 a<b,\quad z\text{ is }C^1\text{ near every }t\in[a,b],\quad
 v\ne0,\quad g_z(v,v)\le0,\quad g_z(z,v)<0.
\]

The candidate proves the equivalence with the original `IsPiece` and then
with the original finite PW class in both directions. The only topological
step is that continuity of the raw representative implies continuity into
the open subtype, by its actual inducing inclusion.

For this same actual curve and parameters, the length is exactly

\[
 L(c;[a,b])=\int_a^b\sqrt{-g_{z(t)}(z'(t),z'(t))}\,dt
 =\int_a^b\sqrt{-\sum_{i,j=0}^{3}
    g_{ij}(z(t))\,(z^i)'(t)\,(z^j)'(t)}\,dt,
\]

where `gij(z)=metric.g z (Minkowski.ev i) (Minkowski.ev j)` are the actual
coordinate components. The second form is the ordinary bilinear expansion
in the actual basis of `E4 = Fin 4 → ℝ`; the drafted Lean equality uses the
first bilinear form directly. It is a definitional equality with the
project's properTime, before any causal/C1 assumption is used.

At finitely many corners, the stored global `c` need not have a common
two-sided derivative. Existing `pw_intervalIntegrable_ptInt`,
`pw_properTime_add` and `properTime_congr` supply the precise resolution:
agreement on closed pieces gives equality of the integrands on their open
interiors, hence almost everywhere, and the full interval integral is the
sum of the piece integrals. The new `coordinateProperTime_add` and
`coordinateProperTime_congr` expose those existing proofs in the explicit
coordinate language. No fictitious common velocity is assigned at a
corner and no regularity of the storage function outside its interval is
needed.

The candidate then proves equality of the **full fixed-length relations**,
of all admissible lengths from ANY same actual initial set I, and of their
suprema:

```lean
coordinate_causLen_iff
coordinate_lengthSet_eq
coordinate_distance_eq
```

For the author's literal `positiveNormalHalf_S_distance`, the coordinate
S-distance consumer has the complete two-line proof

```lean
  rw [coordinate_distance_eq]
  exact positiveNormalHalf_S_distance ε hε hs
```

with `I=(gateEmbeddedUnitSlice ε).carrier`. This ranges over all original
finite regular PW-C1 competitors in the SAME ambient Gate, from any point
of the whole same S3. It neither confines competitors to D(S) nor changes
the actual metric, endpoints, length or affine scale.

## Exact residual boundary for a literal FG consumer

For the ordinary convention of **finite regular piecewise C1 causal curves
with C1 extensions across each closed piece**, the coordinate dictionary
above is the full class-and-length dictionary. For the convention of
regular piecewise smooth competitors, these form a subclass and the same
upper length bound applies; the author's actual exponential radial ray
has smooth coordinate representatives and attains the same value. Root
still has to elaborate the candidate dictionary and, if a separately
defined smooth-only distance is used, connect its literal smooth predicate
and actual maximizing curve rather than naming it informally.

The local FG primary text on printed pp.12–13 describes an ambient-M
future-inextendible unit timelike S-ray realizing the Lorentzian distance
from S. Those paragraphs do not independently define its admissible curve
regularity. They do not by themselves prove equality with a wider Lean
curve class. This follow-up therefore does **not** claim a dictionary for:

- pieces with only one-sided endpoint C1 data and no supplied extension;
- curves with zero-speed or nonregular causal pieces;
- all continuous, locally Lipschitz or locally absolutely continuous
  causal curves with a separate length definition.

For the first convention, an actual endpoint extension or an equivalent
restriction/concatenation theorem is still required. For the broader
classes, the precise remaining route is an actual a.e. causal derivative,
chain rule for CT, nonnegative a.e. clock derivative, the same pointwise
metric estimate at a.e. differentiability points, and absolutely continuous
FTC giving the endpoint clock difference. The present production library
does not provide that full class/length adapter. Equality of endpoint
chronological or causal relations alone cannot replace it. These are
literal external-consumer obligations, not gaps hidden as new fields in
the drafted regular PW theorem.

## Validation and integration status

Only source reads (`rg`, `sed`), patching these new notes, and SHA/readback
of the new artifacts were run. Lean/Lake/scanner/validator commands: none.
There is no production-root integration or axiom receipt from this worker.
Both candidates contain complete proof terms, but only root serial
elaboration/kernel checking can establish that the stated Lean API is
accepted. The A∧B∧V acceptance criteria and SG goal status are unchanged.
