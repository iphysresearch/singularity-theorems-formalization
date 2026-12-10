# Same-Gate H&E continuous-length envelope bridge

Date: 2026-11-26, Asia/Shanghai. Project AI proof author; source/API review by a
different project AI, **not external peer review**. Status: **NOTCOMPILED**. Root
alone may promote and run the compiler. No Lean, Lake, scanner or validator was
run by this author or the two helpers for this work. No production, root import,
audit, script, HEAD, global handoff, or previously sealed source was modified.

The mathematical boundary in the Stage48 report is addressed using the actual
H&E length definition. This is a complete proof attempt for a stronger universal
continuous-trace bound and actual-normal attainment. It is not a claim that an
arbitrary continuous parametrization is AC or has its length given by its raw
almost-everywhere derivative integral. Root's actual Lean acceptance is pending.

## Primary definition and page map

The separately sealed source report is
[SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md](SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md),
SHA256 `90137dd59a247a53632bcc7c32039131690053205cf1ed9f590011d556dac5a7`.
It binds FG's actual convention to H&E's original text, and corrects a later
variable-endpoint formulation which must not be attributed to the original page.

Official primary chapter:
[Hawking--Ellis, Causal structure](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4E9248B4B454E1B9AC323234EBAD3ADB/9780511524646c6_p180-225_CBO.pdf/causal-structure.pdf).
Read-only temporary copy `/tmp/sg_he1973_ch6_literal_20261126.pdf`, SHA256
`f556a3ce6ca100e2436714911502a7034defaf8a8a285607ff4049e5d841a638`.
The chapter is not copied into the repository. Printed p.214 and p.215 were
visually inspected by the independent primary-source helper.

| Printed page | PDF page (one-based) | Use here |
|---|---:|---|
| 184, §6.2 | 5 | Continuous local order; original differentiable curves retained. |
| 207--208, §6.6 | 28--29 | Fixed endpoints; neighborhoods of the whole trace in the ambient manifold. |
| 213, §6.7 | 34 | Actual C1 timelike approximants and their proper-time integral. |
| 214, §6.7 | 35 | Infimum of neighborhood suprema, with endpoints fixed. |
| 215, §6.7 | 36 | Zero completion outside the timelike closure; causal distance. |

There are no endpoint-neighborhood quantifiers in the original p.214 formula.
Only the later alternative formulation has them. The exact local-order formula
on p.184 contains an existential **convex normal** neighborhood. We do not
silently replace that object by an ordinary open ball or claim a new convex-normal
existence theorem. The universal upper bound works for all continuous traces,
so no local-order test or convex-normal existence is needed for this consumer.
The actual smooth timelike normal is in the source's original differentiable
class, as well as in the larger continuous class used in the formal supremum.

## Actual definitions

For this same `GateCarrier ε`, `HEActualTimelikeLengthSet ε U x y` consists of
actual C1 future timelike pieces with:

1. an actual nondegenerate interval `[a,b]`;
2. the project's `C1At` at every point of that closed interval;
3. actual metric/future cone conditions, including endpoints;
4. actual fixed endpoints `x,y` and the entire segment inside `U`;
5. the actual value `ENNReal.ofReal (properTime σ a b)`.

This uses genuine C1 representatives near a compact segment, the existing
project convention. It does not identify general finite PW curves with C1
curves. Each C1 piece is explicitly promoted to the already checked finite-PW
timelike class and then to finite-PW causal, in that direction only.

`HEOpenImageNeighborhood ε K` contains precisely an open ambient set and the
proof that it contains `K`. It contains no approximating curve, distance,
maximizing statement, or regularity conclusion. The full same carrier supplies
a proved nonempty neighborhood index for any `K`.

Define, in the complete lattice `ℝ≥0∞`,

\[
 B(U;x,y)=\sup\bigl(\{0\}\cup
   \{\operatorname{ofReal} L_g(\sigma):
      \sigma\text{ actual C1 future timelike in }U,
      \sigma(a)=x,\sigma(b)=y\}\bigr),
\]
\[
 E(c;a,b)=\inf_{U\text{ open},\;c([a,b])\subseteq U}B(U;c(a),c(b)).
\]

The zero insertion is explicit. It does not change any nonnegative supremum,
including the empty one. If one allowed neighborhood has no approximants, its
supremum is zero and the envelope is zero; this is a proved theorem implementing
the original outside-closure/unbroken-null completion. No external field
asserts nullity, nonempty approximants, finite length, or an endpoint relation
with an arbitrary assigned length. If every neighborhood has approximants, this
is exactly the original inf--sup construction. Infinity is allowed by the
definition; finiteness is a consequence of the actual clock estimate.

## Complete ordinary proof

Fix actual endpoints `x,y`. Every member of any approximation set is an actual
C1 timelike piece, hence an actual finite-PW future causal competitor. The
already compiled full-Gate theorem gives

\[
 L_g(\sigma)\le CT(y)-CT(x).
\]

Monotonicity of `ENNReal.ofReal` bounds its nonnegative value, and also bounds
the inserted zero. Take the supremum in the single allowed neighborhood
`U=GateCarrier ε` and then use the infimum inequality. Therefore

\[
 E(c;a,b)\le\operatorname{ofReal}(CT(c(b))-CT(c(a))).
\]

This proof works for **every function** `c`, in particular every continuous
local-order causal trace in the literal source class. It never differentiates
the original continuous curve, changes its endpoints, or assumes it has a
Lipschitz reparametrization. There is no epsilon limit to prove because the
original endpoints remain fixed.

For the actual positive normal segment with `s>0`, the open actual geodesic
domain contains `[0,s]`. The existing geodesic C1 theorem and actual future
timelike cone theorem produce a genuine C1 timelike piece. This very curve is
an approximant in **every** neighborhood of its own whole image. Its actual
proper time is `s`, so `ofReal s ≤ B(U)` for every `U`, and hence
`ofReal s ≤ E(normal;0,s)`. The clock identities give the reverse inequality.
Thus the actual normal has envelope length exactly `ofReal s`.

At `s=0`, the universal bound forces envelope zero and its lower bound is simply
the bottom element. A separate reflexive zero convention is included in the
distance comparison set. We do not invent a nondegenerate C1 constant curve or
claim it satisfies H&E's strict local-order definition.

For **any** point `x` on the same whole actual S3, `CT(x)=0`. For the endpoint
of the same normal at `s≥0`, `CT(y)=s`. Thus every continuous connection from
any such `x` has envelope at most `ofReal s`. Define the enlarged ambient
continuous comparison distance by the supremum of these actual envelope
lengths with an explicit zero baseline. The actual normal, from its actual
initial S3 point, is a member and attains `ofReal s` (or the reflexive zero
case at `s=0`), so that supremum is exactly `ofReal s`.

The source's literal continuous causal comparison class is a **subclass** of
these actual continuous maps. It contains the actual C1 timelike normal for
`s>0`; its zero-distance convention covers `s=0`. The same upper and lower
bounds therefore give its distance exactly `s`. This is an inclusion and
attainment dictionary, not an equality claim between continuous and finite-PW
trajectories. No desired source-class length bound or S-ray property is passed
as an admissibility/provider field. The public theorem states the stronger
universal continuous bound and actual normal attainment without a class
parameter.

Finally take the actual maximal `G/D` already returned by the comparison
consumer. From `positiveNormalDomain ⊆ D` and its actual `EqOn`, every future
segment of `G` has the same image and endpoints as the positive normal segment.
The envelope depends only on those data, so its length agrees exactly. The
same actual proper time, all-continuous upper bound and supremum equalities
transfer to **that same** `G/D`. The existing no-future-carrier-endpoint theorem
applies to the same inclusion and equality data. Neither `D=ℝ` nor past
completeness is asserted. The existing theorem supplies a nonempty family of
legal actual past segments inside `D` independently.

## Parametrization invariance and adverse examples

The first module proves equality of envelopes when images and both endpoints
agree. This is direct substitution in the actual neighborhood/approximation
sets. It handles singular increasing reparametrizations and, for a larger
admissible class, inserted constant pauses. The latter are not renamed literal
strict local-order curves.

The failure of a discarded shortcut is concrete: in Minkowski space the trace
`t ↦ (t+C(t),0,0,0)` with the Cantor function `C` is strictly future timelike in
local order but its given parameter is not AC. Its raw a.e. derivative length
is 1 while its true trace length is 2. The new envelope argument is unaffected.

Other checked attacks: empty approximant sets; empty trace-neighborhood index;
infinite suprema before the clock bound; `s=0`; non-normal initial points on
the whole S3; leaving a development `D(S)`; arbitrary singular parametrization;
constant pauses in an enlarged class; retaining an actual proper past domain;
and fixed endpoints versus a variable-endpoint formula. None is handled by
asserting a desired reparametrization or limit field.

## Promotion DAG and theorem inventory

1. `SG_TIDAL_D2_HE_ENVELOPE_LENGTH_DRAFT_20261126.lean.txt`
   → `SingularityLab.Geometry.RadialWarpHEEnvelopeLength`.
   Actual definitions above; C1→PW causal; clock bound; empty-neighborhood zero
   branch; true normal lower bound; image/endpoint invariance; normal length.
2. `SG_TIDAL_D2_HE_CONTINUOUS_SRAY_DRAFT_20261126.lean.txt`
   → `SingularityLab.Geometry.RadialWarpHEContinuousSRay`.
   Actual continuous comparison lengths and ENNReal distance; universal
   whole-S3 bound; actual normal attainment; distance `=ofReal s`; same-G/D
   noEnd/properTime/envelope/universal-continuous/distance adapter.
3. `SG_TIDAL_D2_HE_SAME_NORMAL_COMPARISON_DRAFT_20261126.lean.txt`
   → `SingularityLab.Geometry.HEActualNormalComparison`.
   Extends the **current production type** of
   `LiteratureNormal.same_actual_maximal_normal_all_comparisons` with the above
   continuous-envelope results and actual legal-past nonemptiness. It retains
   the same actual normal, frame, actual Ricci, GS improper, FG all-c, FK31 and
   every legal-past FK44 trigger predicate.

The third module was prepared against the production type read on 2026-11-26,
including its already added noEnd and AC/locLip/properTime fields. It does not
use the older sealed tuple ordering.

## Assumptions, commands, root status, and remaining boundary

The arbitrary Gate theorems use its actual metric and carrier, plus `ε>0`
only for the already constructed positive normal. The same-extension adapter
uses its explicit domain inclusion and actual `EqOn`. It does not supply a
maximality conclusion; the final wrapper consumes the existing proved maximal
choice and preserves it. All controls used in the length estimate were already
proved in the accepted production normal modules. There is no added global
hyperbolicity, Cauchy, noncompactness, causal-length dictionary, Ricci, QEI,
endpoint, or positive witness hypothesis.

Commands run: read-only `rg`, `sed`, `cat`, `git status/rev-parse`; file creation
through `apply_patch`; Python hash/readback. **Lean commands: none**. No theorem
or axiom audit is claimed. The intended promotion modules are not in the root
because this author is restricted to notes/logs. Root's serial compilation,
production import, actual type/value audit and standard-axiom audit remain.

A general theorem reparametrizing every C0 local-order trace to a locally
Lipschitz parametrization and proving all integral length equivalences is still
not supplied by this work. It is unnecessary for this literal p.214 consumer:
the actual envelope universal upper bound and actual C1 normal attainment prove
the required result directly. This work does not independently formalize full
convex-normal-neighborhood existence, nor infer it from an ordinary open ball.

The original A∧B∧V/extended goal status is untouched. These are NOTCOMPILED
candidates awaiting root's receipt, not final acceptance or goal completion.
