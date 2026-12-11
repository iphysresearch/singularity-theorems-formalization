# FG Remark 3: literal curve and length conventions

Date: 2026-11-26. Author: project AI research assistant, not an external peer reviewer.
Status: primary-source review and ordinary mathematical proof; **NOTCOMPILED**. No Lean,
Lake, scanner, validator, production, root, audit, script, HEAD, or sealed-file change.

## Primary sources and exact locations

FG2011 local PDF: `sources/FewsterGalloway2011_tidal_20261124.pdf`, SHA256
`4fa86a3b3c22a8298896a547b0834d8cbbbd407ddbe83650ed4e9fe3672e5e01`.
Footnote 3 adopts H&E conventions; printed pp. 12–13 define the distance-maximizing
S-ray used by Remark 3. This is ambient spacetime distance.

Hawking–Ellis, original Chapter 6, official Cambridge PDF:
[Causal structure, pp. 180–225](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4E9248B4B454E1B9AC323234EBAD3ADB/9780511524646c6_p180-225_CBO.pdf/causal-structure.pdf).
Downloaded read-only to `/tmp/sg_he1973_ch6_literal_20261126.pdf` (46 pages), SHA256
`f556a3ce6ca100e2436714911502a7034defaf8a8a285607ff4049e5d841a638`.
Printed pp. 214 and 215 were visually inspected, respectively PDF pages 35 and 36.
The copyrighted chapter is not copied into the repository.

H&E source summary (paraphrase, under 200 words): §6.2 p.184 extends curves
“from piecewise differentiable to continuous curves”. The local definition uses a
relative parameter neighborhood and one convex normal neighborhood at each
parameter value, excludes the base point, and defaults to continuous curves modulo
reparametrization. §6.6 pp.207–208 fixes endpoints; curve neighborhoods consist of
traces contained in an ambient neighborhood of the entire trace. §6.7 p.213 starts
with C¹ timelike curves and their proper-time integral. On p.214 the extended length
is the infimum, over ambient trace neighborhoods, of suprema of lengths of timelike
curves with the same endpoints inside that neighborhood. Page 215 completes the
definition by assigning zero outside the closure of the C¹ timelike class; those
curves are unbroken null geodesics. Its constructive distance definition uses the
supremum of future-directed piecewise non-spacelike lengths, with zero when no
future causal relation holds. Nontrivial constant pauses are excluded on p.184;
no separate constant-curve convention is stated here.

For cross-check only: [Minguzzi2019, §2.5 pp.32–33 and §2.10 pp.41–45](https://link.springer.com/article/10.1007/s41114-019-0019-x),
local `logs/minguzzi_lorentzian_causality_2019.pdf`, SHA256
`0fe164b293c9697d6f1dd24ae329d7e7087b5655b910b53ab3425eb96ee9588d`.
Theorem 2.12 proves existence of a locally Lipschitz parametrization. Theorem 2.37
and Remark 2.43 establish length equivalences. Remark 2.43 presents a later
variable-endpoint/C¹-causal formulation; that is **not** the literal fixed-endpoint,
ambient-neighborhood/C¹-timelike wording inspected in H&E.

## Mathematical rendering of p.184

Let `F` be a connected real interval and `c : F → M` continuous. Its literal future
non-spacelike local-order condition is:

```
for every t ∈ F,
  there exist a relative neighborhood G of t in F
  and a convex normal neighborhood U of c(t) in M,
  such that for every t₁ ∈ G,
    t₁ < t  → c(t₁) ∈ J⁻(c(t), U) \ {c(t)},
    t < t₁  → c(t₁) ∈ J⁺(c(t), U) \ {c(t)}.
```

Replace `J` by `I` for the timelike version. The `G` quantifier is relative at closed
parameter endpoints; it is not a demand for a two-sided extension there. The
neighborhood `U` is existential, not universally quantified. Its convex normal
property cannot be replaced silently by ordinary openness.

For an actual C¹ future timelike normal segment one can prove the stronger useful
local path property: for **every open** `U` containing `c(t)`, continuity gives a
relative interval `G` whose image lies in `U`; every ordered subsegment is an actual
C¹ future timelike connection contained in `U`. Distinctness follows from the
strictly increasing actual clock. Whenever an actual convex normal neighborhood
is available, this directly supplies the displayed condition. A Lean rendering
must keep any convex-normal existence dependency visible. The envelope upper
bound below does not depend on proving that existence or on testing local order.

## A direct envelope argument for this actual Gate

The following argument is ours. It avoids an unjustified differentiation of an
arbitrarily parametrized continuous curve, and does not assume a desired length
dictionary as a structure field.

Fix actual endpoints `p,q` in the same Gate. Let `P(p,q)` be the **actual** C¹ future
timelike segments with these endpoints, with their coordinate proper-time integral
`L₁(σ)`. A stronger existing PW/AC estimate may be consumed to prove the estimate
for this subclass. For each open ambient set `U` define

```
A(p,q,U) = { L₁(σ) | σ ∈ P(p,q), image(σ) ⊆ U },
B(p,q,U) = sup A(p,q,U)                 in ENNReal,
E(c)     = inf { B(p,q,U) | IsOpen U, image(c) ⊆ U }.
```

Use nonnegative lengths as ENNReal values and its genuine complete-lattice
operations. Then `sup ∅ = 0`. If some neighborhood has no approximant, `E(c)=0`;
this implements the zero branch without supplying an external null/closure witness.
If every neighborhood has an approximant, it is the displayed infimum/supremum
definition. The index family is nonempty since `U=M` is allowed. The endpoints
stay fixed in every candidate set; there are no extra endpoint-neighborhood fields.

Suppose the already-proved actual Gate estimate gives, for every `σ ∈ P(p,q)`,

```
L₁(σ) ≤ CT(q) − CT(p) = s,             0 ≤ s.
```

Every member of `A(p,q,M)` is then at most `s`, so `B(p,q,M) ≤ s`. Because `M` is
one permitted neighborhood, `E(c) ≤ B(p,q,M) ≤ s`. This works for every continuous
trace with those endpoints; in particular it covers every literal local-order trace.
It uses no claim that the original parameter is AC, no endpoint deformation, and no
equivalence theorem imported from the literature.

Now let `c` be the actual normal segment to affine time `s>0`. Its same-Gate smooth
timelike segment has actual proper time `s`. For every `U` containing its image the
segment itself belongs to `P(p,q)` and is contained in `U`; hence `s ≤ B(p,q,U)`.
Taking the infimum gives `s ≤ E(c)`, so `E(c)=s`.

For every start point `p` on the same actual initial S³, `CT(p)=0`; the endpoint
`G(s)` has `CT(G(s))=s`. Thus every continuous competitor from that S³ to `G(s)`
has envelope length at most `s`, while the actual normal realizes `s`. A supremum
over all such competitors, with a zero baseline, equals `s`. This is the ambient
S-distance statement needed for the S-ray. It does not shrink the ambient domain
to a Cauchy development and does not replace the actual maximal affine domain by ℝ.

At `s=0`, handle the degenerate segment separately: length is zero by the project's
explicit convention; the global competitor bound forces the corresponding
nonnegative supremum to zero. Do not claim that a nontrivial constant map satisfies
the strict local-order predicate.

## Reparametrization and a concrete failed shortcut

The envelope depends only on endpoints and the entire image. If two continuous
parametrizations have the same endpoints and image, their neighborhood index sets
and all candidate length sets are identical, so their envelope lengths agree by
substitution. This proves the needed trace invariance directly, including inserted
pauses when that broader class is used. No change-of-variables theorem for a
possibly singular parameter is required.

The raw-parameter claim `continuous causal → AC` is false even without pauses.
In Minkowski coordinates consider `t ↦ (t+C(t),0,0,0)` on `[0,1]`, where `C` is the
Cantor function. Its clock is continuous and strictly increasing, and the trace is
timelike in local order. It is not AC. Its raw a.e. speed integral is 1, while its
trace proper time is 2. A valid integral treatment first reparametrizes by clock;
the envelope treatment already avoids this defect.

## Promotion checklist for root's serial verification

1. The definition must expose actual open ambient neighborhoods, fixed endpoints,
   actual C¹/PW candidates, and actual coordinate proper time.
2. Derive the C¹ bound from the compiled same-Gate PW/AC theorem, not from an
   externally supplied envelope bound or distance field.
3. Prove the smooth normal candidate from the same actual maximal `G/D`, using
   `[0,s] ⊆ D`; prove its clock and proper time from the already-proved normal facts.
4. Expose literal local-order membership or its exact stronger local connection
   property; retain the convex-normal existence issue explicitly if the literal
   predicate includes that geometric object.
5. Prove all-continuous competitors bounded and the same-normal attainment; take
   the actual S-distance supremum. Use the existing no-endpoint theorem for `G/D`.
6. Keep the C0 envelope argument distinct from a general C0→locLip reparametrization
   and integral-invariance theorem, which is not proved by this source report.

No theorem or axiom check is asserted by this report. Only root may promote and
serially compile the corresponding Lean implementation.
