# KR4 active bundle: independent mathematical review

Reviewer: project AI `/root/d3_homothety_family`, a different author from
the KR drafts. **This is not external peer review or a Lean acceptance
receipt.** No Lean, Lake, scanner or validator command was run. Only new
review notes/logs were written; the active source drafts and production
files were not modified.

Conclusion: **SUPPORTED_ORDINARY_MATH_PENDING_KERNEL**. I found no
substantive mathematical counterexample to the active FTC, Selection,
ACTUAL_PARALLEL_R3 and PHYSICAL_INDEX_R2 claims. The finite-segment
quantifier, both non-strict thresholds, shifted endpoints, actual
same-G2 curvature and strict physical index comparison are preserved.
No mathematical repair is requested before root serial elaboration.
The representation/scope qualifications below should remain explicit.

The active files are exactly those listed in
`SG_TIDAL_D2_KR_HAT_API_AND_MATH_20261126.md`:

- `SG_TIDAL_D2_KR_HAT_FTC_DRAFT_20261126.lean.txt`;
- `SG_TIDAL_D2_KR_HAT_SELECTION_DRAFT_20261126.lean.txt`;
- `SG_TIDAL_D2_KR_ACTUAL_PARALLEL_R3_DRAFT_20261126.lean.txt`;
- `SG_TIDAL_D2_KR_PHYSICAL_INDEX_R2_DRAFT_20261126.lean.txt`.

The old actual R1/R2 and physical R1 are not the reviewed active targets.

## Primary text and the exact inequalities

I read the local KR PDF text and visually inspected PDF pages 3 and 4
(printed 2843 and 2844). The PDF's SHA is recorded in the review receipt.
Lemma 3.1 and Prop. 3.3 have `0<δ≤(t2−t1)/2`; the upper bound on δ is
non-strict. Prop. 3.3 has the non-strict integral threshold
`∫[t1,t2]k≥2/δ`, and its proof reaches `I(X,X)≤0`. Both sign neighborhoods
are the closed intervals centered separately at t1 and t2. The draft's
`KR33Trigger` retains all these conditions and the expanded segment's
containment in the original `[a,b]`.

The original curvature convention is the connection commutator
`R(X,Y)Z=∇X∇Y Z−∇Y∇X Z−∇[X,Y]Z`. This agrees with the project's
`C2Defs.riem` and `C2Curvature.riem_eq_nabla`. In the null, unit-E case,
the paper's `−g(R(E,T)E,T)` is `g(E,R(E,T)T)` by the actual last-slot
antisymmetry and metric symmetry. Thus the draft's `actualPotential`
has the correct sign for the paper's scalar curvature function; the
physical index is derivative energy MINUS that potential.

## Shifted hats and both endpoint sign choices

For the left endpoint the actual error is

\[
 \Gamma(A)=\int_A^{A+\delta}((t-A)/\delta)^2 k(t)\,dt
             -\int_{t_1}^{A+\delta} k(t)\,dt.
\]

When k≥0 on the original left sign neighborhood, Γ(t1−δ)≥0 and Γ(t1)≤0.
The first assertion is a nonnegative weighted integral; the second uses
`0≤(t−t1)/δ≤1`. When k≤0, applying the same proof to −k correctly reverses
both signs while preserving the zero equation. The moments F0,F1,F2 prove
continuity of Γ from continuity of k, without an extra derivative premise.

The right endpoint is reflected with `kr(t)=k(−t)` and `D=−A`. The
change-of-variable orientation yields precisely

\[
 \int_{D-\delta}^{D}((D-t)/\delta)^2 k(t)\,dt
       =\int_{D-\delta}^{t_2}k(t)\,dt,
 \qquad D\in[t_2,t_2+\delta].
\]

There is no reversed residual integral or use of the wrong sign interval.
The two roots are independent and give A≤t1, D≥t2, hence
`A+δ≤D−δ` from `2δ≤t2−t1`. The two selected weighted integrals and the
middle integral telescope to the original `∫[t1,t2]k`. The linear ramps
have total derivative energy exactly `2/δ`, so the selected hat satisfies
`Q=2/δ−∫k≤0`, including threshold equality.

## Finite FTC, corners, and strict positivity

The Picone proof keeps the flux `(u'/u)f²` on each smooth branch. Summing
the three cell estimates cancels it because the VALUES at each interface
match. It does not differentiate a kink or assume matching derivatives.
If the middle cell has zero length, its integral and flux difference are
both zero; the two surviving interface values still cancel. The left and
right ramps each retain positive length δ.

The scalar IMS identity is correct: expanding its right side gives
`(a²+b²)v²+2(aa'+bb')fv+(a'²+b'²)f²−a²kf²`, exactly the left side under
the actual pulse partition identities. It applies Picone to `a f` and
the nonnegative flat index to `b f`. No old smooth compact-support theorem
is applied directly to the kinked hat.

The actual tidal matrix is

\[
 K_{actual}=K_{pulse}-R_{actual}\operatorname{Id},\qquad R_{actual}>0.
\]

Consequently the actual index is the pulse index PLUS
`Σcells ∫R_actual f_i²`. Continuity of R is derived from the actual K and
the pulse trace. Positivity is already derived from the actual exterior
r0 and actual same-line Ricci in the collar. On the left ramp, f is
strictly positive on its nonempty open interior; this one integral is
strictly positive. No global uniform lower bound on R, annular shortcut,
or separate positivity control is assumed.

The strict-positive object here is **the actual hat index Q**, not the
actual tidal matrix. The matrix itself need not be positive definite.
The reviewed draft keeps this distinction and the correct subtraction
sign. It therefore contradicts even the selected-hat `Q≤0` equality
case, not merely a strict `∫k>2/δ` trigger.

## Arbitrary finite-segment parallel Lorentz-unit E

The active finite wrapper assumes `IsParallelAlong γ V (Icc a b)`, actual
perpendicularity there, and actual Lorentz norm +1 there. Its proof never
uses V outside that segment. `hasDerivAt_screen_coordinate` gives actual
zero derivatives of both quotient coordinates at every point of the
closed interval, including endpoint continuity. The actual interval
mean-value theorem then makes those coordinates constant on `[a,b]`.

The genuine null-screen quotient pairing gives `c·c=g(V,V)=1`. This is
not a Pi-norm assumption on V. Actual null-frame expansion and
`g_riem_tangent` annihilate V's allowed null-tangent component in the
curvature quadratic form. Therefore every such V has the same fixed-unit
scalar phase description on the whole ORIGINAL interval. A rotating
screen direction is not smuggled into the parallel quantifier.

Crucially, `KR33Trigger_transfer` needs equality only on `[a,b]`. The
explicit model is globally continuous, while the original V and its
potential may be arbitrary away from the finite segment. The selection
theorem is applied to that explicit model only after this transfer, so
global continuity/parallel extension of V is not tacitly required.

The actual metric, line, n, e and K are bound explicitly to
`G2Strict.spacetime.toC2` and `G2Strict.negativeNullLine` through the actual
restriction/frame/tidal dictionaries. No G1 carrier, G1 curvature or
independent model witness is substituted. The chosen line itself is an
already constructed complete same-G2 line; this does not extend an
arbitrary finite V to the full line.

## Physical index and remaining representation qualifications

`actual_scalar_branch_density` uses the actual covariant scalar product
rule, not a declared energy field. For a parallel V,
`D(f_i V)=f_i' V`; actual unit norm gives derivative energy `(f_i')²`.
Actual Riemann linearity and metric symmetry give curvature
`(f_i)² actualPotential(V)`. Thus each actual branch index integral agrees
with the scalar branch integral. Summing all three yields the claimed
strict positive physical `actualHatIndex`, on precisely `[A,D]`.

The package explicitly defines this physical hat index as the three
actual covariant integrals. That is the usual piecewise index-form
representation. It does not yet assert a single `S.indexForm` expression
using the global kinked field `(hat · V)`. If a downstream consumer needs
that literal expression, the correct adapter is equality of actual field
germs on the three open cells, followed by equality of densities a.e.
away from the finite knot set and finite integral additivity. It must
not require a derivative at a knot. This is a nonblocking representation
task for that stronger consumer, already exposed in the author's handoff.

Likewise, the finite field hypotheses use the project's actual two-sided
`AlongDiffAt` at closed endpoints. A consumer whose intrinsic finite
vector fields have only one-sided endpoint data needs its local
representative/endpoint dictionary; this is not a global-parallel
extension premise in the current theorem. The conventional smooth
parallel-field interpretation already has these local representatives.

The reviewed conclusion excludes Prop. 3.3 triggers on this fixed line
for all the stated finite fields. It does not say every geodesic in the
spacetime fails the criterion, that the line has no conjugate points, or
that arbitrary changing screen directions have nonnegative index. An
ALL-affine-reparameterization wrapper is also outside this bundle.

## Adversarial cases and repair disposition

1. **Negative constant sign guard:** for k=−1 (also k=+1), direct integration
   selects A=t1−2δ/3 and D=t2+2δ/3. The draft's root equations give these
   positions; fixing the outer endpoints would fail. No such replacement
   is made.
2. **Identically zero sign neighborhood:** either endpoint alternative can
   hold and IVT still finds a root. The code never needs strict sign.
3. **δ upper equality / zero middle:** branch values coincide at the single
   middle point, flux telescopes, ramp energy remains 2/δ and the positive
   residual ramp remains. No counterexample.
4. **Threshold equality:** Q_selected=0 remains inconsistent with the
   strictly positive actual Q; the argument does not discard this case.
5. **Very small positive R or a hat outside pulse support:** strictness
   comes from the actual positive ramp integral, with no claimed uniform
   margin. This does not defeat the proof.
6. **Arbitrary large null-tangent component in V:** quotient norm and
   curvature are unchanged by it; the actual tangent-annihilation lemma
   accounts for it. No ambient-norm restriction is introduced.
7. **Rotating V following a positive eigenvector:** its screen coordinates
   have nonzero derivative, so it is not among the parallel fields.
   Existing changing-direction conjugacy is therefore consistent.
8. **V changed outside `[a,b]`:** only interval coordinates, interval model
   equality and interval transfer are used. No whole-line extension is
   consumed by the active finite theorem.
9. **Curvature sign reversal / G1 substitution:** the actual original
   Riemann convention and same-G2 line were checked; both proposed attacks
   fail against the active declarations.

No source change is requested as a mathematical repair. Root remains
responsible for actual elaboration/tactic repair, production imports,
actual declaration types, standard-three-axiom audits and fresh validation.
This independent project-AI review does not close all D2 or the new V.
