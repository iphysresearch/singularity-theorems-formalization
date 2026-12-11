# D2: explicit smooth-test QEI to repaired Beta trial

Status: **complete proof candidates, NOT_COMPILED**. The original
smooth-test-to-trial step is now written as a constructed sequence and
derived integral limits. It is no longer an external three-limit or
Lemma 4.3 conclusion hypothesis. Formal acceptance still requires root's
elaboration, actual types, imports, and axiom checks.

Only new notes/logs were written. No Lean, Lake, scanner, validator,
production-source, root-import, audit, script, or HEAD mutation was made
by this worker. Earlier sealed files and receipts remain unchanged.

## Actual approximating sequence

Use the existing proved smooth step \(\eta\), with \(\eta=0\) on
\((-\infty,0]\), \(\eta=1\) on \([1,\infty)\), and \(0\le\eta\le1\).
For \(q=m-1\) and \(\varepsilon_n=1/[8(n+1)]\), define

\[
 w(t)=t^q(1-t)^q,\qquad
 w_n(t)=w(t)\eta(t/\varepsilon_n)
                  \eta((1-t)/\varepsilon_n).
\]

These are explicit globally smooth functions. They vanish on
\((-\infty,0]\cup[1,\infty)\), and equal \(w\) on the fixed middle
interval \([1/4,3/4]\). Consequently their actual masses obey

\[
 b_n=\int_0^1 w_n\ge
 b_*=\int_{1/4}^{3/4}w>0.
\]

Set

\[
 p_n(x)=b_n^{-1}\int_0^x w_n,\qquad
 F_n(t)=p_n(1+t/v)\,p_n(1-t/u).
\]

The candidate proves actual global \(C^\infty\) regularity, \(0\le p_n\le1\),
\(p_n=0\) for \(x\le0\), \(p_n=1\) for \(x\ge1\), and
\(F_n(0)=1\). The product avoids any unproved smoothness of a piecewise
join. Its actual topological support satisfies

\[
 \operatorname{tsupport}F_n\subseteq[-v,u].
\]

For \(0<u<\tau,\ 0<v<\tau_0\), this is a compact subset of the original
open QEI interval \((-\tau_0,\tau)\). Thus every \(F_n\) is an actual
admissible original smooth compact test.

## Uniform derivative bounds without an external estimate

At the left endpoint layer \(0\le t\le\varepsilon\), the right step
factor is identically one on a neighborhood of \(t\). Put \(t=\varepsilon s\).
Then

\[
 D^kw_n(t)=\varepsilon^{q-k}
      \partial_s^kH(\varepsilon,s),\qquad
 H(\varepsilon,s)=s^q(1-\varepsilon s)^q\eta(s).
\]

The function \(H\) is given by this explicit formula and is genuinely
jointly smooth, including at \(\varepsilon=0\); it has no division by
\(\varepsilon\). Recursive partial jets are defined by actual Fréchet
derivatives in the direction \((0,1)\). Their smoothness is proved by
induction, and the chain rule identifies them with the actual one-variable
iterated derivatives of each slice.

Compactness of \([0,1/8]\times[0,1]\) supplies a bound for every such
partial jet. For \(k\le q\), the factor
\(\varepsilon^{q-k}\le1\), so the left-layer derivatives are uniformly
bounded in \(n\). The actual density is symmetric under \(t\mapsto1-t\),
which gives the right-layer bound. In the middle, both step factors
are locally one and the density has the actual jet of \(w\).
Thus the candidate proves

\[
 \forall k\le m-1\ \exists B_{m,k}<\infty\
 \forall n\ \forall t\in[0,1],\quad |D^kw_n(t)|\le B_{m,k}.
\]

This compact rescaling argument replaces a long term-by-term Leibniz
estimate. No desired uniform bound is supplied as a field, and no
geodesic-flow regularity is asserted.

## Actual limits

At every \(t\in(0,1)\), both step factors are locally one once
\(\varepsilon_n<\min(t,1-t)\). Hence, for every derivative order, the
actual density jet eventually equals the actual jet of \(w\) at \(t\).
Together with the proved uniform bounds, the actual Mathlib interval
dominated-convergence theorem gives the required density integral limits.
In particular \(b_n\to b=\int_0^1w>0\).

The primitive numerator integrals also converge on every \([0,x]\)
with \(x\in[0,1]\). Dividing by the actual masses proves \(p_n(x)\to p_m(x)\).
For \(j\ge1\),

\[
 D^jp_n(t)=D^{j-1}w_n(t)/b_n .
\]

The fixed positive lower bound \(b_*\), proved above, controls the
denominators. For every required \(0\le j\le m\), the candidate proves
both uniform bounds and

\[
 \int_0^1|D^jp_n|^2\longrightarrow\int_0^1|D^jp_m|^2.
\]

No convergence for higher orders \(j>m\) is claimed; such a stronger
claim would generally fail near the joining layers.

There is a useful exact identity of **whole actual functions**:

\[
 F_n=\operatorname{extendedTrial}(p_n,u,v).
\]

For \(t\ge0\), the first profile factor is one; for \(t\le0\), the
second factor is one, and the zero exterior values match the existing
cutoffs exactly. The earlier all-order actual norm formulas therefore
apply directly. Multiplying the proved unit-interval norm limits by
their fixed affine scale factors yields

\[
 \int_{-\tau_0}^{\tau}|F_n^{(m)}|^2
   \to\int_{-\tau_0}^{\tau}|F^{(m)}|^2,\qquad
 \int_{-\tau_0}^{\tau}F_n^2\to\int_{-\tau_0}^{\tau}F^2,
\]

where \(F\) is the actual explicitly repaired Beta trial. There is no
separate assumed all-order limit at a joining point.

The functions \(F_n\) converge pointwise to \(F\), including the joining
points, and satisfy \(0\le F_n\le1\). A continuous actual extended density
\(\rho\) is bounded on the compact interval. Dominated convergence gives

\[
 \int_{-\tau_0}^{\tau}\rho F_n^2
       \longrightarrow\int_{-\tau_0}^{\tau}\rho F^2 .
\]

All three limits consumed by the final QEI passage are thus derived
from the explicit sequence. They are not parameters of that theorem.

## Original QEI and closed parameter endpoints

Apply the original all-smooth-compact-test QEI to every \(F_n\), then
pass the actual scalar inequality to the proved three limits. This
establishes the original trial inequality for each strict interior
pair \(0<u<\tau,\ 0<v<\tau_0\).

Combining the raw QEI/past lower bound with the actual norm formulas and
the already drafted sharp FTC bound gives

\[
 3/\tau\le \widehat L_1(u)+\widehat L_2(v).
\]

For the closed upper parameter endpoints, use
\(u_n=(1-\varepsilon_n)u,\ v_n=(1-\varepsilon_n)v\).
Every pair remains strict interior, and the actual norm-cost functions
are continuous at positive \(u,v\). Passing the scalar lower bound to
the limit covers \(u=\tau\) or \(v=\tau_0\), without asserting that an
original smooth compact test touches its interval boundary.
The fixed positive margin then passes to the two infima:

\[
 3/\tau\le L_1(\tau)+L_2(\tau_0).
\]

Thus the zero-mean original contraction threshold is incompatible with
the original all-smooth-test QEI, genuine past lower bound and actual
future nonnegative density. The conclusion is the failed **joint
analytic trigger**, not failure of the upper QEI alone and not a
counterexample to Theorem 4.4.

The constants in this route use the source Eq (36) actual norm definitions.
No external all-m norm identity is assumed. The Eq (37) factorial
evaluations remain optional explicit numerical output, separate from
the variational argument. The literal original Eq (63), its endpoint
failure, and the norm-preserving local repair remain documented in the
previous frozen primary-page review. No original condition was silently
rewritten.

## New files and acceptance

1. FK_SMOOTH_DENSITY_CONSTRUCTION: explicit sequence, positive mass,
   actual smoothness, support, normalization and pointwise bounds.
2. FK_SMOOTH_DENSITY_BOUNDS: actual recursive partial jets, compact
   rescaling, all needed uniform bounds and eventual interior jet equality.
3. FK_SMOOTH_DENSITY_CONVERGENCE: actual DCT applications, mass/profile
   convergence and all required unit-interval jet-square norm limits.
4. FK_SMOOTH_QEI_BRIDGE: global trial identity, derived full-trial limits,
   original smooth-test QEI consumer, closed parameter endpoint passage,
   positive-infimum-margin and zero-mean trigger contradiction.

The exact filenames share prefix SG_TIDAL_D2_ and suffix
_20261126.lean.txt. Their imports are intended promotion names.
All declarations have candidate proof terms; none has been elaborated.

The mathematical approximation construction is no longer recorded as an
unwritten or external-field obligation. Before formal closeout, root must
compile this chain and earlier dependencies, inspect actual types and
standard axioms, and connect the actual same-normal extension density,
original uniform-normal constants and \(II=0\) to \(K=0\) consumer.
The original spacetime/global hypotheses remain separate and unchanged.
This document does not label D2 or the total goal PASS.
