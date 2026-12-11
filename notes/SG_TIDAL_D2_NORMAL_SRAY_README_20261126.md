# D2: actual normal S-ray proof candidate

Status: **NOT_COMPILED**. This document and the adjacent .lean.txt contain a
mathematical derivation and complete candidate proof terms. They have not
been elaborated, kernel checked, or accepted into the production root.
Root remains the sole compiler. No new Lean, Lake, scanner, or validator
command was run by this worker.

The proof candidate is
notes/SG_TIDAL_D2_NORMAL_SRAY_20261126.lean.txt.
Its first two imports are intended promotion names for the two already
sealed NH candidates, not claims that these production modules exist.
Those earlier files remain byte-for-byte frozen.

## Same spacetime and exact statement

Let \(M\) be the existing actual G2Strict Gate and \(S\) its existing whole
embedded unit \(S^3\). Let \(\eta=1/64\), \(I=(-\eta,\infty)\), and take the
future radial unit normal through the positive cap centre:

\[
 \gamma(s)=e^s n_+ \qquad(s\in I).
\]

The previous candidate proves actual carrier membership, the actual affine
geodesic equation, unit timelike normalization, future orientation, normality
to every actual chart of the same \(S\), and actual initial second fundamental
form zero. It also realizes \(\gamma\) inside one genuine maximal affine
geodesic \(G:D\to M\), with \(I\subseteq D\) and equality on \(I\).
The new candidate proves

\[
 L(c)\le \operatorname{cosmicTime}(c(b))
             -\operatorname{cosmicTime}(c(a))
\]

for every actual finite piecewise \(C^1\), nonzero future causal competitor
\(c:[a,b]\to M\). Therefore, for every \(s\ge0\), every such competitor
starting **anywhere** on \(S\) and ending at \(\gamma(s)\) has length at most
\(s=L(\gamma|_{[0,s]})\).

The statement positiveNormalHalf_S_distance makes the distance assertion
literal using the project's existing CausLen: the supremum of all
lengths from any point of the same \(S\) is exactly \(s\), including \(s=0\).
No new conclusion-bearing witness field supplies this equality.
positiveNormalHalf_actual_maximal_S_ray transfers all future times,
unit normalization, segment lengths, the global maximizing property, and
initial normality to the **same** actual \(G,D\).
Neither \(I\) maximal nor \(D=\mathbb R\) is assumed or concluded.

## New analytic estimate

The new argument proves a temporal metric bound rather than inferring
length control merely from monotonicity of cosmic time. Write, at an
angular point of the actual full punctured-domain metric,

\[
 u=d t(V),\qquad v=g_0(S_\mathrm{ang},V),\qquad r\ge0,
 \qquad
 A=\chi\,q_Q,\quad B=\chi\,q_L .
\]

The actual double-null formula is

\[
 g(V,V)=-u^2+v^2+r
          -\frac A2(u+v)^2-\frac B2(u-v)^2.
\]

The prescribed control matrices satisfy

\[
 B\le0,\qquad A\le\frac35(-B),
 \qquad |A|+|B|\le\frac2{25}.
\]

The separate absolute-value bound is new. The old production result bounds
\(|A+B|\); that statement alone is insufficient here. The new proof adds
the two existing bounds for the individual quadratic amplitudes and then
uses the same proved radius weight bound.

For the dominance inequality, split at cosmic time \(t=1/2\).
If \(t\le1/2\), the actual null affine clock is at most one: its derivative
is \(\sqrt2\,a(t)\le2\), and it is increasing. Hence the shifted pulse
argument is at most \(-9\), in an actual open region where the pulse vanishes.
Writing \(R=a(t)^2r_0\ge0\), \(c=cTrace\), \(D_0=youngD\), \(P=controlP>0\),
the scalar coefficients are

\[
 q=-R-\frac c2,\qquad
 l=-\frac{c^2+c+2+2D_0^2/P}{2}.
\]

Completing the square gives \(l<0\) and \(q\le(3/5)(-l)\).
If \(t>1/2\), the **actual** collar jets are \(a=1,a'=a''=0\);
thus \(c=1,D_0=4,l=-2-16/P\).
The actual rotating matrix has top eigenvalue one. Its pulse is bounded
above by \(4I/5\), because its derivative-square term is nonpositive and
its partition coefficient has square at most one. Thus \(qStar\le3I/10\),
which again gives the required dominance. Multiplication by the actual
nonnegative blend preserves both inequalities, including blend zero.

When \(A\le0\), both perturbation terms are nonnegative. When \(A>0\),
use

\[
 (u+v)^2\le\frac32(u-v)^2+12v^2
\]

and rewrite the lower bound using the nonnegative coefficients
\(1-6A\) and \(-B/2-3A/4\). This proves \(g(V,V)\ge-u^2\).
At nonangular points the actual perturbation vanishes; the corresponding
background inequality follows by projecting \(V\) orthogonally off the
unit timelike radial vector. Domain restriction leaves the bilinear form
unchanged, so the same bound applies throughout the actual Gate.

For a future causal vector the already proved actual cone dictionary gives
\(u>0\). Hence \(\sqrt{-g(V,V)}\le u\). The chain rule identifies \(u\)
with the derivative of cosmic time along each actual \(C^1\) piece.
Integration, followed by the existing proper-time additivity for finite
piecewise curves, gives the stated length inequality. The radial normal
has cosmic time \(s\) and unit norm, so it attains equality.

## Quantifier and acceptance boundary

The original FG p.11–13 remarks do not rewrite the complete-line
quantifiers to curves in \(D(S)\). Their complete \(S\)-rays are in ambient
\(M\). The new maximizing theorem accordingly permits all actual ambient
Gate competitors; it does not require any competitor to stay in a selected
domain of dependence. A separately proposed \(D(S)\)-restricted problem
would need its own domain audit.

The actual project competitor class is finite piecewise \(C^1\). If an
original-theorem consumer uses a different continuous causal length
convention, the precise dictionary must preserve or compare length.
An endpoint-only causal-relation dictionary does not prove that fact.
The literal CausLen supremum theorem states exactly what this candidate
proves, rather than silently widening its curve quantifier.

Remaining promotion work:

1. Root must elaborate the earlier NH shape/normal modules, select the
   import names, and elaborate this candidate.
2. Root must check the displayed public declarations, actual dependencies,
   production-root imports, and standard-three-axiom output.
3. The literal GS/FG/FK integral/liminf consumers and sign/initial-mean
   conventions remain separate until checked. The actual normal's
   \(r(s)<0\), \(r(0)=-12\), and initial \(II=0\) are supplied by the earlier
   candidates; this note does not label the original comparisons PASS.
4. No global hyperbolicity or Cauchy-surface claim is derived here.

Only the adjacent proof candidate and this note were written in this
subtask; production sources, roots, audit files, scripts, HEAD, and all
existing sealed receipts were left unchanged by this worker.
