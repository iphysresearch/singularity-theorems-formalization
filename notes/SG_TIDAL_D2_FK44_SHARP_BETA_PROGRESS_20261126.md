# D2: sharp margin and all-m actual Beta norm interface

Status: **NOT_COMPILED**. Three new proof candidates extend the earlier
frozen FK44 review. Old sealed files and receipts remain unchanged.
Root alone may choose production names, promote, elaborate and validate.
This worker ran no Lean, Lake, scanner or validator.

## Sharp actual lower bound

For an actual absolutely continuous boundary test \(f\), with
\(f(0)=1,f(\tau)=0,\tau>0\) and \(f'^2\) integrable, Mathlib supplies
both derivative integrability and the genuine FTC identity
\(\int_0^\tau f'=-1\).
Integrating the nonnegative square

\[
 \int_0^\tau(f'+1/\tau)^2\ge0
\]

gives the sharp Cauchy--Schwarz inequality
\(\int_0^\tau f'^2\ge1/\tau\). Therefore, for every nonnegative actual
density \(\rho\),

\[
 J_\rho[f]=\int_0^\tau(3f'^2+\rho f^2)\ge3/\tau>0.
\]

The candidate includes separate consumers with an explicit proved FTC
identity, with Mathlib AbsolutelyContinuousOnInterval, and with actual
ContDiffOn order one. It does not infer FTC merely from a continuous
function and integrable classical derivative energy. Such an inference
would fail for a Cantor-function boundary test.

The project-side density along the previous same-Gate actual unit normal
is continuous and strictly positive, so it meets the weaker nonnegative
density input on every finite future segment. No uniform positive Ricci
lower bound on the infinite halfline is required.

## The equality threshold no longer needs attained minima

Suppose the raw QEI/past argument for every admissible pair \(u,v\) gives

\[
 3/\tau\le a(u)+b(v).
\]

For any fixed \(a\), the number \(3/\tau-a\) is a lower bound for the
second value set. Thus \(3/\tau-a\le\inf b\), and then
\(3/\tau-\inf b\le\inf a\). Consequently

\[
 3/\tau\le\inf a+\inf b.
\]

The proof uses only the two parameter sets' nonemptiness and actual
pointwise bounds. It supplies the lower boundedness itself and requires
neither a chosen minimizer nor a closed-form minimum.
Thus the original non-strict zero-mean contraction threshold fails even
when expressed by infima. This also suffices for original minimum values:
each such minimum is at least the corresponding infimum.
No additional attainment theorem is necessary for the contradiction.

A second lemma permits arbitrary positive approximation errors:
if every \(e>0\) permits an actual norm cost between \(3/\tau\) and
\(L+e\), then \(3/\tau\le L\). Choosing a total error below
\(3/(2\tau)\) already contradicts \(L\le0\). This leaves room for both
approximate minimizing parameters and a Sobolev smoothing error.

The source's displayed Eq (67) closed-form minimum is not used.
Strict positivity of the original uniform \(Q_m\), when required, is
derived from a genuine line's \(Q_m(\gamma)>0\) and
\(Q_m(\gamma)\le Q_m\), rather than replacing positivity by nonnegativity.

## All-m actual Beta profile

The new candidate constructs

\[
 w_m(t)=t^{m-1}(1-t)^{m-1},\quad
 b_m=\int_0^1w_m>0,\quad
 p_m(t)=b_m^{-1}\int_0^t w_m.
\]

This is the normalized integral defining the source Eq (35), rather than
an abstract profile with endpoint conclusions supplied as fields.
Complete candidate proof terms establish:

- actual global smoothness, \(p_m(0)=0,p_m(1)=1\);
- \(p_m^{(j)}(0)=p_m^{(j)}(1)=0\) for every \(1\le j<m\);
- continuity and integrability of every actual derivative-square norm;
- the actual forward cutoff's absolute continuity, including \(m=1\);
- exact all-order norms of the actual forward cutoff and the actual
  explicitly repaired past-plus-future trial.

The endpoint-jet proof uses the actual derivative product formula and
the derivative of a monomial at zero. Symmetry of \(w_m\) supplies the
endpoint one. It is valid for arbitrary original \(m\ge1\).
The forward cutoff is proved absolutely continuous by writing it as a
smooth profile composed with a Lipschitz clipped affine argument.
It is not falsely asserted to be \(C^1\) at the cutoff for \(m=1\).

The constants are defined directly by the source Eq (36):

\[
 A_m^{\rm actual}=\int_0^1p_m^2,\qquad
 B_m^{\rm actual}=\int_0^1p_m'^2,\qquad
 C_m^{\rm actual}=\int_0^1p_m^{(m)2}.
\]

These are definitions by actual integrals, not externally supplied norm
identities. Their explicit factorial evaluations in source Eq (37) can
be proved separately; the variational trigger can consume the exact
original Eq (36) definitions without those numerical evaluations.

For every derivative order \(j\), affine substitution gives

\[
 \int_0^u
   \left|\frac{d^j}{dt^j}p_m(1-t/u)\right|^2dt
  =u(u^{-1})^{2j}\int_0^1|p_m^{(j)}|^2.
\]

The actual cutoff changes nothing outside this interval except setting
the function to zero. The proof compares actual iterated derivatives
on open pieces and uses the exact interval-integral congruence away
from finitely many joining points. It also proves integrability,
instead of silently treating an unintegrable totalized integral as a norm.
The repaired whole trial is the forward cutoff on \(t\ge0\) and the
time reflection of the corresponding cutoff on \(t\le0\).
The candidate computes all of its actual derivative-square norms
and the actual past-only norms, for all \(j\).

## Composite raw-QEI consumer

The actual norm cost is

\[
 \mathcal C[f,F]=3\int_0^\tau f'^2
   +Q_m\int_{-\tau_0}^{\tau}F^{(m)2}
   +Q_0\int_{-\tau_0}^{\tau}F^2
   -\rho_{\min}\int_{-\tau_0}^0F^2 .
\]

From the actual extended density's QEI, genuine past lower bound,
future density agreement, and actual \(F=f\) future agreement, the new
generic proof derives \(J[f]\le\mathcal C[f,F]\).
The sharp FTC result gives \(3/\tau\le\mathcal C[f,F]\).
No desired \(J\)-bound or focal point is a structure field.

For the actual constructed repaired Beta trial, the new composite
computes \(\mathcal C\) from the all-order actual norm formulas and
identifies it with the source Eq (58)/(59) shapes using the actual
Eq (36) constants. Taking the two infima preserves \(3/\tau\), so the
zero-mean trigger is impossible. The displayed QEI premise remains
the real integral inequality for each actual trial.

There is also a concrete limit-passage lemma. If smooth approximants
satisfy the QEI and their actual weighted potential, zero-order norm
and \(m\)-derivative norm integrals converge to the corresponding actual
target integrals, the target trial QEI follows by passing an inequality
to the limit. It introduces no undefined Sobolev or regularity predicate.

## Files and remaining obligations

1. SG_TIDAL_D2_FK44_SHARP_APPROX_20261126.lean.txt:
   sharp lower bound, genuine AC/C1 FTC consumers, direct infimum margin,
   approximation-error and explicit QEI integral-limit interfaces,
   actual raw norm-cost comparison.
2. SG_TIDAL_D2_FK_BETA_ENDPOINTS_NORMS_20261126.lean.txt:
   all-m construction, endpoints/jets, actual Eq (36) norms,
   affine/cutoff/repaired-whole-trial all-order norm identities, forward AC.
3. SG_TIDAL_D2_FK_BETA_QEI_COMPOSITE_20261126.lean.txt:
   computed actual trial cost, Eq (58)/(59) shapes, sharp margin for
   their infima and zero-mean trigger contradiction.

The earlier “minimum-attainment remains OPEN” item is unnecessary for
this new route. All-m actual endpoint and scaling interfaces are now
written with complete candidate proofs rather than left as prose.

Still OPEN before a formal original smooth-test trigger closeout:

- Root must elaborate all candidate modules and check their actual types,
  imports and axioms. No candidate here is yet a checked theorem.
- The original smooth compact-test QEI must be transferred to the
  actual repaired trial. The actual endpoint jets and norm integrability
  are now constructed, and a concrete integral-limit consumer is written,
  but the approximating sequence/density argument is not yet a Lean
  theorem. In particular, all-order classical jet integrability alone
  is not silently identified with \(W_0^m\) membership.
- The geometric consumer must take its past density from an actual
  extension of the same normal, retain the original uniform-normal and
  constant quantifiers, and consume the actual \(II=0\) to \(K=0\)
  dictionary. A separate past scalar function is not that witness.
- If explicit factorial output is desired, prove Eq (37) from the
  actual Eq (36) constants; it is not assumed in the norm-defined route.

This is substantive new candidate work, not formal acceptance of D2
or the total goal. Only new notes/logs were written by this worker.
