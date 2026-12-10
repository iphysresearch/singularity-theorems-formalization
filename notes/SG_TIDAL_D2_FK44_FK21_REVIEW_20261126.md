# D2 FK20 Scenario 2 and FK21: exact trigger comparison

Status: **ordinary mathematical derivation plus NOT_COMPILED Lean candidates**.
No new Lean, Lake, scanner, or validator command was run. This is a local
primary-page/source review, not an independent referee report.

The same actual G2Strict Gate metric and the same whole embedded initial
\(S^3\) are used throughout. The pending normal/II candidates supply a
future-complete unit timelike normal on \(I=(-1/64,\infty)\), its genuine
maximal extension \(G/D\), actual \(II=0\), and

\[
 r_{\rm SG}(s)<0,\qquad r_{\rm SG}(0)=-12,\qquad
 \rho_{\rm FK}(s)=-r_{\rm SG}(s)>0\quad(s\ge0).
\]

The last sign is the already frozen curvature-convention dictionary.
The initial \(K=0\) follows from actual \(II=0\) by tracing; either overall
extrinsic-curvature sign convention gives zero. It is not an arbitrary
assigned mean-curvature field. These earlier candidates still require
root's elaboration and the exact initial-mean consumer.

## Primary pages and their literal content

FK20 is sources/FewsterKontou2020_tidal_20261124.pdf, published
Class. Quantum Grav. 37 (2020) 065010.
Printed pages are two less than the physical PDF indices used by pdftoppm.

| Source | Exact role |
| --- | --- |
| Print 13 / PDF 15, Eqs (35)–(38), Table 2 | Beta polynomial and \(A_m,B_m,C_m\); QEI form |
| Print 14 / PDF 16, Eq (38) continuation, Eqs (39)–(40) | \(Q_m(\gamma)>0,Q_0(\gamma)\ge0\); smooth compact test class and Sobolev extension; scalar \(J\) |
| Print 17 / PDF 19, Eqs (57)–(62), Lemma 4.3 | Forward Beta trial, the two minimized functions, scalar estimate |
| Print 18 / PDF 20, Eqs (63)–(69), Theorem 4.4 | Past cap, QEI estimate, uniform hypotheses and original non-strict threshold |
| Print 28 / PDF 30, Eqs (A.1)–(A.3) | Explicit \(p_m(0)=0,p_m(1)=1\), endpoint jets and \(A_m\) |
| Print 29 / PDF 31, Eqs (A.4)–(A.6) | \(B_m,C_m\), scaling of derivative norms |

Existing page image used: logs/tidal_borde_d2_primary_pages_20261125/FK20_page_20.png.
New supporting images are in logs/tidal_d2_fk44_pages_20261126:
FK20_print13_constants.png, FK20_print17.png, FK20_print28_appendix.png.
The corresponding existing full-layout text was also checked.

The original timelike QEI is an **upper** bound

\[
 \int_{-\tau_0}^{\tau}\rho\,F^2
 \le Q_m(\gamma)\|F^{(m)}\|_2^2+Q_0(\gamma)\|F\|_2^2,
 \qquad F\in C_c^\infty((-\tau_0,\tau)),
\]

and, by the approximation argument printed on p.14, for
\(F\in W_0^m([-\tau_0,\tau])\).
The constants are independent of the test, may depend on the actual
extended geodesic, and obey \(Q_m(\gamma)>0,Q_0(\gamma)\ge0\).
Theorem 4.4 additionally requires uniform upper constants \(Q_m,Q_0\),
a uniform finite lower bound \(\rho_{\min}\) on every prescribed past
segment, genuine past extensions of **every** prescribed normal segment,
and the original contraction threshold. It also retains smooth global
hyperbolicity and a smooth compact spacelike Cauchy surface.

## A literal local formula discrepancy and an explicit repair

The displayed original p.18 Eq (63) reads

\[
 \widetilde f(t)=
 \begin{cases}
 0,&t\in[-\tau_0,-\tau'_0],\\
 I(m,m;-t/\tau'_0),&t\in[-\tau'_0,0).
 \end{cases}
 \tag{original (63)}
\]

This formula is retained here without silently altering its argument.
Put \(v=\tau'_0>0\). From the defining Eq (35) and Appendix p.28,
\(p_m(0)=0,p_m(1)=1\). Consequently the printed cap tends to one at
\(-v\) from the right, while the left piece is zero; it tends to zero
at \(0\) from the left, while the already specified forward test has
\(f(0)=1\). As printed, this is not even a continuous splice and cannot
be the claimed \(W_0^m\) trial.

There is a second literal inconsistency on p.13: the sentence before
Eq (35) prints \(p_m(1)=0\). Its defining normalized Beta integral and
the explicit Appendix p.28 endpoint both give \(p_m(1)=1\).
This note follows the defining integral and Appendix, and records the
inconsistent printed endpoint rather than using it to reverse the
forward trial.

A precise local proof repair is to replace only the past cap by

\[
 \widetilde f_{\rm repaired}(t)=p_m(1+t/v)
   =1-p_m(-t/v)\qquad(-v\le t<0).
 \tag{repair of the cap argument}
\]

It joins zero at \(-v\) to one at \(0\), and all derivatives of orders
\(1,\ldots,m-1\) vanish at both joins. Together with the unchanged forward
trial, its zero extension is piecewise polynomial, \(C^{m-1}\), and
belongs to \(W_0^m([-\tau_0,\tau])\).
The cases \(v=\tau_0\), \(u=\tau\), and \(m=1\) are included.

This repair does **not** change the original hypotheses, threshold, or
conclusion of Theorem 4.4. Indeed, if
\(h(t)=p_m(-t/v)\) and \(k(t)=p_m(1+t/v)\), then
\(k(t)=h(-v-t)\). Thus

\[
 k^{(j)}(t)=(-1)^j h^{(j)}(-v-t),\qquad
 \int_{-v}^0|k^{(j)}|^2
  =\int_{-v}^0|h^{(j)}|^2\quad(j\ge0).
\]

In particular the \(A_m v\) and \(C_m/v^{2m-1}\) norm terms used in
Eqs (65)–(69) are unchanged. The new Lean candidate proves the exact
endpoint checks and this affine-reflection identity for **every**
derivative-square norm. No invariance of the Ricci-weighted integral
under reflection is asserted or needed: that integral is estimated
using the constant lower bound \(\rho_{\min}\).

The source's literal Eq (63) to \(W_0^m\) step fails the endpoint check.
The explicitly repaired cap recovers the stated scalar estimate with
the **same** threshold. This is a repaired proof step, not a
counterexample to the original singularity theorem.

## Strict positivity of the actual scalar functional

Fix \(\tau>0\). For every continuous boundary test
\(f:[0,\tau]\to\mathbb R\) with \(f(0)=1,f(\tau)=0\) and finite
derivative energy, define

\[
 J[f]=\int_0^\tau\left(3f'(t)^2+\rho_{\rm FK}(t)f(t)^2\right)\,dt .
\]

The potential integrand is continuous and nonnegative, with its value
at zero equal to \(\rho_{\rm FK}(0)=12>0\). Its integral is strictly
positive. The kinetic contribution is nonnegative, so \(J[f]>0\).
No positive lower bound on \(\rho\) over the entire future halfline
is needed. Continuity and positivity on each finite segment suffice.

The phrase “continuous boundary test” must retain the finite-energy
condition: continuity alone does not imply \(f'^2\) is integrable.
In Lean an unintegrable Bochner integral is totalized to zero, so one
must not write an unconditional real-valued positivity theorem for
all continuous functions. Original piecewise smooth Beta tests and
the \(W^{1,2}\) finite-energy class satisfy the needed integrability.
If an extended nonnegative energy is used instead, the infinite
energy case has value \(+\infty>0\), but that is a different definition.

## Derivation of the original threshold estimate

Write \(u=\tau'\in(0,\tau]\), \(v=\tau'_0\in(0,\tau_0]\), \(p=2m-1\).
The unaltered forward trial is
\(f(t)=p_m(1-t/u)\) on \([0,u]\) and zero afterwards.
Use the explicitly repaired past cap above. The actual norm identities are

\[
 \int_0^\tau f'^2=B_m/u,\quad
 \int_{-\tau_0}^{\tau}\widetilde f^{(m)2}
   =C_m/u^p+C_m/v^p,\quad
 \int_{-\tau_0}^{\tau}\widetilde f^2=A_m(u+v),\quad
 \int_{-\tau_0}^0\widetilde f^2=A_m v.
\]

Here the exact printed constants are

\[
 A_m=\frac12-\frac{(2m)!^4}{4(4m)!\,m!^4},\quad
 B_m=\frac{(2m-2)!^2(2m-1)!^2}{(4m-3)!(m-1)!^4},\quad
 C_m=\frac{(2m-2)!(2m-1)!}{(m-1)!^2}.
\]

For completeness, put \(b=B(m,m)\) and
\(p'_m=x^{m-1}(1-x)^{m-1}/b\).
The \(B_m\) identity is the elementary Beta integral for \(p_m'^2\).
Repeated integration by parts \(m-1\) times, using the zero endpoint
jets, gives \(C_m=(2m-2)!/b\).
For \(A_m\), symmetry gives \(\int p_m=1/2\).
The identity
\((x(1-x)p'_m)'=m(1-2x)p'_m\), followed by integration by parts after
multiplication by \(2p_m-1\), yields

\[
 \int_0^1p_m(1-p_m)
  =\frac1m\int_0^1x(1-x)p_m'^2
  =\frac{B(2m,2m)}{m\,B(m,m)^2}.
\]

Subtract this from \(1/2\) to obtain the displayed \(A_m\).
Affine substitution gives all four segment norm identities.

The Sobolev extension of the smooth-test QEI is also substantive.
Zero-extend the repaired trial; first contract its support slightly
towards zero, then mollify within the remaining endpoint margins.
The resulting tests are in \(C_c^\infty((-\tau_0,\tau))\) and converge
in \(W^{m,2}\). The \(m\)-derivative and zero-order norms converge.
Since the actual extended density is continuous on a compact interval,
it is bounded, and

\[
 \left|\int\rho(F_n^2-F^2)\right|
 \le\|\rho\|_\infty\|F_n-F\|_2(\|F_n\|_2+\|F\|_2)\longrightarrow0.
\]

Hence the QEI holds for the repaired trial. Passing to uniform
constants preserves it because both squared norms are nonnegative.
Splitting at zero and using the genuine past lower bound gives

\[
 J[f]\le
 \underbrace{\frac{Q_mC_m}{u^p}+\frac{3B_m}{u}+A_mQ_0u}_{\widehat L_1(u)}
 +
 \underbrace{\frac{Q_mC_m}{v^p}+A_m(Q_0-\rho_{\min})v}_{\widehat L_2(v)}.
\]

This is the original Eq (66), now with a correctly spliced trial.
It is proved from actual integrals in the generic Lean candidate;
the desired \(J\le0\) is never supplied as a certificate field.

Both minima in original Eq (60) are attained. Each function is continuous
on its positive parameter interval and diverges to \(+\infty\) as the
parameter decreases to zero, because \(Q_mC_m>0\) and \(p\ge1\).
For \(\widehat L_2\), a possibly negative linear term is bounded below
on \((0,\tau_0]\), so it does not affect this argument. Restricting to
a sufficiently small closed-away-from-zero compact interval therefore
gives actual minimizers \(u_*,v_*\). This is essential at the original
**non-strict** threshold; approximate infima would not suffice.

## Exact failed conjunction and FK21 common necessary premise

On the actual normal under discussion, assume jointly the original
genuine past extension, all-test QEI with the original constant
requirements, the uniform past lower bound, and

\[
 -K\ge L_1(\tau)+L_2(\tau_0).
\]

At the same initial surface \(K=0\). Applying the repaired-trial
estimate at the actual minimizers gives

\[
 0<J[f_{u_*}]\le L_1(\tau)+L_2(\tau_0)\le0,
\]

a contradiction. Thus this **joint analytic trigger** cannot hold on
the same G2 initial surface. If the demanded past extension is absent,
that is already a failed conjunct; if it exists, its density must agree
with the actual future normal by actual geodesic uniqueness and yields
the contradiction above. No arbitrary independent past function is a
geometric witness.

This is not an argument from the singularity theorem's conclusion or a
postulated focal point. It does not say that the QEI upper bound alone
fails, that \(L_2\) is always positive, or that Theorem 4.4 has been
refuted. A large \(Q_0\) may give a valid upper QEI; the contraction
threshold and the other conjuncts must then fail together.

FK21 arXiv2021 version, original p.13 Theorem 5.1(ii), requires
\(\rho(t)\le\rho_0\le0\) on a positive initial interval along **each**
specified normal. The actual same normal has \(\rho(0)=12\), so this
particular shared geometric necessary premise is false already at
\(t=0\). Its additional upper restriction
\(\tau_0<\tau T_0/(T_0+2\tau)\) cannot remove zero from that interval.
The same check applies to FK20 Scenario 1/Theorem 4.2.
It does not assert nonexistence of a Hadamard state or a solution of
the semiclassical Einstein equation; those are different predicates.

## Candidate files and exact remaining formal obligations

The two new notes-only proof candidates are:

1. SG_TIDAL_D2_FK44_SCALAR_CERTIFICATE_20261126.lean.txt:
   exact constants and low-order checks; printed/repaired cap endpoints;
   all derivative-square norm invariance under reflection;
   finite-energy boundary \(J>0\); uniform-QEI monotonicity;
   actual integral estimate; nonexistence of a nonpositive raw trial
   certificate; failure of a nonpositive initial upper bound.
2. SG_TIDAL_D2_FK_NORMAL_COMPARISON_20261126.lean.txt:
   density exactly minus actual Ricci on the previously drafted same
   Gate normal; actual finite-segment continuity and positivity;
   \(J>0\) for every admissible boundary test; the FK20/FK21 initial
   necessary-predicate failure, including fixed G2Strict wrappers.

Every candidate has explicit proof terms and is **NOT_COMPILED**.
No production import or axiom check is claimed.
The generic scalar certificate uses explicit actual norm identities
and the trial QEI as hypotheses; it does not by itself formalize the
original all-smooth-test antecedent.

Still OPEN in Lean: the all-\(m\) Beta polynomial endpoint-jet and norm
identities, zero-extension/Sobolev approximation passage from the
original smooth-test QEI to the repaired trial, actual attainment of
both parameter minima, the original uniform-normal/geometric
past-extension instantiation, and the zero-II to the exact FK \(K\)
consumer. Those steps are proved above in ordinary mathematics but
must not be replaced by an externally supplied Lemma 4.3 conclusion.
Root must additionally elaborate the earlier actual normal/II
candidates and these files, inspect their actual types/axioms, and
choose the production import names. D2 is not marked formally closed.
