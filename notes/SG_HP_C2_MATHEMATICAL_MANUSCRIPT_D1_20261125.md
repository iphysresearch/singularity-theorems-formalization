# A C² Hawking–Penrose argument with actual affine domains

**D1 first mathematical draft, 2026-11-25. NOT YET INDEPENDENTLY REVIEWED.**

This manuscript explains the mathematics represented by the existing production sources at verified source `2bc142b2f79eeaf37c9e21a325e07910a14e0e03`. The observed metadata HEAD when this work began was `24674a2d8f2c3db298f2a36943311c8e216ef5ef`. It introduces no new mathematical source. The accompanying `SG_HP_C2_D1_LEAN_MAP_20261125.md` and machine-readable map give exact declarations, complete printed Lean types, source hashes and existing kernel receipts. No Lean command was run to prepare this draft. Historical kernel verification establishes the formal assertions at its bound source; it does not constitute external mathematical peer review of this manuscript. **No external human peer review has been received.** Independent itemized review and resolution of substantive comments are separate D1 acceptance requirements.

The primary source is Hawking and Penrose, *The singularities of gravitational collapse and cosmology*, Proc. Roy. Soc. A **314** (1970), 529–548, local PDF SHA-256 `7ffe5e576b2dd2b6e94772596e000cc45497a5def26518461646dc8edc44b02f`. Printed pages 533, 538, 539, 540, 543 and 544 were inspected as actual page images for this draft. Page references below refer to printed pagination. Statements attributed to the paper are paraphrases; this is a proof elaboration, not a claim to have corrected the paper.

## 1. Scope, conventions and the two theorems

Let \(M\) be a connected, Hausdorff, second-countable smooth four-manifold without boundary, equipped with a time orientation and a Lorentz metric \(g\in C^2\), of signature \((-+++)\). Coordinate changes belong to the underlying smooth atlas. The time orientation can be specified by compatible continuous timelike fields in charts; we do not assume that the selected chart fields themselves are one global differentiable field.

We use the curvature convention for which an actual Jacobi field satisfies

\[
D_t^2J+R(J,k)k=0,\qquad k=\dot\gamma.
\tag{1}
\]

In a parallel orthonormal screen frame, \(K_{ij}=g(e_i,R(e_j,k)k)\), so that \(A''+KA=0\) and \(\operatorname{tr}K=\operatorname{Ric}(k,k)\). These identities are computed from the metric connection and its curvature; they are not additional assumptions. In the paper's \(+---\) convention the production dictionary uses \(g_{HP}=-g\) and, on diagonal arguments, \(\operatorname{Ric}_{HP}(v,v)=-\operatorname{Ric}(v,v)\).

A maximal affine causal geodesic means a map \(G:D\to M\), with \(D\subset\mathbb R\) nonempty, open and connected, satisfying the geodesic equation, whose velocity is everywhere nonzero and future causal, and which has no affine extension to a strictly larger parameter interval in \(M\). Its values outside \(D\), used to make total functions in Lean, have no geometric meaning. The definitions and all arguments below concern only legal parameters in \(D\).

Write \(p\ll q\) for chronological reachability, \(p\le q\) for causal reachability including equality, \(I^+(Z)=\{q:\exists p\in Z, p\ll q\}\), and \(E^+(Z)=J^+(Z)\setminus I^+(Z)\); reverse signs define the past sets. A future trapped set is a nonempty closed achronal set \(Z\) with compact \(E^+(Z)\). The past version uses compact \(E^-(Z)\). A trapped set is a global causal object and is distinct from a closed trapped two-surface defined by its two null expansions.

**Theorem 1 (the p.538 causal core).** Chronology, a conjugate pair on every maximal affine causal geodesic, and the existence of a future or past trapped set cannot hold simultaneously.

The actual causal proof works without the dimension or connectedness assumptions; the public historical wrapper retains them. It does not assume affine completeness, global hyperbolicity, a Cauchy surface, or a supplied causal-core theorem.

**Theorem 2 (geometric Ricci version of the p.544 corollary).** Assume chronology; \(\operatorname{Ric}(v,v)\ge0\) for every causal vector; and the causal generic condition on every maximal affine causal geodesic. If \(M\) contains any one of the following, then it is causally geodesically incomplete:

1. a nonempty compact embedded C² spacelike two-surface whose two future null expansions are strictly negative;
2. a point whose every past null generator reconverges, in the precise area sense of §7;
3. a nonempty compact embedded C² spacelike hypersurface, without an extra global achronality assumption.

There are separate theorems for a past trapped two-surface and a reconverging future cone. In each case the proved conclusion is an actual maximal \(G:D\to M\) and a real number \(T\) such that

\[
\begin{split}
&T=\sup D,\quad t<T\quad(t\in D),\\[-2pt]
&\hspace{32mm}\text{or}\\[-2pt]
&T=\inf D,\quad T<t\quad(t\in D).
\end{split}
\tag{2}
\]

Thus a finite affine endpoint is not attained by the domain. The theorem does not choose the disjunct, does not specify a null rather than timelike geodesic, and does not assert curvature blowup or metric inextendibility.

The generic condition here has its original all-geodesic quantifiers: for every actual maximal causal \(G:D\to M\), there is \(t\in D\) at which the double-antisymmetrized tensor

\[
k_{[a}R_{b]cd[e}k_{f]}k^ck^d
\]

is nonzero as a tensor in its four free slots. Equivalently there exist four tangent test vectors on which its evaluation is nonzero. Both antisymmetrizations have half weight. The production identity is the negative of one quarter of the project's four-term genericity polynomial, so nonvanishing agrees. This is not a requirement of positive Ricci or a condition on only a selected family of complete test lines.

The p.544 corollary is phrased using Einstein's equations and its energy condition. Here the curvature condition is the geometric input. The field equations, a stress-energy tensor, and their physical interpretation are not part of the formal statement. The original unoriented unit timelike inequality in the paper is equivalent to the stated all-causal Ricci inequality: normalize timelike vectors by positive scaling, use quadratic parity for past vectors, and approach a future null \(v\) by \(v+\epsilon T\), where \(T\) is an actual future timelike vector. Continuity of the C² Ricci tensor gives the null limit. There is no extra null convergence premise in this conversion.

## 2. What C² regularity supplies, and what is not used

The following bookkeeping is part of the proof.

| Object or step | Regularity actually used | Reason |
|---|---|---|
| Metric and inverse metric | C² on each chart target | Nondegeneracy gives the inverse; overlaps use actual derivatives of chart changes. |
| Christoffel symbols and geodesic spray | C¹ | The Koszul formula differentiates \(g\) once. This supplies local existence, uniqueness and C¹ dependence of the phase flow. |
| One fixed geodesic | At least C² in its curve parameter | The second-order geodesic equation is meaningful. An additional bootstrap to C³ is available from C¹ Christoffels but is not needed as an input. |
| Curvature and Ricci | C⁰ | Their formulas use \(D\Gamma\) and quadratic \(\Gamma\) terms. No derivative of curvature is used. |
| Parallel fields | C¹ as fields along the curve | They solve a linear transport equation with continuous coefficients. |
| Jacobi fields | Covariantly twice differentiable with continuous ODE coefficients | Equation (1) is a linear ODE. Initial values and covariant first derivatives determine the actual field uniquely. |
| Initial embedded surface | C² coordinate readings; local null normal C¹ | The actual second fundamental form and its continuity exist. |
| Direction normalization and compactness | C⁰ in base and direction | Chart norms are used continuously; they are never differentiated. |
| Expansion on normalized normals | C⁰ | It is the contraction of continuous second fundamental data and inverse induced Gram matrices with the normal value. |
| Radial variation phase | Joint C¹, not asserted joint C² | Differentiation of its C¹ phase with respect to the base-curve parameter gives a Jacobi field along each radial geodesic. |
| Second variation of energy | Two derivatives only in the variation parameter, obtained from the Jacobi ODE | No joint C² flow, \(D^2\Gamma\), or \(DR\) is required. |
| Exact chart gluing of corrected curves | C¹ curve pieces and C¹ phase energy | Uniform \(o(s^2)\) repairs preserve a strict quadratic timelike margin. |
| Smooth chronological witnesses | C∞ curves on their closed segments, with nonzero future timelike endpoint velocities | Actual smoothing is proved in the open cone; this does not raise metric regularity. |

Here is the key low-regularity calculation. For a C¹ field \(V\) along \(\gamma\), define the actual radial family \(F(s,t)=\exp_{\gamma(t)}(sV(t))\) on a common legal box. For each fixed \(t\), \(s\mapsto F(s,t)\) is a genuine affine geodesic. Put \(W=\partial_sF\), \(U=\partial_tF\), and \(P=D_sU\). The C¹ phase flow identifies \(U\) and \(P\) with the derivative of the same actual phase family; its variational equation gives \(D_sP=-R(U,W)W\). Therefore

\[
\partial_s g(U,U)=2g(P,U),\qquad
\partial_s g(P,U)=g(P,P)-g(R(U,W)W,U).
\tag{3}
\]

The right-hand sides are jointly continuous in the legal box. Integrating in \(t\) is justified by continuity on a compact box and differentiation only in \(s\). At \(s=0\), \(U=\dot\gamma\) and \(P=D_tV\). This is the second variation used here. It is not obtained by claiming a twice differentiable full initial-data flow.

The head piece of a surface-start variation is built explicitly in a coordinate chart. Its reading is

\[
x(t)+sV_c(t)+(1-t/\tau)K_0(s)+(t/\tau)K_1(s),
\tag{4}
\]

where \(K_0(s)=x_\Sigma(u_0+sw)-x_\Sigma(u_0)-sD x_\Sigma(u_0)w\), and \(K_1\) is the analogous mismatch at the join to the radial piece. The surface is C², and the endpoint radial curve is a geodesic in \(s\); these are sufficient for the two \(s\)-derivatives of the corrections in (4). The required regularity is proved piece by piece.

## 3. The curve classes and elementary causal tools

The primary p.533 convention uses smooth, everywhere strictly future timelike curves, including at their endpoints. A causal curve is continuous on a connected closed portion of the real line and is a limit of timelike curves. We use the page's explicit neighborhood formulation: for each compact subinterval, arbitrary endpoint neighborhoods and any open set containing the entire subcurve image, there is a smooth future timelike curve between the endpoint neighborhoods with its entire image in that open set. Endpoint neighborhoods may vary; fixed endpoints would wrongly exclude null separation.

For constructions, the production proof uses finite piecewise C¹ causal or timelike curves. The following dictionary is proved, rather than assumed: smooth chronology equals finite-piece chronology; causal endpoint reachability in the primary neighborhood class equals finite-piece causal reachability; consequently \(I^\pm,E^\pm\), achronality and trapped-set predicates coincide. A primary continuous curve is not asserted to be the same parametrized trajectory as its finite-piece endpoint connector.

This distinction matters for compact disconnection. Every original finite-piece curve is itself a primary causal curve. Hence a primary assumption that every curve with specified endpoints meets a compact set applies to that very finite-piece trajectory, and the compact hit is not transferred to a replacement curve.

The local tools behind the dictionary are as follows. A C¹ geodesic phase flow and the inverse function theorem give local exponential/logarithm comparison neighborhoods. In sufficiently small such neighborhoods causal endpoint pairs are characterized by the corresponding closed Lorentz cone. For a continuous primary curve, a finite subdivision subordinate to these neighborhoods yields finite-piece endpoint connectors. In the opposite direction, push-up moves causal segments to timelike segments within any prescribed open neighborhood of the whole compact image. Strict timelikeness is an open condition in position and velocity. Smooth approximation of the coordinate velocity, followed by a small mean correction and integration, preserves endpoints and stays in a compact timelike phase tube. Actual corner smoothing retains the two endpoint germs and nonzero velocities. A finite atlas and induction glue the pieces. No flat-at-endpoint reparametrization with zero velocity is used.

The same local construction proves openness of \(I^\pm\), the push-up implications \(\ll\circ\le\Rightarrow\ll\) and \(\le\circ\ll\Rightarrow\ll\), and local causal length comparison. These are used below only in the particular finite-piece or primary endpoint forms just specified.

## 4. From local focal data to an actual post-focal timelike connection

Let \(\Sigma\) be an actual embedded C² spacelike two-surface, \(\ell\) a C¹ nonzero future null normal field near \(p=\sigma(u_0)\), and \(\gamma(t)=\exp_p(t\ell_p)\) on its actual maximal affine interval \(D\), with \(0\in D\). For a tangent orthonormal frame \(u_a\), let \(J_a\) be the actual Jacobi solution with

\[
J_a(0)=d\sigma(u_a),\qquad D_tJ_a(0)=\nabla_{u_a}\ell.
\tag{5}
\]

The fields in (5) exist by the actual Jacobi IVP. Their initial screen matrix satisfies \(A(0)=I\), \(P(0)=\chi\), where

\[
\chi(v,w)=g(d\sigma(v),\nabla_w\ell)=-II_\ell(v,w).
\tag{6}
\]

The equality follows by differentiating \(g(\ell,d\sigma(v))=0\), including the actual Christoffel terms. It accounts for the surface boundary term in the index form. The Wronskian vanishes initially and remains zero; wherever \(A\) is invertible, \(B=PA^{-1}\) is symmetric and

\[
\theta'= -\theta^2/2-\|\sigma_{opt}\|^2-\operatorname{Ric}(k,k).
\tag{7}
\]

For a genuine surface focal combination, assume \(0<t_1<b\) belong to \(D\), \(c\ne0\), and \(\sum c_aJ_a(t_1)=\beta k(t_1)\). Subtract \((\beta/t_1)tk\) to obtain a screen Jacobi field \(Y\) vanishing at \(t_1\), with its nonzero initial tangent value. Its covariant derivative at \(t_1\) has positive screen norm: otherwise uniqueness and the screen decomposition would force the nonzero initial tangent combination to vanish.

Using a parallel extension of that derivative and an endpoint-vanishing corrector, form a continuous broken field \(V\), C¹ on \([0,t_1]\) and \([t_1,b]\), with \(V(0)=d\sigma(w)\), \(V(b)=0\). The surface index is

\[
I_\Sigma(V,V)=\int_0^{t_1}(|D_tV|^2-g(R(V,k)k,V))dt
+\int_{t_1}^{b}(|D_tV|^2-g(R(V,k)k,V))dt+\chi(w,w).
\tag{8}
\]

Integration by parts, (5)–(6), and a sufficiently small positive corrector coefficient make (8) strictly negative. This is an actual field construction. A focal label alone is not a timelike connection.

For completeness, the pointwise correction that closes that gap is explicit. Let \(Q(t)\) be the second \(s\)-derivative at zero of the unnormalized density \(g(\partial_tF,\partial_tF)\) of the surface-start family. Equations (3)–(6) give

\[
\int_0^bQ(t)dt=2I_\Sigma(V,V),\quad
q_*=2I_\Sigma(V,V)/b<0,\quad
\nu(t)=\tfrac14\int_0^t(Q(x)-q_*)dx.
\tag{9}
\]

Thus \(\nu(0)=\nu(b)=0\). Choose an actual parallel auxiliary null field \(n\) with \(g(k,n)=-1\). In each chart add \(s^2\nu(t)n_c(t)\) to the chart reading. The corrected second coefficient is exactly \(Q-4\nu'=q_*\). Its zero and first coefficients vanish. A uniform Taylor estimate on each compact cell gives a strictly negative quadratic density margin for all sufficiently small nonzero \(s\).

Corrections made in distinct charts do not agree exactly at a shared endpoint: coordinate changes are nonlinear. Actual second-order transition estimates show that the junction mismatch and the resulting phase repair are uniformly \(o(s^2)\). An affine-in-\(t\) chart correction repairs each endpoint exactly. On the compact union of the actual phase images, \(g_x(v,v)\) has a derived Lipschitz bound \(L\). The phase repair changes its value by at most \(L\,o(s^2)\); shrinking \(s\) leaves, for example, half the negative margin. The actual first future time pairing remains negative by continuity, and a timelike curve cannot change time-cone component. A finite subdivision handles the entire legal segment. These facts construct an exact finite-piece future timelike connector

\[
\sigma(u_0+sw)\ll\gamma(b)\qquad(0<|s|<\delta).
\tag{10}
\]

The moved start lies on the **same** embedded carrier because its parameter remains in the exact carrier chart domain. Consequently \(gamma(b)\in I^+(\Sigma)\), and it lies neither in \(E^+(\Sigma)\) nor in the topological boundary of \(J^+(\Sigma)\). The theorem applies to every specified legal \(b>t_1\). No numerical Ricci-specific focal bound is required in this consumer.

For a point-conjugate pair on a causal geodesic the corresponding actual variation gives a strictly longer timelike connector between endpoints surrounding the pair. In the null case the original proper time is zero, so any constructed timelike connector is longer. In the timelike case the second variation gives a strict proper-time gain. This strict comparison, not merely chronological reachability, is used in §6.

## 5. Compact normal directions and the trapped two-surface entrance

At each point of a spacelike two-surface in four dimensions, the normal plane is Lorentzian and its future null cone consists of two positive rays. A global ordering of the rays need not exist. In a chart choose norm-one representatives; on overlap with tangent map \(L\), transport by

\[
v\longmapsto \frac{Lv}{\|Lv\|}.
\tag{11}
\]

The surface tangent planes agree under the actual derivative of the parameter and ambient coordinate changes. Thus (11) sends the unordered two-element normal set to the corresponding target set, possibly interchanging its two members. The tangent maps are invertible. Positive normalization satisfies \(N(MN(Lv))=N(MLv)\), so the three-chart cocycle and inverse identities are exact. This yields an actual continuous direction bundle, without global branch labels.

To prove compactness of its normal total space, shrink each actual embedded chart to a closed parameter ball lying in its regular immersion domain and its ambient chart source. Its parameter ball is compact; the norm-one sphere is compact; the null and normal equations are closed conditions. The future condition, although expressed strictly, is relatively closed on the nonzero null sphere: a nonzero null vector cannot be orthogonal to a timelike time-orientation vector, so the forbidden zero pairing is absent. Each local set is compact. A finite collection of actual patches covers the compact surface, and their continuous inclusions cover exactly the intrinsic normal-direction set. Its total space is therefore compact and nonempty.

Chart unit norms do not fix a common affine scale. Use a finite subordinate continuous partition of unity \(\rho_i\) over the carrier and define

\[
m_e(x,v)=\sum_i\rho_i(x)\|D(e_i\circ e^{-1})_{e(x)}v\|.
\tag{12}
\]

Terms vanish where their chart is unavailable. The mass is positive for \(v\ne0\), positively homogeneous, continuous, and invariant under the actual tangent coordinate change. Hence \(v/m_e(x,v)\) gives a continuous lift of directions to actual tangent vectors, compatible in every chart, with mass one. Its image is compact. Neither the norm nor the partition is differentiated.

Expansion at this fixed normal value can be written as the trace with the inverse induced Gram matrix of the actual second fundamental form. Its value depends continuously on the C² surface jets and the normal vector, and is invariant under changes of carrier chart and tangent basis. Thus it descends to a continuous function \(\theta\) on the compact normal-direction total space. No differentiable choice of the global lift is needed: at each initial direction a C¹ local normal extension with the prescribed value is constructed, and the second-fundamental-form formula makes the expansion independent of that choice.

Strictly negative expansion on every direction therefore gives

\[
\exists\epsilon>0\quad\forall q,\qquad\theta(q)\le-\epsilon.
\tag{13}
\]

The maximum exists on the nonempty compact total space and is strictly negative. Under Ricci convergence, (7) implies a focal event by \(2/\epsilon\), unless the actual normal geodesic has a finite unattained upper affine endpoint no later than that bound. Under the reductio assumption of causal completeness the latter alternative is impossible. Combining each focal event with (10) supplies an actual chronological exit on that same normal geodesic.

There is also a more flexible finite-budget path in production. It supplies a focal event from the actual Robin boundary data (5) and a finite curvature-index budget, then uses the same bound-free post-focal consumer. It must not be assigned the Ricci-specific \(2/\epsilon\) bound. Its compactness proof uses the following argument, which also avoids any continuity assumption about a selected focal time.

Let \(\mathcal N\) be the compact fixed-scale normal initial set, and \(\Phi(q,t)\) its actual maximal-geodesic evaluation. Under completeness it is defined at every \(t\ge0\), and is jointly continuous at all such legal points. Every \(q\) has some chronological exit time \(t_q\). Since \(I^+(\Sigma)\) is open, that exit persists for initial data in a neighborhood of \(q\) at the **same** time \(t_q\). A finite subcover gives a finite upper bound \(T_0\) on these exit times. Push-up along each later ray implies that all \(t\ge T_0\) lie in \(I^+(\Sigma)\).

Every point of \(E^+(\Sigma)\setminus\Sigma\) is reached by a genuine future null geodesic segment from the surface; initial normality is derived by moving the starting point in an actual carrier chart. Positive affine rescaling places it in the chosen fixed scale. Hence

\[
E^+(\Sigma)=K\setminus I^+(\Sigma),\qquad
K=\Sigma\cup\Phi(\mathcal N\times[0,T_0]).
\tag{14}
\]

Here \(K\subset J^+(\Sigma)\) is compact. Thus \(E^+(\Sigma)\) is compact even though no global closedness of \(J^+(\Sigma)\) was assumed. After strong causality is obtained from the causal-core hypotheses, local spacelikeness gives local achronality. The compact inner extraction in §8 turns the same carrier into an actual future trapped set. Theorem 1 then contradicts completeness.

## 6. The compact-disconnection contradiction and the same maximal G/D

Call a compact set \(K\) a causal disconnection if there are sequences \(p_n,q_n\), both escaping every compact set, with \(p_n\ll q_n\), such that every relevant causal connector from \(p_n\) to \(q_n\) meets \(K\). We prove that chronology plus all-maximal-causal conjugacy rule this out.

First these hypotheses imply strong causality. If strong causality fails at a point, local causal comparison and the return-curve construction give a genuine maximal null geodesic \(G:D\to M\) with a reversed endpoint relation in the closure \(\overline J\) of the causal relation. Chronology excludes a timelike return. The local null-rigidity argument propagates the \(\overline J\) relation forward along the null geodesic; actual time reflection gives backward propagation. On any closed legal parameter interval, the set on which the relation holds is closed and has the needed one-sided local continuation, so propagation reaches endpoints surrounding an actual conjugate pair. The conjugate variation gives \(G(a)\ll G(b)\), while \((G(b),G(a))\in\overline J\). Openness of chronology then gives a closed timelike curve: approximate the reversed causal relation by nearby causal pairs and use push-up at the two chronological ends. This contradicts chronology. All propagation intervals are compact subsets of the actual \(D\).

Assume now that \(K\) is a compact disconnection. Choose a compact exhaustion and, for each \(n\), a sufficiently large compact restriction \(C_n\) containing an actual connector and the first \(n\) exhaustion sets. In a compact set, strong causality and a finite causally controlled chart cover bound the proper times of all its causal connectors: local coordinate time is strictly increasing along nonzero causal pieces, local length is controlled by its time increment, and chronology/causal control bounds the possible returns through the finite cover. Therefore the set of their lengths has a finite supremum. Select \(c_n\) with length within \(1/(n+1)\) of that supremum. A maximizing curve is not assumed to exist.

Each \(c_n\) meets \(K\), at a parameter \(m_n\). Compactness gives one limit anchor \(x\in K\), along one nonprincipal ultrafilter refining \(n\to\infty\). Successive exits from relatively compact local neighborhoods construct incoming and outgoing chains of genuine causal geodesic segments. The possible endpoint-limit alternatives are excluded because both \(p_n\) and \(q_n\) escape compact sets. Both chains have the **same** original family \(c_n\), the same \(m_n\), the same ultrafilter and the same anchor \(x\). Each has nonconvergent vertex sequence, and its finite cumulative segment lengths approximate the corresponding portions of \(c_n\) from above with arbitrarily small error.

Let \(y_i^-\) and \(y_j^+\) denote these vertices, with both zeroth vertices \(x\), and let \(L_i^-,L_j^+\) be cumulative proper times from the anchor. Then for every \(i,j\) there is no timelike connector from \(y_i^-\) to \(y_j^+\) of length \(>L_i^-+L_j^+\). Indeed, a proposed connector has a fixed positive gain. Its compact image and endpoint perturbations lie in \(C_n\) for large \(n\). Openness of strict timelike length comparison permits joining it to the unaltered outer parts of \(c_n\). The chain length errors and \(1/(n+1)\) are eventually less than this gain, contradicting the selected near-maximality. This is the mixed comparison; separate one-sided comparisons would not suffice.

At every adjacent junction, and at the anchor between the two chains, the future velocities are positive multiples. Otherwise a genuine corner-improvement construction yields a strictly longer timelike connector, contradicting the applicable vertex comparison. Choose the actual maximal geodesic \(G:D\to M\) through \(x\) with the first outgoing velocity. Recursively use the proved positive factors to assign positive affine widths to all future segments. Equality of position and velocity at a junction, geodesic uniqueness and maximality put each entire reparametrized segment inside this **same** \(G/D\). Reflect the original incoming segments in time; the reciprocal alignment factors and the reflected actual domain put them into the past side of the original \(G/D\). No arbitrary extension provider is used.

There result strictly decreasing \(s_i^-\) and strictly increasing \(s_j^+\), all in \(D\), with

\[
s_0^-=s_0^+=0,\quad G(s_i^-)=y_i^-,\quad G(s_j^+)=y_j^+,
\tag{15}
\]

\[
\forall\tau\in D\ \exists i\ s_i^-<\tau,
\qquad
\forall\tau\in D\ \exists j\ \tau<s_j^+.
\tag{16}
\]

For example, if the future sequence were bounded by a legal \(\tau\in D\), its supremum would lie in the legal interval \([0,\tau]\subset D\); continuity of \(G\) would make its vertex sequence converge, contrary to the chain construction. The past proof is the reflected argument. This proves coinitiality/cofinality **in D**, not unboundedness in \(\mathbb R\).

Positive affine reparametrization preserves actual proper time. Additivity across legal subintervals gives the exact identities

\[
L(G;s_i^-,0)=L_i^-,\quad L(G;0,s_j^+)=L_j^+,
\quad L(G;s_i^-,s_j^+)=L_i^-+L_j^+.
\tag{17}
\]

Consequently no pair of vertices admits a timelike connector longer than the actual proper time of \(G\) between them. Apply all-maximal-causal conjugacy to this actual \(G/D\). Let \(t_0<t_1\) be the resulting legal conjugate pair. Choose \(i,j\) using (16) with \(s_i^-<t_0<t_1<s_j^+\). The actual conjugate variation produces a longer timelike connector between those vertices. This contradicts (17) and the mixed comparison. Compact causal disconnection is impossible.

It remains to explain why a trapped set produces exactly such a disconnection. This step is proved using actual domains of dependence and horizons, without a noncompact Cauchy assumption. For a nonempty closed achronal \(Z\), put \(A=E^+(Z)\), let \(D_T^+(A)\) be the set met by every past-inextendible timelike curve from its point, and set \(H^+(A)=\overline{D_T^+(A)}\setminus I^-(D_T^+(A))\). Local push-up proves the required development relations with \(I^+(Z)\).

In a strongly causal spacetime a compact \(H^+(A)\) must be empty. Cover a hypothetical compact horizon by finitely many relatively compact neighborhoods with smaller causally controlled neighborhoods. From a point just to its future but outside the timelike development, follow a past-inextendible curve avoiding the development until it leaves the chosen larger neighborhood. A timelike connection from \(Z\) to that point has a last intersection with the closed development; this supplies an earlier point just outside the development in one of the other smaller neighborhoods. Iterate. Repetition of a neighborhood label contradicts its causal control, because the intermediate curve has left its larger neighborhood. This is a finite-cover argument, not an assumed horizon theorem.

If \(\overline{D_T^+(A)}\) were compact, its horizon would be compact and hence empty. Every point of that closure would then lie chronologically before a point of the development. A finite subcover by such chronological pasts yields, by repeatedly selecting a successor, a repeated point on a strictly increasing chronological chain, contradicting chronology. Thus the closure is noncompact. A compact exhaustion produces \(d_n\in D_T^+(A)\) escaping to infinity; past-inextendible timelike curves through them meet \(A\), and points \(y_n\) just before \(d_n\), still beyond the \(n\)-th exhaustion set, satisfy \(a_n\ll y_n\ll d_n\), \(a_n\in A\).

Cover compact \(A\) by finitely many chronological futures of points just to its past, and choose past-inextendible timelike rays from those finitely many points. Strong causality makes their past tails escape every compact set. Select \(p_n\) on a suitable tail with \(p_n\ll a_n\ll y_n\). Every causal connector from \(p_n\) to \(y_n\) can be appended to that past-inextendible ray. Since \(y_n\in D^+(A)\), the appended curve meets \(A\). The intersection cannot occur on the extra past tail: that would chronologically relate two points of the achronal \(A\). It therefore occurs on the **original connector itself**. Thus \(A\) is a compact causal disconnection.

For a future trapped set this contradicts the preceding no-disconnection theorem. For a past trapped set, reverse the actual time orientation and the actual curves to construct disconnection by \(E^-(Z)\), then transfer it back to \(M\). The final conjugate-pair contradiction takes place in the original spacetime, with its original all-maximal-geodesic hypothesis. This proves Theorem 1.

## 7. The all-ray light-cone entrance, including caustics

Fix \(p\). For the past cone quantify every nonzero future null \(v\in T_pM\), and follow the actual past geodesic with initial velocity \(k=-v\) and increasing affine parameter \(t\ge0\). For a physical null frame \(k,l,e_1,e_2\), with \(g(k,l)=-1\), consider the actual angular initial vectors

\[
k(w)=k+\sum_iw_ie_i+\tfrac12|w|^2l.
\tag{18}
\]

They are null and have the desired time orientation near \(w=0\). Differentiate the actual geodesic family \(\exp_p(tk(w))\) in each angular coordinate. C¹ phase dependence and its variational equation give actual Jacobi fields \(J_i\), on the whole actual central domain, with \(J_i(0)=0\), \(D_tJ_i(0)=e_i\). Let

\[
a(t)=\sqrt{\det(g(J_i,J_j))}=|\det A(t)|,
\qquad\theta(t)=\frac{d}{dt}\log a(t)\quad(a(t)>0).
\tag{19}
\]

The vertex limits are \(a(t)/t^2\to1\) and \(t\theta(t)\to2\). Thus the cone initially diverges in the direction away from its vertex. The precise reconvergence premise used in the public theorem is: on every such ray and for every legal initial physical frame, there exist \(0<a<b\in D\) such that the cone area stays positive for \(0<t\le b\), \(\theta(a)>0\), and \(\theta(b)<0\). The witnesses may depend on ray and frame. This is a mathematical rendering of the p.544 sign-change condition, not a uniform angular cutoff assumption.

There is no exclusion of rays with an earlier caustic hidden in the premise. Actual Jacobi uniqueness proves that \(a(T)=0\), \(T>0\), is equivalent to conjugacy to the **original vertex**. Given any such zero, take the first zero after an initial positive-area interval. It is attained by continuity and compactness of a legal parameter interval; area is positive before it. The mean value theorem between a positive-area point and this zero produces a point with \(a'<0\), hence negative \(\theta\), before the first zero. A still earlier point has positive \(\theta\). Likewise, if a regular negative-expansion section was originally found beyond an earlier caustic, use that earlier zero instead. This proves the equivalence of the area premise with the existing point-source Jacobi reconvergence interface.

Different legal null frames differ in the screen quotient by a constant orthogonal transformation and in representatives by null-tangent terms. The Gram area and logarithmic derivative are unchanged; all-frame and existence-of-frame formulations are proved equivalent, and legal frames exist for every nonzero null direction. Thus none of the ray or frame quantifiers is vacuous.

Under Ricci convergence and the completeness reductio, a regular negative-expansion section focuses. Normalize its actual Jacobi columns by the **constant** right factor \(A(b)^{-1}\); this keeps all columns zero at the original vertex, keeps their Jacobi equations and zero Wronskian, and preserves the expansion at the section. The resulting zero determinant produces conjugacy between \(p\) and a later point, not between two arbitrarily rebased points. The actual post-conjugate variation gives chronological exit from the vertex. In the finite-budget extension, the same original-vertex conclusion follows from the actual finite trace-index budget; the vertex is again retained.

The norm-one future null directions at a fixed point form a compact set. For past rays use the reversed orientation with the same metric. Pointwise chronological exit, actual joint flow continuity at legal times, and a finite subcover give compact \(E^-(\{p\})\), by the same compact-envelope argument as (14). Chronology makes the singleton achronal; it is nonempty and closed. Hence \(\{p\}\) is past trapped and Theorem 1 contradicts completeness. The future-cone theorem repeats this with initial \(v\) in the original orientation. The final incomplete geodesic is not claimed to be one of these cone generators or to have a prescribed temporal end.

## 8. The compact spacelike hypersurface entrance on the same carrier

Let \(Z\) be the nonempty compact embedded spacelike hypersurface supplied by the third alternative. Its local C² parameterizations have exact images \(Z\cap O\) in ambient open neighborhoods; their domains are open, so the hypersurface has no boundary. No global achronality, Cauchy property or global projection is assumed.

First show

\[
E^+(Z)\subset Z.
\tag{20}
\]

If \(q\in E^+(Z)\setminus Z\), finite horismos generation supplies an actual nonzero future null geodesic segment from some \(p\in Z\) to \(q\). Its initial velocity \(k\) must be orthogonal to \(T_pZ\). To see this directly, suppose \(g(k,w)\ne0\) for a tangent \(w\), choose its sign so the pairing is positive, and choose small \(\mu>0\). Then

\[
g(k-\mu w,k-\mu w)=-2\mu g(k,w)+\mu^2g(w,w)<0,
\tag{21}
\]

while its future pairing remains negative. Move the starting point along the **actual** chart curve on \(Z\) with velocity \(\mu w\). The local logarithm to the small positive-time point on the null ray has derivative \(k-\mu w\), so for sufficiently small positive time it is an actual future timelike connection from \(Z\). Push-up along the remaining null segment places \(q\in I^+(Z)\), a contradiction. In four dimensions the orthogonal complement of a positive three-plane is a timelike line and contains no nonzero null vector. This contradicts the required initial normality and proves (20).

It follows without curvature or completeness that

\[
E^+(Z)=Z\setminus I^+(Z),
\tag{22}
\]

which is compact because \(I^+(Z)\) is open. The surface \(Z\) itself need not be globally achronal. Under the completeness reductio, Ricci convergence plus genericity imply every-maximal-causal conjugacy and hence strong causality by §6. Actual spacelike charts are locally achronal in this strongly causal spacetime: shrink to causally controlled neighborhoods and use the positive two-point logarithm of the surface chart. Any ambient timelike connector between two points in the shrunken patch stays in the controlling neighborhood and contradicts that local spacelike comparison.

The following elementary extraction now finishes the same-carrier argument. If a compact nonempty set \(Z\) is locally achronal, it has no infinite descending chronological chain in \(Z\): a finite locally achronal cover gives two chronologically related chain points in one member, a contradiction. Consequently

\[
Z_0=Z\setminus I^+(Z)\ne\varnothing,
\qquad I^+(Z_0)=I^+(Z).
\tag{23}
\]

For the second equality, a point of \(I^+(Z)\) not reached from \(Z_0\) would allow an indefinitely descending choice of predecessors in \(Z\), still chronologically before that point. The set \(Z_0\) is achronal by its definition and closed because \(Z\) is compact and \(I^+(Z)\) open. Finally

\[
E^+(Z_0)=E^+(Z).
\tag{24}
\]

Indeed, the \(I^+\) parts agree by (23). If a point of \(E^+(Z)\) is reached from \(z\in Z\), that \(z\) must already lie in \(Z_0\); otherwise a chronological predecessor followed by the causal connector would put the endpoint in \(I^+(Z)\). The reverse inclusion is immediate. Equations (22)–(24) make \(Z_0\) a future trapped set. All objects lie in the original spacetime and on its original carrier. Theorem 1 gives the contradiction.

The p.544 paragraph instead describes taking an achronal copy in a suitable covering spacetime. The implementation above is an alternative proof elaboration using the derived strong causality and the chronological inner of the original carrier. It does not claim that \(Z\) itself becomes globally achronal, and it does not infer a Cauchy surface from a compact spacelike hypersurface.

The inner extraction (23)–(24) also applies to the compact locally achronal trapped two-surface of §5, once its actual compact horismos has been established. This is how that entrance avoids silently assuming global achronality of the original surface.

## 9. Completing the Ricci proof and extracting the actual finite end

Suppose, for contradiction, that every actual maximal nonzero future causal affine geodesic has domain \(\mathbb R\). Its causal character is constant. Along a timelike one, normalize by a positive constant to unit timelike speed; along a null one use its actual screen quotient. The actual curvature generic tensor is nonzero at some legal parameter of each line. Its trace curvature is nonnegative everywhere. The complete-line index/Riccati focusing argument then gives a conjugate pair on that very line. Production proves this from actual Jacobi equations and actual parallel frames; it does not assume pointwise positive Ricci, which would be stronger than the original generic condition.

Thus all-maximal-causal conjugacy and, by §6, strong causality hold under the reductio. In each of the three entrances §§5, 7, 8 produce a genuine future or past trapped set, with all needed carrier, nonemptiness and compactness facts proved. The p.538 core contradicts the reductio. Its negation supplies an actual maximal affine causal \(G:D\to M\) with \(D\ne\mathbb R\).

Since \(D\) is nonempty and connected, being unbounded both above and below would make \(D=\mathbb R\). It is therefore bounded on at least one side. If bounded above, put \(T=\sup D\in\mathbb R\); if bounded below, put \(T=\inf D\). Openness of \(D\) rules out attainment, giving (2). Maximality is relative to the whole spacetime, so a chosen finite coordinate restriction cannot serve as the witness. A finite endpoint is not a point of \(M\) asserted to be missing from a metric completion; it is a finite bound in the actual affine parameter of an inextendible geodesic.

Time reversal changes the selected time orientation and replaces a curve by \(t\mapsto G(-t)\), with actual domain \((-\mathrm{id})^{-1}(D)\). The metric is unchanged, velocities acquire the correct minus sign, proper time is preserved after endpoint order is reversed, and future/past trapped sets interchange on the same carrier. The past-surface and future-cone proofs obtain conjugacy and strong causality in the original spacetime before applying the reversed boundary constructions. No separately assumed genericity theorem for a reversed, independently selected spacetime is used. The resulting final theorem is again expressed using original future causal velocity and the upper-or-lower alternative (2).

## 10. Original assumptions, elaborations and boundaries

| Item | Original statement or discussion | Status of this account |
|---|---|---|
| Metric C² suffices | p.533 explicitly states this regularity threshold | Matched; §2 records the derivatives actually used. |
| Primary curve conventions | p.533 smooth strict timelike curves and continuous neighborhood-limit causal curves | Matched through proved endpoint and trapped-set dictionaries; a reverse fixed-parameter compact-open equivalence is not asserted or needed. |
| Chronology + all inextendible causal conjugacy + future/past trapped set | p.538 (3.1)–(3.3) | Theorem 1; compact disconnection, strong causality, aligned chains and strict length comparison are proved intermediates. |
| Ricci convergence and causal genericity | pp.539–540, especially (3.4), (3.10) | Actual convention, unit normalization, null-limit and antisymmetrization dictionaries; no positive-Ricci replacement. |
| Einstein equations and energy interpretation | p.544 corollary refers to the earlier field/energy equations | Deliberate geometric scope: Ricci input only. No EFE or matter-model theorem is claimed. |
| Closed trapped two-surface | p.543 definition and p.544 (3.23)(i) | Same actual compact embedded carrier, two rays, boundary term, actual focal/post-focal connection, compact horismos and inner extraction. |
| All past null directions reconverge | pp.543–544; p.544 (3.23)(ii) | Actual angular family, all rays and all legal frames, first-caustic bridge, original vertex retained; no chosen-ray substitute. |
| Compact spacelike hypersurface | p.544 (3.23)(iii) and preceding covering discussion | Same-carrier inner proof in §8 replaces the covering-copy route. This is a proof elaboration, not an allegation of error. |
| Compactness of focused segments | p.543 invokes continuity of focal points | Finite cover of open actual chronological exits proves the compact envelope, without a globally continuous choice of focal time. This supplies the needed compactness conclusion. |
| Topology | p.533 says Hausdorff/paracompact; implementation explicitly assumes second countability | Syntactic scope difference recorded. This manuscript does not claim that the formal type includes every paracompact non-second-countable presentation or that a topology-conversion theorem has been formalized. |
| Time direction of incompleteness | p.544 causal incompleteness | Only (2) is claimed, for a nonzero future causal geodesic. The sign of its finite end and its timelike/null class are not specified. |
| Trapped-set versus trapped-surface nonemptiness | p.538 versus pp.543–544 | Both are explicit; independent or open witnesses are never combined across spacetimes. |

No noncompact Cauchy surface or global hyperbolicity is used here. Such assumptions belong to an independent Penrose-type future-null theorem and cannot be inferred from this HP result. No control spacetime is treated as a singularity example. BounceWindow's positive weakening witness and the G2 strict instance are separate named production objects; neither is needed to prove the abstract p.538 core. A complete negative-Ricci test line in G2 is also distinct from its existential incomplete geodesic.

The tidal extension freezes a smooth cutoff \(\chi\) with \(\chi(0)=\chi(1)=0\) and a frequency \(\omega\) before the line quantifiers. Its whole-line hypothesis permits, for every prescribed complete causal test line, either the established scalar condition or an actual negative finite six-dimensional tidal matrix certificate. The selected geometric branch adds only its explicitly defined boundary curvature budget; the compact-hypersurface branch adds `True`. Under completeness these curvature inputs prove all the conjugacy and trapping facts just used, and the same primary causal core yields (2). These are additional conditional curvature theorems; they are not being substituted silently for the original pointwise Ricci theorem above. Their exact types and branch budgets are in the companion map.

## 11. Author's counterexample attempts and review obligations

These checks are the author's source-guided checks, **not independent review**.

| Attempted failure | Decisive obstruction or remaining boundary |
|---|---|
| Order the two normal rays globally on a nontrivial normal bundle | No ordering is used. The normalized unordered pair and its exact cocycle define the continuous total space. |
| Differentiate a nonsmooth chart norm or the chosen partition of unity | Neither is differentiated. Expansion is read from II and the value of the globally scaled vector. Local C¹ normal extensions are constructed separately. |
| Use a focal time varying discontinuously with the ray to defeat compactness | Compactness uses open chronological exits plus a finite subcover, rather than a continuous focal-time selection. |
| Let a past chain and future chain lie on different affine lines through their anchor | Mixed corner improvement proves positive initial-velocity proportionality; actual IVP uniqueness and maximality then identify their common G/D. |
| Allow chain parameters to converge to a finite end and wrongly conclude D=R | Coinitial/cofinal statements concern only legal \(\tau\in D\). Accumulation at an endpoint outside D is allowed. |
| Infer mixed maximality from two one-sided statements | The mixed comparison is proved directly from the same near-maximal family and exact cross-anchor proper time. |
| Use an early caustic to invalidate a later negative area section | First-zero compactness and the mean value theorem produce a negative regular section before that caustic. |
| Compact spacelike hypersurface not globally achronal | Only local achronality is derived under strong causality; the nonempty achronal inner is then proved. Global achronality of the whole carrier is not asserted. |
| Negative total energy of a variation but some spacelike velocities | The explicit profile (9), actual finite chart repairs and a uniform pointwise negative quadratic margin address precisely this issue. |
| Artificially truncate a complete geodesic to produce (2) | The output includes actual maximality in the whole spacetime, excluding such truncation. |
| Regard kernel acceptance as a human verification of the HP translation | Not done. The original-page/type/source correspondence and this mathematical explanation require the separate itemized review. |

The present deliverable is a first draft with an exact evidence map. D1 remains pending the separately assigned independent review and treatment of every substantive comment; the new total goal additionally requires D2, D3 and final verification on their final source commit.

## Revision record: independent comment R1 (2026-11-26)

The independent reviewer identified that the first scope sentence did not state connectedness although the public geometric theorem has an explicit `ConnectedSpace X` premise. The scope sentence now states it. Theorem 2 is read under that common scope. Theorem 1 continues to distinguish the stronger internal causal argument, which does not use dimension or connectedness, from the historical public wrapper that explicitly retains them. This addresses R1 without changing the production theorem, strengthening its conclusion, or claiming D1 accepted. Original first-draft bytes and their original hashes are retained in `logs/hp_c2_d1_first_draft_snapshot_20261126/`. Further independent comments remain for separate treatment.
