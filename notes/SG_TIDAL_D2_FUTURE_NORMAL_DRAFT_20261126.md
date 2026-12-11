# D2: a future-complete unit timelike normal in the same G2 Gate

2026-11-26. **NOT COMPILED. Ordinary mathematical proof and proposed API only.** This file supplies a concrete implementation route for the normal-halfline and II obligations in SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md. It introduces no production declaration and is not a Lean acceptance receipt. No Lean, lake, scanner or validator was run. Root remains the sole compiler. The D1 manuscript and map are otherwise frozen at their R1 revision pending independent review.

The spacetime is exactly G2Strict.spacetime, with the radius chosen once by G2Strict.radius, and the initial carrier is exactly Gate.gateEmbeddedUnitSlice G2Strict.radius, the entire embedded radiusSquare=1 sphere. No new radius, metric, connected component, or initial surface is selected. The complete fast timelike lines already in production generally have nonzero angular momentum and are not substituted for normal curves here.

## 1. Candidate fixed before the halfline quantifiers

Use the existing coordinates \(z\in E4\), Euclidean coordinate product edot, radiusSquare \(R(z)=\sum_i z_i^2\), and cosmic time \(t(z)=\tfrac12\log R(z)\). The Pi norm on E4 is not the Euclidean norm; none of the following identifies its norm sphere with the initial sphere.

Let

\[
h=\mathrm{Gate.height}=1/32,\qquad
\eta=h/2=1/64,\qquad I=(-\eta,\infty),
\]

\[
\phi_+=\mathrm{angularClock}(\mathrm{collarWarp},h),\qquad
n=\mathrm{nullUnitPoint}(\phi_+).
\]

Then radiusSquare \(n=1\). The raw affine curve is

\[
\gamma_{\rm raw}(s)=e^s n
 =\mathrm{nullCirclePoint}(s,\phi_+).
\tag{N1}
\]

The label p=0 in the suggested timelike construction means **zero angular momentum**, not the removed coordinate origin of the spacetime. Equation (N1) gives the simpler direct formula: cosmic time equals affine proper time and its angular coordinate is constant.

At \(s=h\), (N1) is exactly Gate.pointPlus:

\[
\gamma_{\rm raw}(h)
 =\mathrm{nullCirclePoint}\bigl(h,\mathrm{angularClock}(\mathrm{collarWarp},h)\bigr)
 =\mathrm{Gate.pointPlus}.
\tag{N2}
\]

For \(s\in I\), \(s>-\eta>-h\), so the negative gate slice is never met. This is why no small-radius estimate involving the other cap is needed. In particular, no argument claims this radial curve survives both gates on all of \(\mathbb R\).

To obtain a total function into the actual Gate carrier, define only for storage

\[
c(s)=\max(s,-\eta),\qquad
\widehat\gamma(s)=\mathrm{nullCirclePoint}(c(s),\phi_+).
\tag{N3}
\]

The function \(\widehat\gamma\) is continuous everywhere and equals \(\gamma_{\rm raw}\) on the open set \(I\). At each legal parameter their germs agree, hence so do all derivatives actually used. The corner at \(-\eta\) lies outside \(I\). This total extension is not claimed to be a geodesic there.

## 2. Every point belongs to the same connected Gate component

The production carrier is

\[
V_\epsilon=\mathrm{connectedComponentIn}(\mathrm{Gate.domain}\ \epsilon)
             (\mathrm{Gate.anchor}),\qquad \epsilon=\mathrm{G2Strict.radius}>0.
\]

It is not enough to check that the curve lies in the open gate domain; the component must also be the same one.

First, \(\widehat\gamma(s)\) lies in ControlledTube.good for every real \(s\), by axis_mem_good, which holds for every cosmic time and every circle angle. The actual cosmic-time identity gives \(t(\widehat\gamma(s))=c(s)\). At the positive gate, \(c(s)=h\) implies \(\widehat\gamma(s)=\mathrm{pointPlus}\), and its distance to that center is \(0<\epsilon\). At the negative gate, \(c(s)\ge-\eta>-h\) makes equality impossible. Hence the whole image of (N3) lies in Gate.domain \(\epsilon\).

Its initial point \(n=\widehat\gamma(0)\) lies in unitSliceCoords, since \(R(n)=1\). Production already proves the whole unitSliceCoords lies in this same Gate component, and proves it preconnected.

A direct source-compatible component proof, without introducing a path theorem, is:

1. range \(\widehat\gamma\) is preconnected, as the continuous image of \(\mathbb R\).
2. It intersects unitSliceCoords at \(n=\widehat\gamma(0)\).
3. The union of these two preconnected sets is preconnected.
4. That union lies in Gate.domain \(\epsilon\) and contains Gate.anchor, through the sphere.
5. The maximality of connectedComponentIn puts the union, hence the curve's entire image, in \(V_\epsilon\).

The relevant existing Mathlib signature was read directly:

~~~lean
IsPreconnected.union (x : α)
    (H1 : x ∈ s) (H2 : x ∈ t)
    (H3 : IsPreconnected s) (H4 : IsPreconnected t) :
    IsPreconnected (s ∪ t)
~~~

Its use with \(s=\mathrm{unitSliceCoords}\), \(t=\mathrm{range}\widehat\gamma\), and \(x=n\), followed by IsPreconnected.subset_connectedComponentIn, mirrors the existing Gate.curve_image_subset_carrierSet proof. That existing lemma itself cannot be applied verbatim: it requires the curve at zero to equal Gate.anchor, whereas the new normal starts at the positive-cap angle \(n\). The union-with-sphere step discharges exactly that mismatch.

Thus define

\[
\gamma(s)=\langle\widehat\gamma(s),\ 
  \widehat\gamma(s)\in V_\epsilon\rangle:
 \mathbb R\longrightarrow\mathrm{G2Strict.Carrier}.
\tag{N4}
\]

The underlying point, metric and initial sphere are those already used by G2Strict.initial.

## 3. The actual metric supplies the affine geodesic equation

This step uses a metric first-jet theorem, not a geodesic-control hypothesis.

For every \(t,\phi\), the existing Tube.metric_axis_firstJet proves that the actual Tube metric and the radial-warp metric have equal values and actual Frechet first derivatives at nullCirclePoint \(t\ \phi\). Therefore their actual Christoffel symbols are equal there, by LorentzMetric.Γ_eq_of_firstJet. Domain restriction changes no metric, Christoffel or curvature values: the restrictDomain_g, restrictDomain_Γ and restrictDomain_ricci equalities are literal in MetricDomainRestriction.lean.

For the radial-warp metric the production theorem Γ_radial_self is

\[
\Gamma_z(z,z)=-z.
\tag{N5}
\]

Since \(\gamma_{\rm raw}'=\gamma_{\rm raw}\) and \(\gamma_{\rm raw}''=\gamma_{\rm raw}\), the actual controlled, and then actual Gate, equation is

\[
\gamma_{\rm raw}''+
 \Gamma^{\mathrm{Gate}}_{\gamma_{\rm raw}}
     (\gamma_{\rm raw}',\gamma_{\rm raw}')=0.
\tag{N6}
\]

Alternatively, choose the actual radial-background initial point
\(\langle n,\ R(n)>0\rangle\), apply isGeodesic_radialCurveCoords on \(\mathbb R\), and transport that actual raw curve with IsGeodesic.of_firstJet, just as the existing Tube.completeTimelike_isSpacetimeGeodesic proof does at angle zero. The new ingredient is only the arbitrary constant angle \(\phi_+\); metric_axis_firstJet already quantifies it.

To handle the total storage function correctly, first restrict this raw geodesic to the actual nonempty open preconnected interval \(I\). Use equality on \(I\) with (N3) to apply IsGeodesic.congr. Then restrictDomain_isGeodesic_iff adds the proved image inclusion in \(V_\epsilon\), and OpenMetric.spacetime_geodesic_iff turns it into

\[
\mathrm{G2Strict.spacetime.IsSpacetimeGeodesic}\ \gamma\ I.
\tag{N7}
\]

Both smooth and toC2 versions are available via the existing toC2_geodesic dictionary. No assertion that \(I\) is the maximal domain is made.

## 4. Unit future velocity and actual normality

On \(I\), the actual velocity in the preferred OpenMetric chart is the coordinate derivative, so

\[
\dot\gamma(s)=\gamma_{\rm raw}(s).
\tag{N8}
\]

The common actual metric value on the circle axis satisfies g_time_time:

\[
g_{\gamma(s)}(\dot\gamma(s),\dot\gamma(s))=-1,\qquad
g_{\gamma(s)}(\mathrm{timeVector},\dot\gamma(s))=-1.
\tag{N9}
\]

This proves future unit timelikeness and nonzero velocity at every legal parameter, not merely at the initial point.

At \(s=0\), \(\gamma(0)=n\), \(\dot\gamma(0)=n\), and the entire actual sphere has tangent plane

\[
T_z I_{\rm initial}=\{V:\mathrm{edot}(z,V)=0\}.
\tag{N10}
\]

The inclusion of every actual production sphere-chart tangent in this kernel is already graph_val_radialU_fderiv (or rawGraph_radialU_fderiv_eq_zero). At \(R(z)=1\), radialU is exactly edot \(z\). Equality of the tangent plane with this kernel follows from injectivity of the actual three-dimensional sphere-chart derivative and the common dimension three; it is not necessary to introduce an abstract carrier with independently declared tangent spaces.

At every point of the initial sphere the actual metric agrees with collarMetric on an ambient neighborhood, by ControlledTube.metric_unitSlice_germ. The radial identity then gives

\[
g_z(z,V)=-\mathrm{edot}(z,V)=0
 \quad(V\in T_zI_{\rm initial}).
\tag{N11}
\]

Equations (N8)–(N11) prove that (N4), starting at the **same** whole embedded sphere, is a future unit timelike normal half-geodesic.

## 5. Initial II vanishes on the whole actual sphere

The following identity is stronger than vanishing of a traced mean and is independent of the sign convention for II:

\[
V+\Gamma^{\mathrm{Gate}}_z(V,z)=0
\quad\bigl(R(z)=1,\ \mathrm{edot}(z,V)=0\bigr).
\tag{N12}
\]

Here the normal field in coordinates is the actual identity field \(N(z)=z\), whose derivative is the identity. Its covariant derivative tangent to the sphere is therefore zero.

To prove (N12) from actual metric derivatives:

1. ControlledTube.metric_unitSlice_germ identifies the actual controlled metric with collarMetric on an ambient neighborhood of \(z\). Its value and first derivative agree; Γ_eq_of_firstJet identifies their constructed connections.
2. The Gate restriction keeps that connection literally unchanged.
3. The radial-warp Γ_eq identifies it with the explicit production Gam:

\[
\begin{split}
\Gamma_z(V,W)={}&(H-1)
 [u_z(V)W+u_z(W)V]\\
&+\big[(1-2H)u_z(V)u_z(W)
 +(1+aa')q_z(V,W)\big]z ,
\end{split}
\]

where \(u_z(z)=1\), \(q_z(z,\cdot)=0\), and \(H=a'/a\) at cosmic time \(t(z)\).

4. On the sphere, \(t(z)=0\), \(a(0)=1\), and \(a'(0)=0\), by collarWarp_zero and collarWarp_deriv_zero. For tangent \(V\), \(u_z(V)=0\). Taking \(W=z\) leaves exactly \(-V\), proving (N12).

Let \(\sigma\) be any actual C² production chart of the same sphere. On its parameter neighborhood \(N(\sigma(u))=\sigma(u)\) is a future unit normal and

\[
\nabla_{d\sigma(v)}N=0.
\tag{N13}
\]

Differentiate the actual normality identity \(g(N,d\sigma(w))=0\), using metric compatibility:

\[
g(N,\nabla_v d\sigma(w))
 =-g(\nabla_vN,d\sigma(w))=0.
\tag{N14}
\]

Thus the actual second fundamental bilinear form is zero in every actual sphere chart, and all its tangent-frame traces are zero. In particular, the GS expansion, FG initial expansion and FK initial mean-curvature \(K\) are zero after their own sign dictionaries are supplied. No ambiguity of sign changes a zero tensor, but the dictionaries must still identify the same field and same initial carrier.

The regularity in this computation is the existing smooth metric and smooth sphere-chart readings. An ambient metric germ is used before differentiating; equality of metric values only on the sphere would not suffice. No null-normal predicate is applied to this timelike normal. The name nullSecondFF in SG32Spec is an algebraic coordinate construction, but its null-normal theorems cannot be imported without checking their hypotheses. A clean first API is (N12), followed by a general normal/II identity (N14).

An explicit coordinate target for (N14), suitable before any new abstract II interface, is: for each production graph reading \(x(u)\) and all parameter tangent vectors \(v,w\),

\[
g_{x(u)}
 \left(x(u),D^2x(u)[v,w]
 +\Gamma_{x(u)}(Dx(u)v,Dx(u)w)\right)=0.
\tag{N15}
\]

The graph has \(R(x(u))=1\) on its actual open parameter domain. Differentiating that identity twice gives
\(\mathrm{edot}(x,D^2x[v,w])=-\mathrm{edot}(Dxv,Dxw)\).
At \(t=0\), the actual Gam on two tangent vectors is
\(\mathrm{edot}(Dxv,Dxw)x\).
The radial metric pairing is minus edot with \(x\). The two terms cancel, providing a second direct coordinate proof of (N15).

## 6. Actual maximal development, with its domain retained

Equation (N7) already defines a legal future-complete half-geodesic: every \(s\ge0\) lies in \(I\). If a literature adapter requires the actual maximal geodesic rather than an open-domain representative, use

\[
G=\mathrm{spacetime.toC2.maxGeo}\ \gamma(0)\ \dot\gamma(0)\ 0,
\qquad
D=\mathrm{spacetime.toC2.maxDom}\ \gamma(0)\ \dot\gamma(0)\ 0.
\]

The existing maxGeo_spec gives actual maximality, \(0\in D\) and the prescribed initial value and velocity. Apply the proved IsMaximalSpacetimeGeodesic.extend to (N7) at the common legal parameter zero. It yields

\[
I\subset D,\qquad G|_I=\gamma|_I.
\tag{N16}
\]

Hence \([0,\infty)\subset D\). The actual maximal domain is unbounded above; it is not replaced by \(I\), nor is it asserted equal to \(\mathbb R\). Unit future timelikeness on all of \(D\) follows from constant velocity norm and future propagation from zero. Ricci comparisons on the halfline use the actual germ equality from (N16).

The endpoint \(-\eta\) is only an artificial left endpoint of our convenient representative. It lies strictly above the excluded negative gate time and the untruncated radial formula can extend somewhat further left. Thus this draft **does not** declare \(I\) a maximal interval or claim past incompleteness at \(-\eta\).

## 7. Ricci along this normal: actual formula and comparison consequences

The existing Tube.metric_ricci_all is valid at every circle angle. Set its test vector equal to the radial velocity \(z=\mathrm{nullCirclePoint}(s,\phi_+)\). Both actual double-null coframes have value \(1/\sqrt2\) on \(z\). The actual radial background Ricci is \(-3a''(s)/a(s)\). Therefore, for every \(s\in I\), and in particular for \(s\ge0\),

\[
r(s)=\mathrm{spacetime.ricA}(\gamma)(s)
=-3\frac{a''(s)}{a(s)}
 +\frac{\mathrm{tr}\,Q(s)+\mathrm{tr}\,L(s)}2.
\tag{N17}
\]

No new Ricci field is postulated. The Tube result, restriction dictionary, actual velocity (N8), and same actual halfline give (N17). Its angle independence does not assert that the full perturbed metric has an arbitrary O(4) symmetry.

At zero the perturbation coefficients vanish because blend \(0=0\), while
\(a(0)=1\), \(a''(0)=4\). Thus

\[
r(0)=-12.
\tag{N18}
\]

At every legal parameter, actual Good membership plus unit timelikeness gives the already-established metric predicate

\[
r(s)<0.
\tag{N19}
\]

The function \(r\) is continuous on \(I\). Define the FK-sign density
\(\rho(s)=-r(s)>0\); in particular \(\rho(0)=12\).

These facts support the following **ordinary-mathematical, not yet compiled** necessary-condition failures, always on the same future unit normal and the same initial sphere with zero II:

| Frozen comparison | Actual scalar consequence on this halfline | Exactly what still needs integration |
|---|---|---|
| GS Prop.2 | Every positive finite prefix integral of \(r\) is negative; their nonincreasing improper limit cannot be \(>0=\theta\). | Use the original improper-integral convention; do not use Lean's real Bochner integral without an Integrable proof. |
| FG Thm.5.1 | For every \(c\ge0,T\ge0\), \(\int_0^T e^{-2cs/3}r(s)\,ds\le0\). Consequently its extended-real liminf is at most \(0\), and cannot exceed \(\theta+c/2=c/2\). | Bind the original normal quantifier and actual liminf convention; no scalar total-integrability assumption is needed for the finite-prefix sign proof. |
| FK Prop.3.1 | For every \(c\ge0,\tau>0\), \(\int_0^\tau(1-s/\tau)^2e^{-2cs/3}\rho(s)\,ds\ge0\); its extended-real liminf plus \(c/2\) is nonnegative and cannot be \(<-K=0\). | Preserve the sign \(\rho=-r\); never replace liminf of a negative density by minus liminf. |
| FK Thm.4.2 and FK2021v1 Thm.5.1 common initial geometry | \(\rho(0)=12>0\) violates their required initial \(\rho\le\rho_0\le0\). A nonempty initial interval also fails if its endpoints are formulated differently, by continuity. | Match each original interval endpoint convention. This is a geometric necessary-input failure, not a denial that any quantum state or QEI estimate exists. |
| FK Thm.4.4 scenario2 | For every nonzero regular scalar boundary test \(f\), \(J(f)=\int(3|f'|^2+\rho f^2)>0\). | The precise original threshold lemma must still be connected to show its joint trigger would produce some \(J\le0\). Do not assert the threshold failure merely by guessing constants or excluding a QEI alone. |

For strict positivity of \(J\), take a point where the continuous nonzero \(f\) is nonzero, use continuity and \(\rho>0\) to obtain a positive-measure subinterval with \(\rho f^2>0\), and integrate. No uniform positive lower bound on \(\rho\) over an infinite halfline is asserted.

This normal half-geodesic is **not automatically an S-ray**. None of (N1)–(N19) proves maximality of its proper time among all causal curves from the initial sphere. Therefore the FG remarks that reduce hypotheses to S-rays, and any claim about that reduced version, remain a separate OPEN comparison. Likewise this construction alone does not prove that the entire initial sphere is Cauchy, that the Gate is globally hyperbolic, or that no noncompact Cauchy surface exists.

## 8. Proposed Lean API: names below do not yet exist in production

The following signatures are implementation targets, not previously checked declarations. Retain the existing namespaces and take \(\epsilon=\mathrm{G2Strict.radius}\) only in a final wrapper.

~~~lean
-- Proposed definitions, NOT COMPILED.
-- Namespace: RadialWarp.ControlledTube.Gate
def normalEta : ℝ := height / 2
noncomputable def positiveNormalAngle : ℝ :=
  angularClock collarWarp height
noncomputable def positiveNormalRaw (s : ℝ) : E4 :=
  nullCirclePoint s positiveNormalAngle
noncomputable def positiveNormalStored (s : ℝ) : E4 :=
  positiveNormalRaw (max s (-normalEta))
def positiveNormalDomain : Set ℝ := Ioi (-normalEta)
~~~

Expected named lemmas, in implementation order:

~~~lean
positiveNormalRaw_cosmicTime (s : ℝ) :
  cosmicTime (positiveNormalRaw s) = s

positiveNormalStored_eq_on :
  EqOn positiveNormalStored positiveNormalRaw positiveNormalDomain

positiveNormalStored_mem_domain
  {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  positiveNormalStored s ∈ domain ε

positiveNormalStored_mem_carrierSet
  {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  positiveNormalStored s ∈ carrierSet ε

-- Define only after the actual membership lemma above.
noncomputable def positiveNormalHalf (ε : ℝ) (hε : 0 < ε) :
  ℝ → GateCarrier ε

positiveNormalHalf_geodesic (ε : ℝ) (hε : 0 < ε) :
  (gateSpacetime ε).IsSpacetimeGeodesic
    (positiveNormalHalf ε hε) positiveNormalDomain

positiveNormalHalf_unit (ε : ℝ) (hε : 0 < ε)
  {s : ℝ} (hs : s ∈ positiveNormalDomain) :
  (gateSpacetime ε).gA (positiveNormalHalf ε hε)
    (vel (positiveNormalHalf ε hε))
    (vel (positiveNormalHalf ε hε)) s = -1

positiveNormalHalf_future (ε : ℝ) (hε : 0 < ε)
  {s : ℝ} (hs : s ∈ positiveNormalDomain) :
  (gateSpacetime ε).IsFutureVec
    (positiveNormalHalf ε hε s) (vel (positiveNormalHalf ε hε) s)

positiveNormalHalf_initial_mem (ε : ℝ) (hε : 0 < ε) :
  positiveNormalHalf ε hε 0 ∈ (gateEmbeddedUnitSlice ε).carrier

-- Raw tangent-plane form of actual normality:
positiveNormalHalf_initial_normal (ε : ℝ) (hε : 0 < ε)
  (V : E4)
  (hV : edot (positiveNormalHalf ε hε 0 : E4) V = 0) :
  ((gateSpacetime ε).met (positiveNormalHalf ε hε 0)).g
    (chartAt E4 (positiveNormalHalf ε hε 0) (positiveNormalHalf ε hε 0))
    (vel (positiveNormalHalf ε hε) 0) V = 0
~~~

The independent whole-sphere shape API should be stated **before** choosing any half-geodesic:

~~~lean
-- Proposed: namespace RadialWarp.ControlledTube.
metric_unitSlice_shape_zero {z : E4}
  (hz : radiusSquare z = 1) (V : E4) (hV : edot z V = 0) :
  V + metric.Γ z V z = 0

-- Follow with a coordinate II=0 lemma for actual RestrictedSlice.graph,
-- quantifying j, q, q²=1, u∈SphereChart.D, and all v,w : E3.
-- Its exact target is (N15) after graph_val_germ / surfRead_eq.
~~~

This shape lemma has a short direct proof from existing code. The required source constants are:

~~~lean
ControlledTube.metric_unitSlice_germ
LorentzMetric.Γ_eq_of_firstJet
RadialWarp.Γ_eq
RadialWarp.Gam
RadialWarp.radialU_self
RadialWarp.angularQ_radial
RadialWarp.angularQ_symm
RadialWarp.collarWarp_zero
RadialWarp.collarWarp_deriv_zero
~~~

After computing the initial II and choosing the original literature convention, add only the corresponding explicit mean/expansion dictionary. Do not place II=0 or normality in a witness structure and treat its mere existence as proof.

The actual maximal wrapper should output \(G,D\) and

~~~lean
spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
  positiveNormalDomain ⊆ D ∧
  EqOn (positiveNormalHalf radius radius_pos) G positiveNormalDomain
~~~

along with initial value, velocity, unit and future facts. It can directly apply IsMaximalSpacetimeGeodesic.extend to the actual maxGeo_spec. No final field D=univ belongs in this wrapper.

## 9. Minimal remaining formal obligations and evidence boundary

| ID | Minimal new obligation | Existing mathematics reused |
|---|---|---|
| NH1 | Generalize the existing radial first-jet transfer from angle zero to the fixed \(\phi_+\), or write the short actual Γ proof. | metric_axis_firstJet already quantifies every angle; raw radial affine equation is already proved. |
| NH2 | Prove the stored curve lies in the **anchor component**, using the sphere union argument. | axis_mem_good, gate definitions, exact positive hit, preconnected whole sphere. |
| NH3 | Package the actual OpenMetric carrier curve on \(I=(-1/64,\infty)\), its unit/future/initial-normal statements. | OpenMetric coordinate dictionary, restrictDomain and actual curve-germ identities. |
| NH4 | Prove metric_unitSlice_shape_zero for all actual sphere points and derive (N15) on the actual graph patches. | Entire-inner-collar metric germ, actual Gam, \(a'(0)=0\), sphere-chart derivative facts. |
| NH5 | Bind the actual maximal development if required by an adapter, with \(I\subset D\) and future completeness. | maxGeo_spec and the proved maximal extension/uniqueness theorem. |
| NH6 | Transfer actual Ricci formula/sign to the same halfline and encode the FG/FK/GS original necessary predicates separately. | metric_ricci_all, restriction_ricci, Good, unit velocity; \(a''(0)=4\). |
| NH7 | Independently prove S-ray status if a reduced S-ray statement is compared. | **OPEN**, no conclusion from the present normal construction. |

The ordinary constructions above resolve the apparent geometric difficulty of finding a same-carrier future-complete **normal**, without forcing it through the negative cap or replacing its maximal domain by \(\mathbb R\). All proposed new API and comparison consumers remain NOT_COMPILED until root implements them and obtains actual type/kernel receipts. Existing old kernel receipts certify the reused source statements only, not this new packaging.
