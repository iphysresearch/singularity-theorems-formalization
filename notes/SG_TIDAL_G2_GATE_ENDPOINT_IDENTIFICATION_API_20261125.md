# G2 actual complete-line endpoints and canonical initial-state forcing

2026-11-25 +08. **SEALED NOTES CANDIDATE / NOTCOMPILED.**
Source: `SG_TIDAL_G2_GATE_ENDPOINT_IDENTIFICATION_20261125.lean.txt`.
Intended module: `SingularityLab.Geometry.RadialWarpGateEndpointIdentification`.
Namespace: `SingularityLab.Geometry.RadialWarp.GateEndpointIdentification`.
Inventory: **376 lines, 23 public source declarations, 2 private edot helpers**.
This is a syntactic source inventory, not a kernel-certified one. No Lean/lake/compiler/validator
or project scanner was invoked. Only new notes files were written; no production/root/audit/scripts,
HEAD/git, state/HANDOFF/PROGRESS/CROSS_PROJECT_LOG or goal was touched. Root is sole compiler.

Dependencies are the NOTCOMPILED initial-extension **r3** (418/30), O4 endpoints, rigidity and
three cosmic-coverage drafts, plus existing actual RadialWarpGateGeometry and Reparam sources.
Imports retain the intended future production module names; no nonexistent olean was asserted.
The sealed initial-extension r2 and original unsuffixed WIP remain preserved history.

## True actual inner preimage and actual metric connection

For an actual complete future-causal perturbed coordinate geodesic γ define literally

`I=(cosmicTime∘γ)⁻¹(Ioo(-1/8,1/8))`.

The actual cosmic-clock derivative makes ct∘γ continuous, so I is genuinely open. The preceding
actual complete-line coverage theorem supplies strict monotonicity; the real order-connected
preimage theorem then makes I genuinely preconnected. Normalized cosmic zero lies in I. At every
s∈I, an explicit positive product proves cosmicTime(γs)²<1/64.

`actual_geodesic_bare_on_innerTimes` transports the actual geodesic equation at those actual points
through `ControlledTube.metric_inner_collar_Γ_eq`. That preceding equality differentiates the
true ambient neighborhood germ in `RadialWarpControlledSliceRicci.metric_inner_collar_germ`;
it is not inferred by differentiating a pointwise metric equality. The actual domain, first derivative
and second derivative are retained, so γ is an actual bare collarMetric geodesic on this actual I.
No assertion that γ stays in I until a model-predicted crossing time occurs.

## Actual crossing times and uniqueness, with no circular collar premise

For normalized data z=(x,w)∈K, γ(0)=x and γ'(0)=(x+w)/sqrt2, actual cosmic coverage supplies actual
parameters sp,sm with ct(γsp)=h and ct(γsm)=−h, h=1/32. Both actual times lie in I immediately from
h<1/8. The initial-extension r3 candidate constructs an actual complete bare future-causal model β
on ℝ with those identical physical initial data and two actual model crossing parameters bp,bm.

Actual bare geodesic IVP uniqueness `IsGeodesic.eqOn` compares γ|I with β|ℝ. Consequently γsp=βsp
and γsm=βsm. The model's actual future inequality and actual cosmic first derivative give global
strict monotonicity of ct∘β. Therefore sp=bp and sm=bm by clock injectivity. The already constructed
bare model endpoint theorem now yields

`(γsp,γsm)=GateRigidity.endpointPair(z)`.

Only actual sp,sm had to lie in I. No assumption about bp,bm belonging to I is used. The theorem
`normalized_complete_endpoint_pair_at` proves the identity for every chosen actual crossing pair.
The actual compact rigidity theorem then supplies a uniform cap radius forcing these actual
normalized data into any actual open canonical neighborhood W.

## Normalization is proved for every actual complete parent line

The general parent-line theorem has no supplied normalized-state premise. Actual coverage first
finds the actual unique t0 with ct(γt0)=0. Actual exp(2ct)=radiusSquare on the punctured domain proves
radiusSquare(x)=1 for x=γt0. Let V=γ'(t0) and u=radialU(x,V)>0, proved from the actual future-causal
metric theorem. The definitions are literal:

`initialStateAt(x,V)=(x,u⁻¹•V−x)`,
`normalizingScale(x,V)=1/(sqrt2*u)>0`,
`γhat(s)=γ(normalizingScale(x,V)*s+t0)`.

At this actual cosmic-zero point the true ambient metric germ gives equality with the bare metric.
Set A=u⁻¹•V. Actual positive scaling preserves nonzero future causality. The actual edot formulas
then give edot(x,A)=1, edot(x,A−x)=0 and

`g_collar(x)(A,A)=edot(A,A)−2≤0`,
`radiusSquare(A−x)=edot(A,A)−1≤1`.

Thus the literal derived state belongs to K. The actual positive-affine geodesic theorem and its
actual derivative formula give γhat'(0)=(x+w)/sqrt2; actual future causality survives this positive
scaling. Applying the normalized theorem and translating its two actual affine parameters back
proves `complete_endpoint_pair`, and actual clock injectivity gives `complete_endpoint_pair_at`
for any given actual t0,sp,sm. This route neither assumes a unit norm on γhat nor supplies an
endpoint formula as a provider field.

## Actual same restricted spacetime, and actual gate component

`restricted_parent_data` first lowers the actual whole raw coordinate curve through the real
OpenMetric chart and metric-domain-restriction equivalences. Its actual preferred-chart vel is
literally the derivative of that whole raw curve. The actual restricted cone is the same parent
g/timeVector cone. The generic restricted pair and cap-forcing consumers then apply to this same
actual curve and its literal derived state. No unrelated control spacetime is substituted.

The final `gate_complete_line_initial_state_in_neighborhood` proves the bounded geometric target:

`∀ open W containing (e0,e1), ∃ε>0, ∀ actual complete future-causal G of gateSpacetime(ε),`
`∃actual t0, ct(Gt0)=0 ∧ initialStateAt(Gt0,vel G t0)∈W`.

Here gateSpacetime is the EXISTING actual connected anchor-component spacetime. Cosmic coverage
provides actual sp,sm. Membership of Gsp,Gsm in its literal carrierSet(ε), followed by the proved
carrierSet⊆Gate.domain inclusion, gives the two strict cap inequalities directly: at ct=±h the
non-gate disjunct is false. Hence this final consumer has no endpoint-cap input or normalized-data
input. Its only line assumptions are actual complete geodesicity on ℝ and actual nonzero future
causality on that same line.

The complete-line guard is explicit. This does not assert every original maximal G/D has D=ℝ.
For the separate completeness reductio, the cosmic-coverage draft derives that equality from the
actual causal-completeness predicate. For N's complete test lines it comes from their existing
complete-line predicate. Neither definition is changed here.

## Exact public declaration inventory

1. innerTimes
2. innerTimes_isOpen
3. innerTimes_isPreconnected
4. zero_mem_innerTimes
5. crossing_mem_innerTimes
6. innerTimes_cosmic_square
7. actual_geodesic_bare_on_innerTimes
8. bare_clock_strictMono
9. normalized_complete_endpoint_pair
10. normalized_complete_endpoint_pair_at
11. small_actual_caps_force_normalized_state
12. initialStateAt
13. normalizingScale
14. futureCausal_smul
15. normalizingScale_pos
16. initialStateAt_mem_of_unitSlice
17. complete_endpoint_pair
18. complete_endpoint_pair_at
19. small_actual_caps_force_state_at_zero
20. restricted_parent_data
21. restricted_complete_endpoint_pair_at
22. small_restricted_caps_force_state_at_zero
23. gate_complete_line_initial_state_in_neighborhood

## Exact remaining scope

All imported notes and this source still need root-only actual Lean elaboration, production/root
integration, public-type/axiom consumers, scans and independent acceptance. This seal supplies no
compiler result and no new validation receipt. Ordinary elaboration problems can remain, especially
reducible metric/subtype dictionaries, local nonempty instances, finite Euclidean coordinates and
continuous-linear-map simplification.

The next mathematical obligation is an ACTUAL open canonical initial-state neighborhood W on which
a fixed actual finite-window two-parallel-field/Riemann matrix is strictly negative. It must follow
from actual joint curve/velocity/parallel-field dependence and actual curvature; it cannot be defined
as a supplied negative-M field. Its canonical reference point must be the actual physical normalized
data (e0,e1). Positive-affine transport must then return the proved normalized-window matrix result
to the actual unit timelike full-three-frame and actual null consumers, with actual window coverage.
Only then can the final cap theorem be used with that particular W to prove ALL prescribed lines N.

ALL-line N, the final same-spacetime strict G2 witness and new combined clean/fresh final validation
remain OPEN. The Stage38 formal definition of N is unchanged. No endpoint-formula, uniform-negative-M,
ALL-N, conjugacy, core or finite-endpoint conclusion was installed as a hypothesis/field here.
