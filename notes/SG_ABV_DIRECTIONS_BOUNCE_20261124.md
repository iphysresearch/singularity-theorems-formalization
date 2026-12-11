# A/B continuation: actual compact normal directions and bounce-window geometry

Status: **A OPEN / B GENERAL_WITNESS_OPEN / V FINAL_OPEN / goal ACTIVE**.
The independent A and B tasks share a source checkpoint only; their mathematical hypotheses
are not combined. The earlier legacy-input refutations and point-fiber proofs are reused.
Starting branch `singularity-lab`, HEAD `a996369a`; pre-existing `.claude/worktrees/sg35-q2a/`
and its development changes are preserved. No AtlasVII or GravityGrail changes.

## A: proved constructions

All names below are under `SingularityLab.Geometry`, and spacetime-dependent results under
`LorentzSpacetimeC2`. The ambient category is the existing finite-dimensional real normed model
E, Hausdorff second-countable smooth charted X, actual time-oriented `LorentzSpacetimeC2 E X`.
No new regularity word, compactness provider, or global causal assumption is introduced.

| File / principal result | Full additional input | Proved output |
|---|---|---|
| `C2SelectedNullNormalization` / `unitFutureNormalFiber_eq_pair` | actual selected different future null normal pair P; finrank E=4 | actual norm-one future null normal fiber is exactly `{unitPlus,unitMinus}`; distinctness, nonempty, compactness; constant-base rescaling preserves negative expansion |
| `C2EmbeddedCarrierShrink` / `exists_closedBall_restriction` | exact carrier chart C; prescribed neighborhood W of its parameter base | r>0, closedBall inside parameterDomain∩W, and openBall image exactly Z∩O for ambient-open O; old failed shrink repaired |
| same / `c2_no_singleton_embedded_surface_chart` | actual spacelike local surface + exact singleton carrier chart | False; the historical singleton control cannot satisfy genuine embedding input |
| `C2EmbeddedTangent` / `exists_contDiff_transition`, `tangent_range_subset` | two regular C² charts of exactly the same carrier, same point; actual derivative injective in source | actual C² parameter transition from a constructed local immersion retraction; actual tangent-range inclusion, hence same normal plane |
| same / `unit_pair_eq_of_same_carrier` | two selected pairs, exact same carrier, same point, finrank=4 | equality of unordered actual normalized pairs; no plus/minus label agreement assumed |
| `C2NullDirectionTransition` / `c2UnitChartTransport_cocycle` | three actual atlas charts containing x | trD transport with explicit target norm renormalization, self/inverse/triple composition laws |
| same / `continuousAt_c2UnitChartTransport`, `c2UnitSphereChartHomeomorph` | actual overlap and nonzero vector | joint continuity in base/vector; actual sphere homeomorphism; no derivative of norm claimed |
| `C2ChartNormalCompatibility` / `c2UnitChartTransport_image_normalFiber` | actual overlap, displayed actual tangent plane | equality of full unit future null normal fibers under actual tangent transport; future orientation uses cone compatibility, not equality of chart time fields |
| `C2EmbeddedChartRead` / `c2ChartNormalFiber_transport_of_same_carrier` | two exact regular immersed charts of Z at same point, possibly different ambient atlas charts | simultaneous actual parameter and ambient chart change preserves full unordered normal fiber |
| `C2DirectionSphereBundle` / `c2DirectionSphereCore` | smooth ambient atlas | actual `FiberBundleCore` with sphere fibers and continuous normalized derivative transitions; genuine total-space topology and local trivializations |
| `C2ChartNullDirections` | actual compact carrier and shrunk selected charts | finite cover by constructed compact local **all-null** direction pieces; this intermediate result alone is not normal-total-space compactness |
| `C2CompactNormalDirections` / `isCompact_c2ChartUnitNormalBundle` | compact parameter K, actual C² read at every K point, image in fixed atlas target | local normal equations cut out a compact subset of the actual all-null direction piece |
| same / `C2EmbeddedFutureTrappedSurface.isCompact_normalDirections` | one actual `C2EmbeddedFutureTrappedSurface S` | **compact intrinsic actual future-null-normal direction subset of the sphere bundle**, by finite images of the proved local compact sets |
| same / `normalDirections_nonempty`, `normalDirection_mk_mem_iff_pair` | same surface; selected exact carrier chart and finrank=4 for pair statement | actual same-carrier nonempty total space; its fiber at each selected point is exactly the two unordered rays |
| same / `normalDirections_image_isCompact` | continuous observable on this actual normal total space | compact image; public Lean consumer of the constructed compactness theorem |

`c2NormalDirectionSet Z` is an actual subset of the continuous normalized tangent sphere bundle.
Its membership uses a regular exact chart of Z and the actual metric, null, normal and future
conditions; `c2NormalDirectionSet_iff_in_patch` proves independence from that chart. Compactness
is proved, not stored. No two globally ordered continuous normal fields are selected. A separate
`FiberBundle Bool` packaging/local two-sheet trivialization has not been supplied.

The time fields are only continuous and mutually future-compatible. They are not one globally
equal vector field, nor proved C¹. The norm on E is only used continuously away from zero.
Chartwise norm normalization describes positive rays; it does **not** choose a chart-independent
global affine scale. Negative local expansions are currently established for constant rescalings
at each selected point, rather than a globally continuous expansion scalar on these rays.

### A: exact next obligations

1. Construct a continuous global positive scale on this actual ray bundle (or an equivalent
   explicitly compatible fixed-scale family). Prove the regularity needed by its normal fields;
   do not assume C¹ of the arbitrary norm or the existing time fields.
2. Define the actual expansion on that scale; prove independence of surface parameters and
   ambient chart, with enough continuity from the C² surface/metric. Then compactness and strict
   negativity must imply a genuine uniform ε>0 and θ≤−ε, and yield the common affine focal bound.
3. Construct SG40's corrected surface-to-ray future timelike family after a focal point, with
   actual source/boundary compatibility and explicit correction estimates. Prove membership in
   actual `C2IFut` and exclusion from `C2EFut`; a focal certificate alone does not prove either.
4. Derive compact horismos/trapped set under the completeness reductio from those exits and
   actual generator coverage/continuity. Do not assume that the original compact trapped surface
   itself is achronal; supply the required achronal trapped-set construction.
5. Complete the HP p.538 causal-core contradiction using chronology, actual maximal-geodesic
   conjugacy and future/past trapped set; then p.544's three branches and finite affine endpoint.
   Original HP hypotheses stay frozen. Noncompact Cauchy surfaces belong only to the separately
   hypothesized Penrose subtheorem, never the HP final type.

## B: one concrete surviving analytic candidate, not a witness

The metric is `g=-dt²+4(1+t²)/(1+|x|²)² dx²` on the two-window open domain U in
`BOUNCE_WINDOW_CANDIDATE.md`. U is analytically connected; formal connectedness and the actual
open-subtype spacetime construction are still required. The constructed `LorentzMetric E4`
already uses U as its domain and the library's actual connection/Riemann/Ricci.

| Module / result | Hypotheses | Status / interpretation |
|---|---|---|
| `BounceWindowAnalytic.metric`, `contDiff_g`, `isLorentzian_g` | explicit formulas | actual smooth 4D metric on U, actual signature and e0 timelikeness proved |
| same / `no_low_momentum_two_window_trace` | scalar differentiable clocks/heights, explicit speed bound and both strict gates | proved analytic exclusion; it does not by itself classify actual geodesics |
| same / `candidateAngle16_crosses_positive_cap` | explicit p=16 integral | proved gate margin for a proposed complete retained circle |
| `BounceWindowConnection.Γ_apply_zero`, `Γ_apply_succ` | point in actual U, arbitrary actual tangent vectors | actual library connection calculated from g/Koszul; no supplied ODE |
| `BounceWindowMomentum.hasDerivAt_time_velocity` and conservation results | actual `metric.IsGeodesic γ I`; actual unit norm (or one-point unit norm where propagated) | actual acceleration, constant nonnegative `(1+t²)(t'²−1)` on actual connected affine domain |
| same / actual complete-clock surjectivity | actual geodesic domain=ℝ, actual unit norm, t'>0 | cosmic time covers all ℝ; neither complete-test existence nor causal completeness is assumed from this implication |
| `BounceWindowHeight.heightDerivative_sq_le_sharp` | explicit actual z,v | actual rational height differential and the sharp round-gradient bound, using spatial Euclidean Cauchy–Schwarz |
| same / `complete_unit_momentumSquared_gt_sixteen` | actual metric geodesic on ℝ, actual norm −1 and positive time velocity everywhere | actual conserved momentum squared is >16; consumes actual domain membership, first integral and height derivative, not a supplied geodesic ODE |

Decisive analytic checks survive: p=16 timelike and null circles avoid the stereographic pole and
pass both windows; all complete unit timelike tests must have p>4; proposed total Ricci average
is ≥(π/2)(p²/√(1+p²)−3)>0 for p≥4; null Ricci is pointwise nonnegative. Timelike longitudinal
tidal curvature is everywhere nonzero; every open nonzero null geodesic restriction contains a
point with t≠0. These analytic calculations are not substitutes for the missing actual tensor,
curve, genericity and integral identities. The candidate is smoothly extendible across excisions;
no curvature blowup or physical maximal-development claim is made.

Still required on this **same** spacetime: actual Ricci equality; actual affine p16 and null
curves and complete-test nonemptiness; connectedness/chronology; all maximal causal genericity;
actual compact trapped sphere; integrability, change of variables and the universal timelike
average estimate; NCC consumer covering every null starting point and both directions; same-line
negative actual Ricci and compensation; public `P07PlusGoalWitness` theorem and finite-endpoint
consumer. Frozen H/Old/New, weight and quantifiers are unchanged. B remains OPEN.

The precise next actual-Ricci calculation is saved in `logs/BounceWindowRicciPlan.md` (OPEN
roadmap): differentiate the three scalar coefficients of the proved connection, transfer that
derivative locally inside U using eventual equality, and expand the actual Ricci trace in the
four coordinate basis vectors. The flat-spatial FLRW Ricci formula cannot substitute for the
round-space curvature term. This roadmap is not a checked curvature result.

## Validation boundary and production entry

Incremental commands use `bash scripts/sg_scoped_verify.sh <new-tag> <command...>` exclusively;
source pre/post SHA and SG08R integrity are recorded per unique run. Clean passing source checks:
`normfiber_source_r2`, `carrier_shrink_source_r2` (later warning-cleaned module),
`embedded_tangent_source_r4`, `null_transition_source_r5`, `chart_null_directions_source_r2`,
`chart_normal_compat_source_r1`, `embedded_chart_read_source_r5`, `sphere_bundle_source_r4`,
`compact_normal_directions_source_r4`, `bounce_window_source_r4`, `bounce_connection_source_r4`,
`bounce_momentum_source_r4`, `bounce_height_source_r2`. Their exact commands and original failed
attempts remain in logs. Module builds through `compact_normal_directions_module_r1`,
`bounce_momentum_module_r1` and `bounce_height_module_r1` pass.
All commands are incremental `lake env lean -DautoImplicit=false <file>` or `lake build <module>`.

Production root integration, current-commit audits, source-bound aggregate receipt and readback
are recorded in the checkpoint closeout after their actual completion. No final isolated clean build or fresh whole
dependency validation is run while A or B is open. Prior fresh results remain historical.

## Production-entry precheck

All 13 new modules are explicitly imported by `SingularityLab.lean`.
`directions_bounce_root_precheck_r1`: `lake build SingularityLab`, rc=0, 9153 jobs.
`directions_audit_precheck_r1`: `lake env lean -DautoImplicit=false audit/C2NormalDirectionsCheck.lean`, rc=0.
`bounce_audit_precheck_r3`: `lake env lean -DautoImplicit=false audit/BounceWindowCheck.lean`, rc=0.
The actual connection control is Γ at z=e0, u=v=e1 with time component 4. Earlier failed audit
attempts are preserved. Passing new source checks have no new warnings; root replay still prints
historical linter warnings from old files. P07PlusSpec SHA remains
`b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`.

Integration semantic review is `logs/directions_bounce_semantic_review.md`; it reports no blocking
mathematical defect in this partial block. The reviewer authored the B proofs and initial sphere
core draft, so this is independent of root integration, not a second-author review of those proofs.
No final independent A/B/V review is claimed. Fresh/isolated final V remains deferred.

## Executable next scale construction (OPEN, not a Lean theorem)

One route that preserves the current hypotheses is to derive a finite continuous partition of
unity ρᵢ on the compact carrier, subordinate to its actual finite atlas cover. The frozen Mathlib
has `PartitionOfUnity.exists_isSubordinate_of_locallyFinite` in
`Mathlib/Topology/PartitionOfUnity.lean`; compact Hausdorff carrier supplies normality, and a finite
cover supplies local finiteness. No partition provider should be added to the final HP premises.

For a vector v read in an actual chart e define
`Hₑ(x,v)=Σᵢ ρᵢ(x) ‖trD e eᵢ x v‖`. Each summand is extended by zero off the support's chart.
Prove continuity there using subordinate closed support, positivity for nonzero v using sum ρ=1,
positive homogeneity, and `Hₑ'(x,trD e e' x v)=Hₑ(x,v)` on actual overlaps. Then `v/Hₑ(x,v)`
gives a globally compatible continuous positive affine scale on rays. This uses no derivative
of the arbitrary norm and no equality/C¹ claim for the original chart time fields.

Actual expansion still needs a separate proof. A candidate fixed-chart expression is the trace
of the normal-contracted covariant Hessian against the inverse induced Gram matrix. Prove its
C⁰ regularity from actual C² chart reads/metric, its parameter/chart invariance (using actual
Levi-Civita covariance), and equality to SG32 `nullExpansion` for orthonormal surface data.
The existing constant-base rescaling and value-based expansion lemma should then tie the global
initial scale to C¹ local normal fields without differentiating H. None of these scale or
expansion steps is counted as completed by the compactness theorem.

## Fixed-source checkpoint closeout (completed, incremental only)

Mathematical source commit: `c80055a6bc1be5c9cc6379b2dcfb1ccd85a1ab16`. All 13 modules are in the production root.
Aggregate: `logs/directions_bounce_checkpoint/receipt.json`; serial driver and every unmodified
scoped run are retained. All **19** committed-source commands return rc=0 and integrity PASS;
all bind exactly the same **664-item** source manifest, SHA256 `9d00362d367116f0272956944c9cd50787edac634f7a576c210c0a0eb406af82`.

- `python3 -I scripts/sg_abv_source_scan.py audit/C2NormalDirectionsCheck.lean audit/BounceWindowCheck.lean`: PASS.
- `lake build SingularityLab`: rc=0, 9153 jobs.
- `lake env lean -DautoImplicit=false audit/C2NormalDirectionsCheck.lean`: rc=0.
- `lake env lean -DautoImplicit=false audit/BounceWindowCheck.lean`: rc=0, including actual Γ control.
- `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean`: rc=0; legacy refutations reused.
- `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean`: rc=0,
  **10987 constants / 8427 public**, only `propext`, `Classical.choice`, `Quot.sound`; local audit PASS.
- `lake env leanchecker SingularityLab.Geometry.<module>` for each of the 13 new modules listed
  in the inventory: all rc=0, **non-fresh**. This is not a fresh whole-dependency replay.

The passing scan covers production and the two new audits; historical negative fixtures and
uncompiled `logs/*Draft.lean` are not production results. Raw failed attempts and raw whitespace
in historical command logs are preserved. Production/audit/docs whitespace checks pass.

A OPEN / B GENERAL_WITNESS_OPEN / V FINAL_OPEN / goal ACTIVE, turn classified PROGRESS.
No `P07PlusGoalWitness`, completed HP theorem, global affine scale, uniform ε or causal exit is
claimed. Final isolated clean/fresh acceptance remains unrun exactly as requested until A+B.
The full nearest-literature comparison for B's actual test families, frozen weights and all
quantifiers also remains open; this candidate gate carries no novelty/priority claim.

Automatic post-validation handoff readback text and document SHA256 are saved in
`logs/directions_bounce_checkpoint/readback_r2.json`.
