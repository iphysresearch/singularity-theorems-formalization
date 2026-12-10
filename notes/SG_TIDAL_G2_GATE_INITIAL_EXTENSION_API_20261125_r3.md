# G2 actual normalized initial state: O4 extension and bare model

2026-11-25 +08, r3. **SEALED NOTES CANDIDATE / NOTCOMPILED.**
Source: `SG_TIDAL_G2_GATE_INITIAL_EXTENSION_20261125_r3.lean.txt`.
Intended module: `SingularityLab.Geometry.RadialWarpGateInitialExtension`.
Namespace: `SingularityLab.Geometry.RadialWarp.GateInitialExtension`.
Inventory: **418 lines, 30 public source declarations, 6 private helper theorems**.
This is a syntactic notes inventory, not a kernel-certified inventory.
The original unsuffixed 390-line WIP is preserved verbatim; it had 28 public declarations.
The sealed r2 source/API/SHA are also preserved. r3 explicitly factors c² before substituting
c²=1/2 in hVV, and constructs 0<0 before applying lt_irrefl to prove nonzero velocity.
No Lean/lake/validator/compiler/scanner was invoked, and no production/root/audit/scripts/HEAD,
HANDOFF/PROGRESS/CROSS_PROJECT_LOG or goal state was changed by this worker. Root is sole compiler.

The draft depends on the preceding NOTCOMPILED O4 endpoint and rigidity notes, plus existing
Reparam and Mathlib PiL2 sources. It was read against the actual local source signatures.
This seal records a bounded mathematical draft and its exact bytes; it is not an acceptance receipt.

## Actual normalized state and the correct orthogonal extension

The input is only membership in the literal compact state set already constructed upstream:

`K={(x,w): radiusSquare x=1, edot x w=0, radiusSquare w≤1}`,
`v=stateSpeed(x,w)=sqrt(radiusSquare w)∈[0,1]`.

`coordinates : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] E4` is the actual
`EuclideanSpace.equiv (Fin 4) ℝ`. Its coordinate inner product is proved equal to literal edot.
A Euclidean linear isometry equivalence F is conjugated by these continuous linear equivalences
to an actual `O : E4 ≃L[ℝ] E4`; the draft proves `EdotOrthogonal O` from that equality.
No inner-product instance is installed on E4's existing Pi/sup norm and no Pi-norm isometry is claimed.

For v>0, the normalized vector n=v⁻¹w is proved edot-unit and perpendicular to x. Its Euclidean
preimage and that of x are extended by the actual
`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, using `Fin 4` and `s={0,1}`.
`EuclideanSpace.basisFun.equiv` maps the standard basis to this extension, retaining the specified
0 and 1 indices. At v=0, `radiusSquare w=0` gives w=0, and the actual extension uses only `s={0}`.
Thus `exists_orthogonal_for_state` proves, without a provider field,

`∃O:E4≃L[ℝ]E4, EdotOrthogonal O ∧ Oe0=x ∧ v•Oe1=w`.

The selected O need not depend continuously on the state: the fixed endpointPair itself already
has the separate actual continuous formula proved in the rigidity candidate.

## The actual positive-affine normalization

For 0≤v<1, the draft defines and proves the identities for

`p=v/sqrt(1−v²)`, `c=sqrt(1−v²)/sqrt2>0`,
`c²=(1−v²)/2`, `c sqrt(1+p²)=1/sqrt2`, `cp=v/sqrt2`.

The actual model is `γhat(s)=O(timelikeCircleCoords collarWarp p (cs))`.
Existing actual bare geodesicity is transported using `IsGeodesic.comp_affine` and the preceding
actual O4 connection equivariance. The genuine continuous-linear-map chain rule proves

`γhat(0)=Oe0`, `γhat'(0)=(Oe0+v•Oe1)/sqrt2`.

The zero-time derivative is taken at the explicit inner argument c*0 before simplifying it.
At v=1 the model is the actual rotated complete nullCircleCoords, with its actual zero-time
clock inverse and null velocity computed directly, rather than treating a timelike formula at p=∞.
Both cases have the exact physical initial data `γ(0)=x`, `γ'(0)=(x+w)/sqrt2`.

`normalized_state_pairings` proves the actual bare metric square `(radiusSquare w−1)/2` and actual
initial cosmic speed `radialU=1/sqrt2`. `normalized_state_timelike_square` explicitly rewrites the
metric square as **−c(v)²**, not −1. No unit timelike frame is fabricated on γhat.

## The actual two crossing points are the fixed Φ pair

For v<1, the two actual affine parameters are `Ψp(h)/c` and `Ψp(−h)/c`, with Ψp the existing
actual timelike affine-clock homeomorphism. For v=1, they are `Fnull(h)` and `Fnull(−h)`.
Actual inverse-clock identities give cosmicTime exactly ±h, with h=Gate.height=1/32.
The preceding proved rotated endpoint formulas, together with the actual even-warp signed-primitive
identity in rigidity, identify the pair with the fixed `GateRigidity.endpointPair(x,w)`.
Neither endpoint formula nor a desired endpoint is an assumption or a structure field.

`exists_normalized_bare_model` supplies a complete bare geodesic on ℝ with these data and endpoints.
`timelikeModel_radialU_pos` and `nullModel_radialU_pos` use the actual clock derivatives to prove
strictly positive cosmic speed everywhere. Actual metric compatibility conserves its metric square;
actual `g_radial_left` then proves actual future orientation and nonzero velocity everywhere.
The final `exists_normalized_bare_causal_model` supplies all of this for every z∈K.

## Exact source declaration inventory

1. L2
2. coordinates
3. coordinates_inner
4. coordinates_symm_ev
5. transportIsometry
6. transportIsometry_orthogonal
7. transportIsometry_ev
8. exists_orthogonal_of_edot_pair
9. exists_orthogonal_of_unit_point
10. edot_smul_right
11. exists_orthogonal_for_state
12. momentum
13. affineScale
14. affineScale_pos
15. affineScale_sq
16. normalization_scalars
17. timelikeModel
18. nullModel
19. timelikeModel_geodesic
20. nullModel_geodesic
21. timelikeModel_initial
22. nullModel_initial
23. timelikeModel_endpoints
24. nullModel_endpoints
25. exists_normalized_bare_model
26. normalized_state_pairings
27. normalized_state_timelike_square
28. timelikeModel_radialU_pos
29. nullModel_radialU_pos
30. exists_normalized_bare_causal_model

## Remaining scope

Ordinary Lean elaboration issues can remain until the root's serial compilation. Every preceding
NOTCOMPILED dependency also needs its own actual receipt. This file does not identify an arbitrary
complete geodesic of the perturbed metric with this bare model, does not yet consume metric-germ
uniqueness on the actual preimage of the inner collar, and does not normalize a general actual
restricted line at its cosmic-zero crossing.

The next geometric notes must derive cosmic strict monotonicity/surjectivity from the actual
coverage drafts, use `I=(cosmicTime∘γ)⁻¹((-1/8,1/8))`, prove I actually open/preconnected and contains
zero and the actual ±h crossing parameters, lower the perturbed Γ equation through the true ambient
`RadialWarpControlledSliceRicci.metric_inner_collar_germ`, and apply actual bare geodesic uniqueness
on that I. One must compare the two actual crossing parameters via strict cosmic monotonicity,
not assume the model's predicted crossing parameter stays in I. Only the resulting actual Φ-pair
identity can feed the existing compact small-cap forcing theorem.

Actual finite-window field/Riemann continuity, negative-M openness, all prescribed lines N,
normalization from arbitrary restricted complete lines, the strict same-spacetime G2 witness and
new final validation remain OPEN. N remains at its prior formally frozen Stage38 definition.

Subsequent separate NOTCOMPILED notes `SG_TIDAL_G2_GATE_ENDPOINT_IDENTIFICATION_20261125.lean.txt`
construct arbitrary complete-line normalization, actual inner-preimage uniqueness, actual Φ endpoint
identification and actual restricted-line cap forcing. This file alone remains the bare-model block;
the newer candidate does not retroactively validate this source or its predecessors.
