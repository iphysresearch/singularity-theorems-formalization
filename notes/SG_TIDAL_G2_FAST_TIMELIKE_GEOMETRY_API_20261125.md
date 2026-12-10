# G2 actual fast timelike circle: geometry API and static handoff

2026-11-25 +08. **NOTCOMPILED. Notes/logs only.**
Root alone compiles or runs validators. This subagent invoked no Lean/build/validator and changed no production/root/audit/scripts/HEAD.
Observed HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`. Root may advance it independently.
The earlier clock draft/API/snapshot/readback remain sealed and unchanged.
The production clock dependency below includes root's `Nat.cast_ofNat` fix; its SHA is recorded rather than conflated with the older notes draft.

## Sequential review targets

| Intended production module | Notes candidate | Size | SHA256 |
|---|---|---|---|
| `RadialWarpTimelikeGeodesic` | `notes/SG_TIDAL_G2_FAST_TIMELIKE_GEODESIC_20261125.lean.txt` | 170 lines / 19 public | `e9afb13187502bf3d88fc32859e23c42d43b6ff3539a176e449d3c4379b91932` |
| `RadialWarpTubeTimelikeCircle` | `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt` | 126 lines / 12 public | `8b349f3d7fc84afe7320e302ab46096f47d7efed88cf34fdcb41166729ec16f2` |

The Tube candidate imports the first intended production module, so root must accept/promote the raw module before compiling Tube. No compilation command was executed here.
Source/API snapshot: `logs/tidal_g2_fast_timelike_geometry_snapshot_20261125.json`. Final readback: `logs/tidal_g2_fast_timelike_geometry_readback_20261125.json`.

## Actual raw curve, derivatives and affine equation

All parameters are explicit: `a : ℝ → ℝ`, `ha : ContDiff ℝ (⊤ : ℕ∞) a`,
`hlower : ∀ t : ℝ, 1≤a t`, `hupper : ∀ t : ℝ, a t≤Real.sqrt 2`, `p : ℝ`.
The required positive momentum subfamily is obtained by selecting real p with `hp0 : 0<p`; the geometric identities below are valid for every real p.
No Γ formula, geodesic, unit, future, maximality, completeness or Jacobi conclusion is an input.

Put `τ=timelikeTime ...`, `φ=timelikeAngle ...`, `α=timelikeTimeSpeed ...`, `β=timelikeAngleSpeed ...`, `A=a(τ(s))`, `d=deriv a (τ(s))`.

- `timelikeCircleCoords ... s` is the actual whole function `exp(τ(s)) • ![cos(φ(s)),sin(φ(s)),0,0]`, through the already concrete `nullCirclePoint` helper. Its name imposes no null relation.
- `timelikeCircleMovingTangent` is `exp τ • ![-sin φ,cos φ,0,0]`.
- `timelikeCircleVelocity` is `α•γ+β•T`; `timelikeCircleCoords_hasDerivAt` proves this is the actual derivative, using actual clock derivatives and the existing actual sin/cos Pi derivatives.
- `timelikeCircleTangentVelocity` is `α•T−β•γ`, and `timelikeCircleMovingTangent_hasDerivAt` proves the actual derivative.
- `timelikeCircleAcceleration` is `(α²−(1+A*d)*β²)•γ + (2*(1−d/A)*α*β)•T`.
- `timelikeCircleVelocity_hasDerivAt` proves the acceleration formula from the actual product rule and actual clock second derivatives. It uses `α'=-p²*d/A³`, `β'=-2*(d/A)*α*β`, and `β=p/A²`; the nonzero A is proved from `hlower`.
- `timelikeCircleCoords_deriv`, `timelikeCircleCoords_continuous`, `timelikeCircleCoords_zero`, `timelikeCircleCoords_mem_domain`, `timelikeCircleCoords_cosmicTime` retain the actual whole-function/read/anchor/domain interfaces needed later.

The scalar work is ordinary real-field simplification; the acceleration is explicitly differentiated rather than declared to be a connection or an ODE certificate.

The generic existing theorem `Γ_nullCircleVector` is **for arbitrary real α,β**, before any null relation. Its actual bare Γ is

`((1+A*d)*β²−α²)•γ + (2*(d/A−1)*α*β)•T`.

`timelikeCircleAcceleration_eq_neg_Γ` therefore identifies the actual acceleration with the negative actual constructed Γ. `isGeodesic_timelikeCircleCoords` assembles the real `LorentzMetric.IsGeodesic` on `univ` using both actual derivatives and actual domain membership.
No causal relation is used in that Γ identification. In particular, `angularQ` is the angular projection form, and its value here is `β²`; it is not Euclidean `edot(V,V)/R`.

`timelikeClock_unit_relation` proves `A²*β²−α²=-1` from the actual square-root speed and `sqrt(A²+p²)²=A²+p²`.
`timelikeCircleCoords_norm` applies the actual `nullCircleVector_g` identity to get raw metric norm −1.
`timelikeCircleCoords_future` proves the actual metric pairing with `timeVector` is strictly negative, using actual radial coefficient `α>0`.

## Same actual Tube spacetime

The Tube metric has only its existing smooth Q,L parameters. The metric/spacetime itself is independent of p, so these are a family in one actual parent spacetime.

`metric_timelikeCircle_firstJet` instantiates the already proved `metric_axis_firstJet` at the actual `(τ(s),φ(s))`. Both metric value and first derivative agree with the bare metric at every point of this same raw curve.

- `completeTimelikeCircle` is the actual subtype curve in Tube's own full-domain carrier.
- `completeTimelikeCircle_isSpacetimeGeodesic` applies `LorentzMetric.IsGeodesic.of_firstJet` to the proven bare geodesic and the proven Tube first jet and domain membership.
- `completeTimelikeCircle_vel`, `completeTimelikeCircle_unit`, `completeTimelikeCircle_future`, `completeTimelikeCircle_tCone` identify the actual chart velocity, norm −1, actual future condition and actual timelike cone membership.
- `completeTimelikeCircle_isMaximal` uses this particular curve's proved actual parameter interval `univ`; it does not impose `D=ℝ` on arbitrary maximal geodesics.
- `completeTimelikeCircle_test` concludes the actual `P07PlusSpec.IsCompleteTimelikeLine` for the same Tube spacetime.
- `c2_completeTimelikeCircle_isMaximal` passes this particular actual maximal curve through the existing smooth-to-C² equivalence.

The final theorem `ControlledTube.timelikeCircleCoords_mem_good` directly instantiates the existing actual `axis_mem_good` at the actual time/angle of the collar specialization. It gives whole-image membership in the actual negative-causal-Ricci region of the same concrete metric, without a supplied hImage.
This draft stops before making a new Good subtype curve or proving final gate/component membership. In particular it does not infer membership of a future, smaller gated carrier from parent completeness.

## Open geometric work

No final gates/components, high-p gate approximation, chosen cap radius, finite-window geodesic/parallel-field ODE continuity, actual negative finite M for these timelike curves, all-complete quantifier, G2/G3 completion or final V result is claimed.
The actual Good restriction is a separate short subtype/`restrictDomain_isGeodesic_iff` consumer after this parent API is accepted. Gate membership must still be proved for selected sufficiently large positive real p.

## Exact source API locations

- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:136` — `theorem timelikeTime_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:183` — `theorem timelikeAngle_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:239` — `theorem timelikeTimeSpeed_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:257` — `theorem timelikeAngleSpeed_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpNullCoordinates.lean:13` — `noncomputable def nullCirclePoint`.
- `SingularityLab/Geometry/RadialWarpNullCoordinates.lean:83` — `theorem nullCircleVector_g`.
- `SingularityLab/Geometry/RadialWarpNullCoordinates.lean:60` — `theorem nullCircleVector_radialU`.
- `SingularityLab/Geometry/RadialWarpNullCoordinates.lean:73` — `theorem nullCircleVector_angularQ`.
- `SingularityLab/Geometry/RadialWarpNullKinematics.lean:10` — `theorem nullUnitPoint_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpNullKinematics.lean:20` — `theorem nullUnitTangent_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpNullGeodesic.lean:11` — `theorem Γ_nullCircleVector`.
- `SingularityLab/Geometry/RadialWarpTubeCurvature.lean:18` — `theorem metric_axis_firstJet`.
- `SingularityLab/Geometry/MetricJetAlong.lean:23` — `theorem IsGeodesic.of_firstJet`.
- `SingularityLab/Geometry/RadialWarpTubeSpacetime.lean:30` — `theorem spacetime_geodesic_iff`.
- `SingularityLab/Geometry/RadialWarpTubeTimelike.lean:57` — `theorem completeTimelike_unit`.
- `SingularityLab/Geometry/RadialWarpTubeTimelike.lean:66` — `theorem completeTimelike_future`.
- `SingularityLab/Geometry/RadialWarpControlledGood.lean:21` — `theorem axis_mem_good`.
- `SingularityLab/Geometry/P07PlusSpec.lean:66` — `def IsCompleteTimelikeLine`.

## Read-only source SHA256

| Source | SHA256 |
|---|---|
| `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean` | `21958f6eee2ac320ba4c605b59aa8035e0b2681545689b1b49f9e1a917707cd8` |
| `SingularityLab/Geometry/RadialWarpNullCoordinates.lean` | `2ed2241d2a89900166379cc8ad9dd27f746873846ea1a9f0d01fbc2c0fa7a6ea` |
| `SingularityLab/Geometry/RadialWarpNullKinematics.lean` | `148e4de95dafa758a2275672c6bee09b30bc5e26c68d77cd58b372b724c4267e` |
| `SingularityLab/Geometry/RadialWarpNullGeodesic.lean` | `f5af26de08a3c90b370601fd605d7b2eff67cdbd551de0f692b4df602a43091a` |
| `SingularityLab/Geometry/RadialWarpChronology.lean` | `e34ef04c19854035f99799f3b1de4fe39087ac73702514df1c3737e28356ed6b` |
| `SingularityLab/Geometry/RadialWarpTubeCurvature.lean` | `a20e6a6d68b1c2b4210bd9cfe575315bd8b64a0c4130a966a385e7952f947a7b` |
| `SingularityLab/Geometry/RadialWarpTubeSpacetime.lean` | `f5e167316b35fd26711ef35545195a72a1e784d0f5b70d1c64632e15c3a6d75e` |
| `SingularityLab/Geometry/RadialWarpTubeNull.lean` | `66277c95d5cbd7f1626deed76707e3d357f24e8257bcbfdbcc77c62b9d287422` |
| `SingularityLab/Geometry/RadialWarpTubeTimelike.lean` | `2c48629a64abaf03c0d5fba122597b3e930dc0ec19c97fc3af723f2b19879482` |
| `SingularityLab/Geometry/MetricJetAlong.lean` | `7aff2824342e0f562fcd1262bff2d09f63679e99459461eb4f7c22fffc037f2e` |
| `SingularityLab/Geometry/RadialWarpControlledGood.lean` | `672100f36defa8643ad0a038ea1007ddc6e4fe4776d48e3705a97f162ad3a18b` |
| `SingularityLab/Geometry/RadialWarpControlledSpacetime.lean` | `d2db4e8e880fbc0d958afe2f2f2decaf6cae501f5a208ddfd5d55a1f66cf8945` |
| `SingularityLab/Geometry/P07PlusSpec.lean` | `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e` |
| `lean-toolchain` | `7bc3447cbd72d5618fae8359a8f2eb94d86b4ad25dde7ce79df2a283247262e3` |
| `lake-manifest.json` | `d9fd5e809a4b2c1511743c712227d2a32486ba3ac0fa782bc2cf44db60c8d16a` |
