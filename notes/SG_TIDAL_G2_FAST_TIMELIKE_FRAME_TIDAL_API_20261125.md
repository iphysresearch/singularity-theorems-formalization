# G2 actual unit timelike full3 frame and actual screen principal tidal block

2026-11-25 +08. **NOTCOMPILED. Independent mathematical notes only.**
Root is the sole Lean/build/validator operator. This agent invoked none and changed no production/root/audit/scripts/HEAD.
Observed HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`. Previous sealed notes remain unchanged.

| Intended production module | Notes candidate | Size | SHA256 |
|---|---|---|---|
| `RadialWarpTimelikeFrame` | `notes/SG_TIDAL_G2_FAST_TIMELIKE_FRAME_20261125.lean.txt` | 322 lines / 28 public | `8f2fca48881e99b09c50d23eb7f03fcfc31870e3bf5962542f3ed70020903cbc` |
| `RadialWarpTimelikeScreenTidal` | `notes/SG_TIDAL_G2_FAST_TIMELIKE_SCREEN_TIDAL_20261125.lean.txt` | 125 lines / 7 public | `21473ff980197f7a53109de8cb573db9d3d9bc91c53d6b38558e31d8203e367c` |

The first file imports the actual promoted `RadialWarpTimelikeTube`, using its real production filename.
The second imports the first intended module and must be compiled after it is accepted/promoted.
Snapshot `logs/tidal_g2_fast_timelike_frame_tidal_snapshot_20261125.json`; final readback `logs/tidal_g2_fast_timelike_frame_tidal_readback_20261125.json`.

## Explicit mathematical inputs

`a : ℝ → ℝ`, `ha : ContDiff ℝ (⊤ : ℕ∞) a`, `hlower : ∀t:ℝ,1≤a t`,
`hupper : ∀t:ℝ,a t≤sqrt 2`, real momentum `p : ℝ`, and the already existing smooth actual Tube profiles Q,L.
The conclusions hold for every real p, hence in particular the requested positive real subfamily `hp0 : 0<p`.
No Γ/Riemann/frame/parallel/geodesic/regularity assumption is supplied as a new control.
All geodesic and unit inputs to the final frame constructor are the preceding actual constructed-curve theorems.

## Explicit full3 normal fields

At s write `T=τ_p(s)`, `θ=φ_p(s)`, `A=a(T)`, `d=deriv a T`,
`α=τ'_p(s)`, `β=φ'_p(s)`, `Z=raw γ_p(s)`, `Y=moving tangent`.
The actual clock normalization is `α²−A²β²=1`.

The ordered frame is

`e₀=(exp T/A)•ev 2`,
`e₁=(exp T/A)•ev 3`,
`E∥=(A*β)•Z+(α/A)•Y`.

`timelikeCircleScreen` reuses the actual `nullPointScreen` formula at actual τ; that helper does not impose a null velocity.
`timelikeCircleLongitudinal` is the explicit third field above.
`timelikeCircleFrame : Fin 3 → ℝ → E4` orders the two screens first, then E∥.
`timelikeCircleFrame_first_two` identifies the first two entries at `i.castSucc` for later use of the real 3×3 tidal matrix.

Actual scalar differentiation gives

`e_i'=(1−d/A)*α•e_i`,

`E∥'=α*β*(A−d−1/A)•Z + (A−d)*(β²+α²/A²)•Y`.

The candidate proves these as `HasDerivAt` of the actual whole field functions, using the already proved actual τ/φ one- and two-derivative identities and product/quotient rules. In particular E∥ is not introduced as a parallel field certificate.

The new general `Γ_nullCircleVectors` is derived from the actual constructed `Γ_eq` and angular/radial contractions, for arbitrary α,β,γ,δ:

`Γ(αZ+βY,γZ+δY)=((1+A*d)*β*δ−α*γ)•Z + (d/A−1)*(α*δ+γ*β)•Y`.

`Γ_nullCircleScreen` similarly treats any actual circle velocity. These identities exactly cancel the actual field derivatives.
The Tube first metric jet is then used in `completeTimelikeCircle_parallelAt_iff_coordinates`, which derives the actual parallel-at dictionary through `OpenMetric.spacetime_parallelAt_iff` and `LorentzMetric.Γ_eq_of_firstJet`.

The pairings are proved from the actual metric:

- the two screens are orthonormal and perpendicular to every circle vector;
- `g(γ',E∥)=0`;
- `g(E∥,E∥)=α²−A²β²=1`;
- `g(e_i,E∥)=0`.

`completeTimelikeCircle_timelikeFrame` concludes actual smooth `IsTimelikeFrameAlong` on `univ` for this very same actual Tube curve and the full Fin 3 frame.
`c2_completeTimelikeCircle_timelikeFrame` uses the actual smooth-to-C² bridge; this is the full normal-frame API required by `C2FiniteTimelikeTidalConjugate`.
This candidate does not yet transfer the frame to a restricted Good carrier.

## Actual first-two principal tidal entries

Define

`k_bare(t,α,β)=(1+a'(t)²)*β²−(a''(t)/a(t))*α²`,

`ℓ±=(sqrt 2)⁻¹*(α±a(t)*β)`.

The actual paired screen curvature for the actual Tube metric is

`K_ij = k_bare*δ_ij + (1/2)*[(Q_ij+Q_ji)*ℓ+² + (L_ij+L_ji)*ℓ−²]`, for i,j∈Fin 2.

No symmetry assumption on Q or L is needed; their symmetric parts appear from the actual Hessian.

The derivation is independent of any screen-plane invariance:

1. Actual bare `riem_eq` and the actual angular/radial screen contractions prove `R_bare(e_j,v)v=k_bare•e_j` for every real circle vector `v=αZ+βY`.
2. Actual `quadraticMetric_Rm_vv` is a full four-slot Rm difference formula. Setting its U=e_j,Z=e_i kills all terms carrying coframe values on a screen field, because actual `doubleNullPlus/Minus(e_i)=0`. The remaining Hessian is the actually proved `Q_ji+Q_ij` (and L analog).
3. `quadraticMetric_Rm_screen_cross` packages that mixed **paired** difference for arbitrary v. Its generic receiving metric/germ is explicit; `Tube.metric_screen_circleVector` closes them with the actual constructed Tube metric and the proved actual `metric_axis_germ`.
4. `completeTimelikeCircle_tidalA_first_two` selects entries `i.castSucc,j.castSucc` of the genuine **3×3** `tidalA` of the explicit full3 frame and proves the formula at actual τ,α,β. The C² wrapper is supplied as well.

No new 2-plane Riemann operator is defined, no zero mixed third-direction entries are asserted, and no invariance hypothesis is inferred from the paired formula.
As a mathematical sanity check, at the canonical null values `α=1/(sqrt2*a)`, `β=1/(sqrt2*a²)`, this formula reduces to the already existing canonical null block; this check is not asserted as a newly compiled theorem.

## Remaining work and evidence boundary

Neither file has been compiled here. They are reviewable complete proof candidates, not acceptance receipts.
The canonical null negative finite M → sufficiently large-p timelike negative M continuity argument, normalization/pullback windows, final gates/components, ALL N, actual restricted fullframe transfer and G2/G3/final V remain separate work.
No parallel ODE continuous-dependence result or negative M neighborhood is supplied as an unproved field.

## Exact referenced APIs

- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:239` — `theorem timelikeTimeSpeed_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:257` — `theorem timelikeAngleSpeed_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean:223` — `theorem timelikeTime_warp_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean:113` — `theorem timelikeClock_unit_relation`.
- `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean:65` — `theorem timelikeCircleCoords_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean:75` — `theorem timelikeCircleMovingTangent_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpTimelikeTube.lean:24` — `theorem metric_timelikeCircle_firstJet`.
- `SingularityLab/Geometry/RadialWarpTimelikeTube.lean:45` — `theorem completeTimelikeCircle_isSpacetimeGeodesic`.
- `SingularityLab/Geometry/RadialWarpTimelikeTube.lean:68` — `theorem completeTimelikeCircle_unit`.
- `SingularityLab/Geometry/RadialWarpNullScreenPoint.lean:11` — `noncomputable def nullPointScreen`.
- `SingularityLab/Geometry/RadialWarpNullScreenPoint.lean:40` — `theorem nullPointScreen_g`.
- `SingularityLab/Geometry/RadialWarpNullScreenParallel.lean:41` — `theorem nullScreenField_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpConnection.lean:12` — `noncomputable def Gam`.
- `SingularityLab/Geometry/RadialWarpConnection.lean:31` — `theorem Γ_eq`.
- `SingularityLab/Geometry/RadialWarpCurvature.lean:66` — `theorem riem_eq`.
- `SingularityLab/Geometry/RadialWarpQuadraticRicciAll.lean:32` — `theorem quadraticHessianAt_screen`.
- `SingularityLab/Geometry/RadialWarpQuadraticRicciAll.lean:72` — `theorem quadraticMetric_Rm_vv`.
- `SingularityLab/Geometry/RadialWarpNullCoframeValues.lean:73` — `theorem doubleNullPlus_nullCircleVector`.
- `SingularityLab/Geometry/RadialWarpNullCoframeValues.lean:79` — `theorem doubleNullMinus_nullCircleVector`.
- `SingularityLab/Geometry/RadialWarpNullCoframeValues.lean:98` — `theorem doubleNullPlus_nullPointScreen`.
- `SingularityLab/Geometry/RadialWarpTubeMetric.lean:81` — `theorem metric_axis_germ`.
- `SingularityLab/Geometry/MetricJetComparison.lean:16` — `theorem Γ_eq_of_firstJet`.
- `SingularityLab/Geometry/OpenMetricCoordinates.lean:66` — `theorem spacetime_parallelAt_iff`.
- `SingularityLab/Geometry/AlongFrame.lean:113` — `structure IsTimelikeFrameAlong`.
- `SingularityLab/Geometry/AlongFrame.lean:245` — `noncomputable def tidalA`.
- `SingularityLab/Geometry/C2AlongBridge.lean:57` — `theorem toC2_timelikeFrame_iff`.
- `SingularityLab/Geometry/C2FiniteTimelikeTidalConjugate.lean:68` — `theorem c2_timelike_pair_of_finiteTidalMatrix_neg`.

## Read-only source SHA256

| Source | SHA256 |
|---|---|
| `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean` | `21958f6eee2ac320ba4c605b59aa8035e0b2681545689b1b49f9e1a917707cd8` |
| `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean` | `e5ddae5381b1f599adef7dd9ba25ee53ccf5e6fbffb3ac873312753db56dfe71` |
| `SingularityLab/Geometry/RadialWarpTimelikeTube.lean` | `4022c08e5d44acedc158f755d178e0556512b0ae162b05d032d29834a302fffa` |
| `SingularityLab/Geometry/RadialWarpNullCoordinates.lean` | `2ed2241d2a89900166379cc8ad9dd27f746873846ea1a9f0d01fbc2c0fa7a6ea` |
| `SingularityLab/Geometry/RadialWarpNullScreenPoint.lean` | `fb914dd378dc8955ac61d1fa214d15bdb5fca255ed14e311cb2fed9c6c08f3e0` |
| `SingularityLab/Geometry/RadialWarpNullScreenParallel.lean` | `78eaa42fe32ab327fca3a3402209ec8359edd8dcb82b76326ff2abb5396c4439` |
| `SingularityLab/Geometry/RadialWarpNullFrame.lean` | `26cc70c4607e634994933c4782a2ae564eb062c1bbb59c0d61707be4a21aca94` |
| `SingularityLab/Geometry/RadialWarpConnection.lean` | `ab6d44d35b5a076f01e6b0dd58f5bea8f0a7c52aff101bc1a6770035bd13d392` |
| `SingularityLab/Geometry/RadialWarpCurvature.lean` | `4d20a038b31265c0f5728e6ce13c2d68d5cdd07bea937d01c45499926f3fc392` |
| `SingularityLab/Geometry/RadialWarpQuadraticRicciAll.lean` | `24e047cf10552c7ffa6dd60c95079c5e15a0d13fe13e3d5ab5b05a4d456b0f9e` |
| `SingularityLab/Geometry/RadialWarpQuadraticAmplitude.lean` | `423d624637830cd78a4302c78c958c6813f0c2ef58b087df30a3acec55112e82` |
| `SingularityLab/Geometry/RadialWarpNullCoframeValues.lean` | `b0372da067f5bf7b3a9b2ba778c18a98142c37989625ebc3a165cf1633ce5d6c` |
| `SingularityLab/Geometry/RadialWarpTubeMetric.lean` | `9ff5bc4cf607268833ac0f0c46efce840089f08b8fdaa8aebc538a0ecb77185c` |
| `SingularityLab/Geometry/RadialWarpTubeCurvature.lean` | `a20e6a6d68b1c2b4210bd9cfe575315bd8b64a0c4130a966a385e7952f947a7b` |
| `SingularityLab/Geometry/MetricJetComparison.lean` | `a513cab5ecdd94132a894d466d26b0143c3a4ebdaf4132accc015a4836e6bf71` |
| `SingularityLab/Geometry/OpenMetricCoordinates.lean` | `fdcec89c511a8d06088ea5d04ff1a6956675242b24fabcfc8614f68ba9411718` |
| `SingularityLab/Geometry/AlongFrame.lean` | `9782190a82c45e78d55a827ea37f90f86687aeb9efb2cf64b62cb73fc4859000` |
| `SingularityLab/Geometry/C2AlongBridge.lean` | `bb37fa6d8b3ad947812bfdf92435056adb9dbf00b7bdfafbdf7816afb552fbd2` |
| `SingularityLab/Geometry/C2FiniteTimelikeTidalConjugate.lean` | `4ab2c95850927c31ccf34a49daf72ae0716d2a97081ac0098db113d3f94870b2` |
| `lean-toolchain` | `7bc3447cbd72d5618fae8359a8f2eb94d86b4ad25dde7ce79df2a283247262e3` |
| `lake-manifest.json` | `d9fd5e809a4b2c1511743c712227d2a32486ba3ac0fa782bc2cf44db60c8d16a` |
