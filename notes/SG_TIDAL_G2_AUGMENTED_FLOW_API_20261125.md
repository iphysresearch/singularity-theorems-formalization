# G2 actual augmented ODE and compact-window family — NOT COMPILED

2026-11-25. Pure notes-only bounded candidates. **No Lean/lake/build/validator command** was run; no production/root/audit/scripts/HEAD edits. No new flow-continuity or negative-matrix control field is supplied. These sources are not imported and are NOT COMPILED.

- `SG_TIDAL_G2_AUGMENTED_FLOW_FIELD_20261125.lean.txt`: **130 lines / 15 public candidates**, suggested `Geometry/RadialWarpAugmentedField.lean`.
- `SG_TIDAL_G2_AUGMENTED_FLOW_LOCAL_WINDOW_20261125.lean.txt`: **131 lines / 5 public candidates**, suggested `Geometry/RadialWarpAugmentedLocalWindow.lean`.
- `SG_TIDAL_G2_AUGMENTED_FLOW_CANONICAL_20261125.lean.txt`: **70 lines / 6 public candidates**, suggested `Geometry/RadialWarpAugmentedCanonical.lean`. A private actual-parent Nonempty theorem is not counted as public.

Total 331 lines / 26 syntactic public candidates. All names are under `SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented`. These counts are not a Lean-certified theorem inventory or a new receipt.

## Actual state and field, before any flow hypothesis

`State=(E4×E4)×(E4×E4)` stores the actual raw position z, actual velocity v and two actual fields e0,e1. Its real dimension is sixteen. The actual domain is `(metric.U×univ)×univ`; it is open because the ACTUAL fixed parent metric domain is open. There is no unit norm, nullness, spacelike frame, physical matter, Jacobi, conjugacy or future test-space assumption in this state.

The actual field is

`F((z,v),(e0,e1))=((v,-Γz(v,v)),(-Γz(v,e0),-Γz(v,e1)))`.

Γ is the ACTUAL previously constructed Levi-Civita map of the same controlled full-parent Tube metric. `field_contDiffAt`, `field_contDiffOn` and `field_c1` derive actual smoothness/C¹ from the proved actual Γ smoothness and actual continuous-linear evaluation/product rules. No regularity placeholder is added.

`component_equations` projects an actual `HasDerivAt A (F(A s)) s` by actual continuous linear coordinate maps. `project_geodesic` proves the actual z-projection is a metric affine geodesic on its ORIGINAL open connected interval J, with v the ACTUAL derivative. Only after the actual whole-neighborhood equality `deriv z =ᶠ v` is obtained from the open interval is it differentiated to prove the true geodesic equation. `project_parallel` gives both actual parallel-transport ODEs using that actual velocity. `project_covD_zero` returns actual covariant derivatives zero, with no abstract parallel provider.

Conversely `pack_hasDerivAt` builds an actual F trajectory from an actual metric geodesic and two actual parallel-field equations. The compatibility equations here are intermediate inputs describing already constructed actual fields; they are not a premise of N or a field hiding a global conclusion.

## Proper-domain uniqueness and actual geometric consumers

`solution_eventuallyEq` obtains a real local Lipschitz neighborhood from actual `field_contDiffAt`, then applies Mathlib's exact `ODE_solution_unique_of_eventually`. No Lipschitz hypothesis is supplied externally.

`solution_eqOn` propagates this actual local uniqueness by the same open/closed connected-interval argument used in the existing geodesic uniqueness theorem. It keeps both actual open connected intervals I,J and gives equality only on I∩J. `solution_eq_actual_pack` identifies an augmented solution with an actual geodesic and its two actual parallel-IVP fields on the same common legal interval.

`project_in_actual_maxG` invokes the EXISTING `LorentzMetric.maxG_spec`, obtaining the original projected J as a subset of the actual chosen coordinate maximal geodesic domain, and equality with its actual curve on J. It does not replace that maximal domain by ℝ. This declaration is specifically about the actual coordinate `metric.maxG`; it does not silently rename it to the manifold `S.maxGeo`. For G2's given actual complete test G, the proved subtype/raw geodesic dictionary plus `solution_eq_actual_pack` identifies the family directly with G and its actual global parallel-IVP fields on the window. A literal manifold maxGeo identification, if needed separately, must consume the actual `S.maxGeo_spec` after the existing OpenMetric chart/velocity dictionary; no such additional public theorem is claimed here.

The initial parallel fields are obtained geometrically by existing `S.exists_parallelAlong` on G's actual maximal domain. Existing `OpenMetric.spacetime_parallelAt_iff` gives exactly the coordinate equations used by pack. Thus equality concerns the same actual fields, not arbitrary matrix solutions or merely pointwise substitutes.

## Genuine joint LOCAL C¹ flow: exact existing API

`Analysis.exists_c1_flow` (`Analysis/C1Flow.lean:223`) is an already proved actual finite-dimensional C¹ ODE theorem based on Mathlib Picard–Lindelöf and the actual variational estimates. Applying it to this actual F and its actual open domain produces `exists_local_joint_flow`:

- ε>0 and an actual open initial-data neighborhood V of q0 inside the actual domain;
- actual Φ(t0,z)=z and actual F-ODE/domain membership on the common open time/data box;
- **true joint `ContDiffOn ℝ 1 Φ`** on that box;
- actual uniqueness on every common open connected legal interval.

All of these are OUTPUTS. No flow, flow-continuity, variation or global core field is accepted as an input. The projected actual geodesic/parallel theorems above consume this actual produced flow.

## Common WHOLE window: exact strength of the other existing API

`Analysis.exists_smooth_solution` (`Analysis/FlowSmooth.lean:230`) applies to a genuine reference solution on a compact interval [a,b] containing 0, remaining in an actual open domain with smooth field. Its PUBLIC conclusion gives a common open neighborhood of initial data and actual solutions throughout [a,b], but the derivative equations are on (a,b). It proves for EACH FIXED t∈[a,b] that the initial-data map is C∞ AT THE REFERENCE INITIAL DATUM.

Its public type does **not** assert joint `(t,initial-data)` continuity, continuity into `C([a,b])`, or C∞ at every nearby initial datum. Those are not interchangeable. Neither this worker nor these notes count the fixed-time result as the missing negative-M openness theorem.

The candidate `exists_common_window_family` applies that theorem with a harmless real dummy parameter p, `f(p,q)=F(q)`, and actual `univ×stateDomain`. It constructs V and σ(q,t), initial/domain/actual-ODE properties and the EXACT fixed-time reference-data smoothness just described. No extra control is introduced. It proves V⊆stateDomain from the actual initial-value/domain facts at t=0. It does not advertise an unproved joint conclusion.

## Actual canonical reference and the requested legal window

`canonical_raw_geodesic` lowers the SAME actual complete canonical null curve through the already proved Tube/OpenMetric coordinate equivalence to the actual parent metric equation. `canonical_screen_ode` uses the SAME actual full-null-frame's two parallel fields, its proved smooth/C² dictionary and the actual OpenMetric parallel equation. A private actual point `nullLine 0` proves parent Nonempty before preferred-chart elaboration.

`canonical(s)` packages the actual raw null curve, its ACTUAL derivative and these SAME actual e0/e1. `canonical_mem_domain` and `canonical_hasDerivAt` hold for every actual real s, with no reference/Jacobi/provider input.

`canonical_common_window_family` applies the compact-window theorem with the explicit larger physical affine window `[-1,L+12]`. The requested `[0,L+11]` and the already prescribed matrix window `[9,L+11]` lie strictly inside it. Thus all nearby trajectories really exist, stay in the actual metric domain and solve the actual ODE on an open margin around those tested windows. The canonical member equals the same actual known negative-six-matrix null reference. This is an existence/compatibility result; negative-M openness is still pending.

## Precise next OPEN lemma: joint continuity AT THE REFERENCE AXIS

It suffices first to prove the following from the ACTUAL produced common family, without assuming joint continuity as a control:

`∀t∈[0,L+11], ContinuousAt (fun p:ℝ×State => σ p.2 p.1) (t,canonical 0)`.

The already proved APIs give the following exact route:

1. Fix t0 on that compact window. The public fixed-time smoothness gives true continuity at q0 of `E(q)=σ(q,t0)`.
2. Invoke the genuine local joint C¹ flow at the ACTUAL reference state σ(q0,t0), with actual initial time t0. Continuity of E puts E(q) in its actual initial-data neighborhood for q near q0.
3. Both actual σ(q,·) and that local flow with initial state E(q) solve the same F equation, with the SAME value at t0, on a common open interval contained in the larger legal window. The proved uniqueness gives `σ(q,t)=Φ(t,E(q))` on that overlap.
4. The right side is jointly continuous at (t0,q0), so the actual common family is jointly continuous there. This proves reference-axis continuity rather than imposing it as an input.

This lemma is NOT declared in the companion Lean text and is NOT claimed proved. The exact real-time initial value t0 and the actual common interval must be retained in its proof. One need not first prove joint C¹ for every nearby base point to get the next compact-window result.

## From that lemma to actual negative-M openness — still OPEN

Actual Riemann is continuous on the true parent domain. Its actual contraction with the four components of σ and the preset six trial functions is therefore jointly continuous at every point of the reference vertical compact window, after the above lemma. A genuine finite subcover/tube-neighborhood argument then gives uniform closeness of the ACTUAL integrand to its reference on that compact window for initial data near q0.

For each actual nearby solution, real trajectory continuity and true Riemann continuity prove finite `IntervalIntegrable` of the actual density FIRST. The existing G1 finite-matrix quadratic identity identifies its actual integral with the preset `cᵀMc`. A uniform integral estimate smaller than the already proved strict reference margin preserves negativity in an actual open initial-data neighborhood. None of that is proved or supplied as a field in this bounded draft.

## Normalized timelike warning and remaining G2 chain

A positively rescaled unit timelike curve has normalized norm `-λ²`, which approaches zero at the null reference. It does NOT satisfy the existing unit−1 `IsTimelikeFrameAlong`. This augmented state intentionally needs only two actual parallel fields; it makes no such incorrect unit-frame claim or invariant two-plane assumption.

The initial two spacelike/perpendicular fields must be selected continuously near the reference (actual covector projection and positive Gram normalization), and actual parallel transport preserves their pairings. After moving back to the original ACTUAL unit timelike curve by the proved positive affine dictionary, construct a genuine full three-dimensional normal frame. Then use the already proved two-test-to-full-three-Jacobi criterion. The omitted third normal never needs to vary continuously through the null limit, and the first two need not span a Riemann-invariant plane.

Still OPEN: compile these three sources; prove the reference-axis joint-continuity lemma; finite compact-window integrand/matrix openness; actual initial-screen selection; normalization/positive affine back-transfer; inner-collar endpoint-map compact separation and ALL-complete-line gate implication. No final G2 witness or new final-V receipt is claimed.
