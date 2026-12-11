# Stage48 — same-G2 normal geometry and broad S-ray length

2026-11-26. **Scoped mathematical/root/type/value/axiom/lexical checks PASS; not the new final V.** The original ABV/G123 and D1/D3 receipts remain historical evidence. D2 as a whole and the new final V remain OPEN. Source baseline before this local checkpoint: `818b90afc0656d41555fee6b71c07c9ec78e4be7`, branch `singularity-lab`.

The ten new production modules total 2215 lines and export 137 explicit public declarations. All are reached from `SingularityLab` through the three appended imports `RadialWarpACNormalSray`, `RadialWarpACClosedInterval`, and `RadialWarpPWLengthDictionary`. Actual printed types, every assumption, source/line, standard-axiom subset and source hashes are in `logs/tidal_normal_stage48_actual_inventory_20261126.json`, SHA `9890e282d7af7fed2f29ca3fe1df56504ca6dac3813d9420172f7af92254ff31`. The type list includes definitions and general analytic helpers as well as geometric theorems; it is not a count of 137 singularity theorems.

## Proved geometry and exact scale

`unitSliceNormal_slice_unit`, `unitSliceNormal_slice_normal`, and `unitSliceNormal_slice_shape_zero` compute the ACTUAL unit future timelike radial normal on the whole embedded unit S3. The actual graph second fundamental form and expansion are zero in every actual sphere graph, via `unitSliceNormal_gate_actualSecondFF_zero` and `unitSliceNormal_gate_expansion_zero`. The historical algebraic function name `nullSecondFF` has no null hypothesis; this timelike normal is never inserted into an `IsNullNormalSurfaceAt` premise.

`positiveNormalHalf_geodesic`, `_unit`, `_future`, `_initial_normal_chart`, `_ricci`, `_ricci_zero`, and `_ricci_neg` use the same Gate, same whole S3 and actual affine parameter s: g(G',G')=-1 and Ric(G',G')(0)=-12. The stored curve agrees with the raw exponential normal only on `positiveNormalDomain = Ioi (-normalEta)`, with normalEta=1/64. Statements about Ricci or geodesicity never use the off-domain clamped storage as a physical extension. Maximal extension is obtained by the existing actual geodesic engine; D is kept and is not set equal to R.

The global control calculation `normalRay_controls_dominance`, `normalRay_cutoff_individual_abs_bound` and `normalRay_actual_metric_clock_bound` proves the actual estimate g(V,V)≥-(dCT(V))² throughout the actual domain. The absolute bound controls the TWO perturbation amplitudes individually, rather than only their potentially cancelling sum. These are proved facts for the fixed metric, not added control fields.

## Actual length and the same maximal G/D

`normalRay_gate_causal_length_bound`, `positiveNormalHalf_S_distance`, and `positiveNormalHalf_actual_maximal_S_ray` prove the PW-C1 competitor assertion in the whole ambient Gate, from ANY point of the same whole S3. The actual normal realizes distance s and has actual proper time s. `coordinate_causLen_iff`, `coordinate_lengthSet_eq`, and `coordinate_distance_eq` identify the original full fixed-length relation and its supremum with the literal coordinate class; they do not infer length from an endpoint relation alone.

For the broader coordinate classes, `ACChartBridge.comp_lipschitzOn_image` proves AC postcomposition from the epsilon-delta definition; compactness and actual C1 image regularity then prove CT∘z AC. Four scalar AC coordinates supply the actual E4 derivative almost everywhere. `rawAC_length_le_cosmicTime` proves measurability, integrability, the true future sign, the speed estimate and AC FTC. It assumes exactly a≤b, actual AC on [a,b], same-Gate image, and an almost-everywhere actual future-causal-or-zero derivative. Zero-speed portions and one-sided endpoint regularity are allowed. The locally Lipschitz corollary derives genuine AC. The intrinsic Icc versions use the actual clamped extension and prove outside-storage independence of AC, a.e. derivative and length.

`positiveNormalHalf_AC_S_distance` and `positiveNormalHalf_locLip_S_distance` prove the full nonempty bounded supremum equals s, with attainment by the actual smooth exponential normal. `positiveNormalHalf_same_extension_AC_locLip_distance` directly consumes the SAME G,D,hsub,heq already returned upstream, adds both broad distance equalities and no future carrier endpoint, and does not choose another extension. `noFutureCarrierEndpoint_of_futureClock` works on the ordered subtype D, using its proved future cofinality and CT(Gt)=t; no past endpoint conclusion is added.

The root-only consumer `audit/NormalRayCheck.lean` has 137 actual type/axiom queries and seven actual consumers, including `SingularityLabAudit.NormalRay.actualMaximalBroadRay`, which retains the chosen maximal G/D and its actual proper time while appending the broad distance/no-end result. Permitted axioms in every queried declaration and that consumer are a subset of {propext, Classical.choice, Quot.sound}.

## Exact commands and receipts

All commands ran under `bash scripts/sg_scoped_verify.sh TAG ...`, on the project lock with exclusive logs, pre/post manifests and external integrity checks. Accepted whole-command receipts (all real rc=0 and external PASS):

- `tidal_normal_root_r1`: `lake build SingularityLab`.
- `tidal_normal_consumer_r2`: `lake env lean -DautoImplicit=false audit/NormalRayCheck.lean`.
- `tidal_normal_dependencies_r1`: `lake env lean -DautoImplicit=false audit/NormalRayDependencies.lean`.
- `tidal_normal_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/NormalRayCheck.lean audit/NormalRayDependencies.lean` (806 files, zero findings).

The dependency audit visits actual declaring modules, including private/off-prefix constants, and checks six TYPE+VALUE closures and nine direct proof VALUE edges. All retain the actual Gate; none reaches the obsolete false/provider/Cauchy core or a plane-wave spacetime constructor. This reuses the accepted classifier and does not claim to rerun the old audit's distinct regression fixtures. The current root build is incremental; it is not the new cold/fresh V.

Development runs and their failures remain immutable: shape r1, future r1/r2, S-ray r1/r2/r3; normal followups r1 (AC notation/implicit parameter), AC geometry r1 (two leaf modules Built, whole command failed on S-ray consumer syntax), AC S-ray r2 PASS, and normal consumer r1 (incorrect smooth-Ricci API and E3 namespace in the audit only). No failed parent run is relabeled PASS. Fixes preserve the original assertions and the production heartbeat limit.

## Independent review and exact comparison boundary

The independent eight-counterexample-attempt ordinary review of NormalShape/FutureNormal/S-ray is `notes/SG_TIDAL_D2_NORMAL_SRAY_INDEPENDENT_REVIEW_20261126.md`, SHA `bbd8c2c61c77bbdbc0c0f81c0be6e8c98e52f3276d89e241705595bfb7d17836`. The R2 no-end and R3 broad-length followups have the new independent 19-item review `logs/tidal_d2_ac_length_independent_review_20261126.md`, SHA `fc4759ce747e96285238a0da0e9f48c7e54d8ea0f5711f96e8da50ffc7694294`. No substantive ordinary mathematical defect remained; the latter review correctly distinguishes individual Built leaves from a failed parent run. Both are project AI reviews by a different author, not external human peer review. Root's actual kernel/type/value checks are the separate receipts above.

The production results cover regular PW-C1, AC and locally Lipschitz competitors with their actual integral length. A convention allowing arbitrary continuous unparameterized causal traces still needs its reparameterization/length-invariance dictionary; this receipt does not silently assert that dictionary. No D(S), noncompact Cauchy or global hyperbolicity premise is added to the HP main theorem. GS/FG/FK literal signed-integral/initial-contraction/QEI consumers and the standard-Cauchy necessary-input failure are subsequent D2 work. The KR four-module calculations and Cauchy candidates in the working tree are not certified by this normal-block receipt.

The remaining goal chain is: finish every frozen D2 comparison row and its same-object consumers; retain the completed D1/D3 evidence; then bind a new final source commit and run the newly isolated cold root build, full transitive `leanchecker --fresh SingularityLab`, all consumers and audits. The SG total goal remains ACTIVE.
