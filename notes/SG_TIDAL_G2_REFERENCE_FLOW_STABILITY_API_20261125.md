# Actual reference flow and original-six stability — NOT COMPILED

2026-11-25. Pure mathematical notes worker. Only new notes artifacts were written. No Lean, lake, build, validator, production/root/audit/scripts/HEAD/git/goal operation was run. This is a candidate implementation for the unique compiler to inspect and compile. It is not a proof receipt or a declaration that G2 is closed.

The companion [Lean text](SG_TIDAL_G2_REFERENCE_FLOW_STABILITY_20261125.lean.txt) has **346 lines / 17 public syntactic candidates** and one private actual-parent Nonempty lemma. Suggested production path: `SingularityLab/Geometry/RadialWarpReferenceFlowStability.lean`. The three preceding augmented draft imports are prospective and remain NOT COMPILED. Candidate counts are not Lean-certified inventories.

## Exact antecedents read

- `notes/SG_TIDAL_G2_AUGMENTED_FLOW_API_20261125.md` and its three sealed FIELD / LOCAL_WINDOW / CANONICAL texts, 331 lines / 26 public candidates, all NOT COMPILED.
- `SingularityLab/Analysis/C1Flow.lean:223`, actual `Analysis.exists_c1_flow`: an actual common open data/time box, joint `ContDiffOn ℝ 1`, true initial values, actual derivative equation, and uniqueness on every legal common open connected interval. The initial time is arbitrary `t₀`.
- `SingularityLab/Analysis/FlowSmooth.lean:230`, actual `Analysis.exists_smooth_solution`: common whole compact-window existence and fixed-time `ContDiffAt` at the reference initial data; no public joint conclusion is substituted for this.
- Actual curvature definition `Geometry/Curvature.lean:52`, actual derivative-of-Christoffel continuity `Geometry/Jacobi.lean:247`, and the exact smooth-to-C2/OpenMetric dictionaries.
- Actual compact finite-cover API `.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean:464`, `IsCompact.eventually_forall_of_forall_eventually`.
- Actual `MatrixODE.tidalSixMatrix_quadratic`, `ControlProfile.targetSixTrial_eq`, `targetSixTrialPrime_eq`, `targetTrial_index_margin`, and `ControlledTube.nullLine_tidalA_eq_target`.

## Reference-axis continuity is derived by actual re-anchoring

`reference_axis_joint_continuous` takes only the intermediate common-window outputs: actual open initial set V, actual ODE/domain facts and fixed-time continuity at q₀. These are supplied by the three earlier modules in the final constructor, never supplied as fields of N or of a final witness.

At an arbitrary legal interior `t₀`, set `E(q)=ψ(q,t₀)`. The fixed-time output proves E is continuous at q₀. Construct the actual local joint C1 flow Φ at the actual reference state `ψ(q₀,t₀)` with actual initial time `t₀`. E sends all sufficiently close q into Φ's actual open data domain. Actual uniqueness applied to `ψ(q,·)` on the actual common interval `(a,b)` gives

`ψ(q,t)=Φ(t,E(q))`

on its actual overlap with `(t₀−ε,t₀+ε)`. The right side is jointly continuous at `(q₀,t₀)`, and the equality holds on an actual neighborhood there. Hence ψ is jointly continuous at that reference-axis point. No joint continuity at every nearby q, whole-window joint C1 assertion, or continuous-map-valued smoothness is presumed.

The canonical legal interval is `(-1,pulseLength+12)`. All of `[0,pulseLength+11]`, including its endpoints, lies inside it. The local re-anchoring therefore has a genuine open ODE margin at every tested time.

## Compact uniform control uses exactly this reference-axis result

`compact_reference_uniform` applies the actual compactness theorem to

`‖f(q,t)−f(q₀,t)‖<δ`.

The difference is jointly continuous at each `(q₀,t₀)` because both f and its reference section are continuous there. Compactness of the tested time set gives one initial-data neighborhood valid for every tested t. This is the finite-subcover/tube argument, not an assumed modulus.

`stateTidal(q)` is the actual tensor contraction

`Kᵢⱼ(q)=metric.g(z)(eᵢ, metric.riem(z)(eⱼ,v,v))`.

It uses the actual parent metric, actual Γ and actual `fderiv Γ` on its actual domain. `stateTidal_continuousAt` proves its continuity by actual continuous-linear evaluation. It does not receive a curvature or K-continuity provider. `actualK ψ q t=stateTidal(ψ(q,t))` therefore inherits reference-axis continuity, and the compact lemma gives uniform actual-state and actual-K closeness on `[9,pulseLength+11]`.

## Integrability precedes the integral comparison

`actualK_continuousOn` derives each individual section's continuity from that section's actual ODE and domain membership on the larger legal window. It does not infer this from data smoothness.

`actual_index_integrable` then proves real `IntervalIntegrable` for each actual nearby density using actual K continuity and the actual continuous trial functions. The existing finite-six quadratic theorem separately proves the required individual matrix-entry integrability from these same sectionwise continuity facts.

`reference_integral_continuousAt` uses integrability before rewriting the integral difference with `intervalIntegral.integral_sub`. The compact uniform density estimate gives

`|∫ρ(q,t)dt−∫ρ(q₀,t)dt| ≤ δ |B−A|`.

Choosing `δ=ε/(|B−A|+1)` proves integral continuity at q₀. This is the density-continuity route allowed by the task; an entrywise `4δ∫‖w‖∞²` estimate is unnecessary. Totalized integrals are not used to manufacture convergence.

## The original six tests and actual reference certificate remain fixed

`presetSixQ` is literally the old quadratic expression with:

- actual `tidalSixMatrix (actualK ψ q)`;
- the preset `tidalUnitRampCutoff pulseLength`;
- endpoints `9` and `pulseLength+11`;
- frequency `2*(pulseLength+2)`;
- the original `rotatingSixCoefficients`.

`presetSixQ_eq_actual_index` uses the actual G1 finite-six identity and the exact old trial/derivative identities. The canonical state tensor is identified with the same actual canonical null tidal matrix by the actual parent/OpenMetric/C2 dictionary; the existing target identity and `targetTrial_index_margin` give `<−1/2` at q₀.

The common family's reference member is known equal to the canonical reference only on the legal window. `canonical_family_reference_margin` uses equality on the tested `uIcc` under the actual integral. It never rewrites the family as globally equal to the reference outside that window.

Continuity of the original sixQ gives an actual open neighborhood with `<−1/4`. The final constructor obtains this neighborhood as an output and intersects it with the original legal data neighborhood.

## No-provider final candidate

`exists_canonical_stable_six_family` has **no arguments**. It starts by invoking actual `canonical_common_window_family` from the preceding draft and outputs an open V containing `canonical 0`, the same legal actual family ψ, the original ODE/domain/initial facts and fixed-time smoothness, and additionally:

1. reference-axis joint continuity on `[0,pulseLength+11]`;
2. uniform actual-state and actual-K closeness to the canonical reference on `[9,pulseLength+11]`;
3. actual individual trial-density integrability on that tested window;
4. continuity at the reference initial datum of the ORIGINAL preset sixQ;
5. the same original sixQ `<−1/4` for every q in the produced open V.

This is a full mathematical candidate for this local stability link, contingent on compilation of it and its three antecedent drafts. No continuity, uniform closeness, negative matrix, or final-negative-neighborhood premise has been smuggled into the final type.

## Remaining work and exact scope

- Root must compile the 331-line antecedent draft and this 346-line text. The principal elaboration points are the C2/OpenMetric definitional tensor dictionary, product/filter coordinates, and interval-integral congr conversions. No check result is claimed here.
- Actual normalized timelike initial position/velocity and a continuous legal selection of the two actual spacelike perpendicular fields must be shown to enter V. Actual parallel IVP and `solution_eq_actual_pack` must identify those prescribed actual geometric objects with this family on the legal window.
- An arbitrary 16-dimensional augmented state is not automatically an orthonormal frame or a normalized timelike state. These pairing conditions are independent geometric work.
- Normalized timelike norm is `−λ²`. Do not construct unit−1 `IsTimelikeFrameAlong` there. Positive affine transfer back to the original actual unit timelike curve and completion to the full third normal remain separate, followed by the already established two-test/full-three criterion. No invariant two-plane is required.
- Inner-collar endpoint separation, the ALL-complete-line gate implication, and the final initial-data entry argument remain independent. ALL prescribed-line N, final strict G2 and final V remain OPEN.

Byte digests and actual notes-only readback are in the adjacent `.sha256` and `...READBACK_20261125.json`. They certify recorded bytes only and are not theorem/compile/validation receipts.
