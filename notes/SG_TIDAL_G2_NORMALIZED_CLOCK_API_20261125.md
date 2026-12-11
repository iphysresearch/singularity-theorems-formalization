# G2 q=0 normalized clocks: pure real analysis API and static handoff

2026-11-25 +08. **NOTCOMPILED. Independent notes/logs only.**
No Lean/build/validator was invoked by this agent. Root remains the sole serial compiler/validator operator.
No production/root/audit/scripts/HEAD mutation. Observed HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`.
All earlier sealed clock/geometry/restricted/frame/tidal notes are preserved.

| Intended production module | Notes candidate | Size | SHA256 |
|---|---|---|---|
| `RadialWarpNormalizedClocks` | `notes/SG_TIDAL_G2_NORMALIZED_CLOCKS_20261125.lean.txt` | 204 lines / 19 public + 1 private scalar lemma | `2de4fdb4d2e3066b54d8885b17f58676f64991a17337aec12c37cfa819b0b883` |
| `RadialWarpNormalizedClockStability` | `notes/SG_TIDAL_G2_NORMALIZED_CLOCK_STABILITY_20261125.lean.txt` | 89 lines / 7 public | `bd40fb835b444ea7013f8ddaf24043ba0d53005a8def7d32a95fe940db4f8619` |

The stability candidate imports the first intended module. Root should accept/promote the core before compiling stability. No compiler result is claimed here.
Snapshot `logs/tidal_g2_normalized_clock_snapshot_20261125.json`; final readback `logs/tidal_g2_normalized_clock_readback_20261125.json`.

## Actual density and explicit contract

The explicit real parameters are `a : ℝ → ℝ`, `q : ℝ`,
`ha : ContDiff ℝ (⊤ : ℕ∞) a`, `hlower : ∀t:ℝ,1≤a t`,
`hupper : ∀t:ℝ,a t≤Real.sqrt 2`.
In particular q=0 is included: no positive-q or nonzero-q branch is silently used.

`normalizedClockDensity a q t` is the actual formula

`ν_q(t)=sqrt2*a(t)*sqrt(1+q²)/sqrt(1+a(t)²*q²)`.

This is the requested `sqrt2*sqrt(1+q²)*a/sqrt(1+a²q²)` with only the scalar factors commuted.
`normalizedClockDensity_contDiff ha q` proves C∞ in t for every real q; its denominator is strictly positive for every real q,t because its radicand is at least 1. Joint (q,t) smoothness is not asserted or used by this block.

## Uniform estimates are proved, not supplied

A single private elementary real lemma derives, from `1≤A≤sqrt2`, all of

`1≤ν_q≤2`, `0≤sqrt2*A−ν_q≤q²`.

The public API exposes `normalizedClockDensity_estimates`, `_lower`, `_pos`, `_upper`, `_error` with only the actual warp bounds as hypotheses.

For the proof set `C=sqrt2*A`, `U=sqrt(1+q²)`, `V=sqrt(1+A²q²)`.
The candidate proves

- `1≤U≤V≤A*U` and `V≥1`;
- `C≤2`, `V≤C*U`, hence `1≤C*U/V≤C≤2`;
- the actual rationalization `V−U=(A²−1)*q²/(V+U)`;
- `V*(V+U)≥2` and `C*(A²−1)≤2`;
- therefore `C−C*U/V=C*(A²−1)*q²/[V*(V+U)]≤q²`.

All nonzero denominator proofs precede the field simplifications.
No uniform bound, continuity modulus, support assumption or asymptotic control appears as an unproved input.

## Genuine all-real clocks and actual q=0 identity

`normalizedAffineClock a q ha hlower hupper : ℝ ≃ₜ ℝ` is the actual primitive homeomorphism built only with the pure generic `BounceWindow.integralClockHomeo` API.
Its density lower bound allows exact scale C=1 on all ℝ. `normalizedTime` is its actual inverse.
The core provides the real forward derivative, actual inverse derivative `ν_q(τ_q(s))⁻¹`, C∞ forward/inverse proofs, and both zero-value anchors.
No metric, geodesic, old witness or completeness result from BounceWindow is consumed.

The q=0 compatibility is a whole-function identity, not an asymptotic abbreviation:

- `normalizedClockDensity_zero_parameter`: `ν_0=nullClockDensity` pointwise;
- `normalizedAffineClock_zero_parameter`: actual homeomorphism equality `F_0=nullAffineClock`;
- `normalizedTime_zero_parameter`: actual inverse-function equality `τ_0=nullTime`.

## Actual signed integral and inverse estimates

`normalizedAffineClock_abs_sub_zero_parameter` proves

`|F_q(t)−F_0(t)|≤q²*|t|`, for **all real t**.

It first supplies actual interval integrability from the proved density continuity, rewrites the difference using `intervalIntegral.integral_sub`, then applies `intervalIntegral.norm_integral_le_of_norm_le_const` on the unoriented interval. Thus negative t is covered and no default-zero integral is used.

`normalizedTime_deriv_norm_le_one` combines the genuine inverse derivative with `ν_q≥1` to prove `|τ'_q|≤1`.
`normalizedTime_abs_sub_le` applies the actual mean-value theorem to obtain

`|τ_q(x)−τ_q(y)|≤|x−y|`.

`normalizedTime_abs_le` uses the proved anchor τ_q(0)=0.
`normalizedTime_abs_sub_zero_parameter` then proves

`|τ_q(s)−τ_0(s)|≤q²*|s|`.

The comparison is with the same actual inverse:
`τ_q(F_q(τ_0(s)))=τ_0(s)`. Its 1-Lipschitz bound gives error at most
`|F_0(τ_0(s))−F_q(τ_0(s))|≤q²|τ_0(s)|≤q²|s|`.
The final two `_abs_sub_null` wrappers explicitly replace F_0 and τ_0 by the already actual canonical null clock/inverse.

## Remaining work and evidence boundary

These are complete mathematical proof candidates, **not compiled declarations**.
This block does not prove the positive-q whole-function relation to the unit-p family `p=1/q`, the exact affine normalization factor, actual angular primitives/angles, K continuity, finite negative M persistence, gates/components, ALL N or G2/G3/final V closure.
Those identities and geometric consumers remain subsequent work; no such result is inferred from the clock estimates alone.

## Exact referenced APIs

- `SingularityLab/Geometry/RadialWarpNullClocks.lean:12` — `noncomputable def nullClockDensity`.
- `SingularityLab/Geometry/RadialWarpNullClocks.lean:28` — `noncomputable def nullAffineClock`.
- `SingularityLab/Geometry/RadialWarpNullClocks.lean:33` — `noncomputable def nullTime`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:22` — `noncomputable def integralClock`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:24` — `theorem integralClock_hasDerivAt`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:38` — `noncomputable def integralClockHomeo`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:50` — `theorem integralClockHomeo_symm_hasDerivAt`.
- `.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Sqrt.lean:164` — `theorem ContDiff.sqrt`.
- `.lake/packages/mathlib/Mathlib/Algebra/Order/GroupWithZero/Basic.lean:715` — `lemma sq_le_sq₀`.
- `.lake/packages/mathlib/Mathlib/Algebra/Order/Field/Basic.lean:69` — `theorem one_div_le_one_div_of_le`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean:103` — `theorem contDiff_infty_iff_deriv`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Operations.lean:970` — `theorem Homeomorph.contDiff_symm_deriv`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/MeanValue.lean:729` — `theorem norm_image_sub_le_of_norm_deriv_le`.
- `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean:769` — `theorem norm_integral_le_of_norm_le_const`.
- `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean:791` — `theorem integral_sub`.

## Read-only source SHA256

| Source | SHA256 |
|---|---|
| `SingularityLab/Geometry/RadialWarpNullClocks.lean` | `a37f44b7d0b145e7ff4a323289b121b0c397564cd51250d3383c810d8feb90f0` |
| `SingularityLab/Geometry/BounceWindowCircleClocks.lean` | `45c042f3d97ee03303d72308fb657fa553bb4c00e20062a1b007bb4ca1469d45` |
| `SingularityLab/Geometry/RadialWarpCollar.lean` | `47accab820c60d68383f0c056227d9e3aab9cb59e218e3b12d4ed9b578e8f841` |
| `.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Sqrt.lean` | `38c916b763ade8ed7174488bad31aee40735d03877a1bf9e540c1cf0107ec1ab` |
| `.lake/packages/mathlib/Mathlib/Algebra/Order/GroupWithZero/Basic.lean` | `5ae904bb6c2caab184fbeb514e648544f96ad657860f307d43bbc2217ce535cb` |
| `.lake/packages/mathlib/Mathlib/Algebra/Order/Field/Basic.lean` | `1d6672beae57890d355067ff20de13b715bece8e87e0d088b7e959e773025f57` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean` | `3033d2b35bcfdad1ab06168dee62c8587215de8fa049caa85e5445c54d4fb98c` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Operations.lean` | `3ba61e517d6162ed2fd043f1deb48d80567c2470991d9b3ae99e7be1176eb1c2` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/MeanValue.lean` | `5aff545ba7e780be43b7c856f683bfe41f037f372fdd6e879c5ed76880c9f02b` |
| `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean` | `93908eb0c771ba8edcb47537dfe1a40e98a1545be9d427c1eb9823d44decdcd5` |
| `lean-toolchain` | `7bc3447cbd72d5618fae8359a8f2eb94d86b4ad25dde7ce79df2a283247262e3` |
| `lake-manifest.json` | `d9fd5e809a4b2c1511743c712227d2a32486ba3ac0fa782bc2cf44db60c8d16a` |
