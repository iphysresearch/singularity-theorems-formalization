# G2 actual fast timelike clocks: API and static handoff

2026-11-25 +08. **NOTCOMPILED. Notes-only independent mathematics.**
Root is the only Lean/build/validator operator. This subagent invoked none.
No production, root module, audit, scripts or HEAD mutation; only the listed notes/logs are authored here.
Original ABV COMPLETE is unchanged. This is not a G2, G3 or final V result.

Branch `singularity-lab`, observed HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`.

## Reviewable artifacts

- Full candidate `notes/SG_TIDAL_G2_FAST_TIMELIKE_CLOCKS_20261125.lean.txt`: 294 lines, 37 public declarations plus one private elementary algebra lemma. SHA256 `15477dc61191b911bee403fc18681f5ce2f14cc8c09c39be35982553bb188917`.
- Standalone first target `notes/SG_TIDAL_G2_FAST_TIMELIKE_CLOCKS_CORE_20261125.lean.txt`: 221 lines, 32 public declarations. SHA256 `84fe37c5f1d9b64d0a2cb3cdea1875ee75b7c0f8c2886f8aa4e9dcf2e7ca5486`.
- The core is byte-for-byte the full file prefix before its split marker, followed by `end SingularityLab.Geometry.RadialWarp`.
- Compile one candidate at a time; the files intentionally declare the same core names. The core is sufficient to test the uniform bound, global clock, actual first derivatives, smoothness and anchor.
- `logs/tidal_g2_fast_timelike_clocks_snapshot_20261125.json` records the dependency SHA map and exact API locations. `logs/tidal_g2_fast_timelike_clocks_readback_20261125.json` records hashes of all authored files and verifies unchanged source hashes.

## Explicit contract and mathematical content

`a : ℝ → ℝ`, `ha : ContDiff ℝ (⊤ : ℕ∞) a`,
`hlower : ∀ t : ℝ, 1 ≤ a t`, `hupper : ∀ t : ℝ, a t ≤ Real.sqrt 2`,
`p : ℝ`. The requested actual positive momentum family uses `hp0 : 0 < p`;
`timelikeAngleSpeed_pos` requires that precise real inequality.
The clock and derivative identities also hold for all real p and therefore do not need an artificial positivity input.
All continuity, denominator nonvanishing, C∞ regularity and the uniform positive density bound are proved in the candidate, rather than passed as unproved controls.

Write `D(t) = sqrt(a(t)^2+p^2)`. Since `a(t)>0`, `D(t)>0`.
From `a(t)^2≤2`, `D(t)≤sqrt(p^2+2)`; from `a(t)≥1`,
`D(t)≤sqrt(p^2+2)*a(t)`. Therefore

`ν_p(t)=a(t)/D(t) ≥ 1/sqrt(p^2+2)>0`,

and `C=sqrt(p^2+2)` satisfies the exact generic clock input `1≤C*ν_p(t)` on all ℝ.
No asymptotic assumption, compact-support assumption or external surjectivity hypothesis enters.

Definitions:

| Mathematical object | Candidate API |
|---|---|
| `ν_p(t)=a(t)/sqrt(a(t)^2+p^2)` | `timelikeClockDensity a p` |
| `Ψ_p(t)=∫₀ᵗν_p(u)du`, a genuine `ℝ ≃ₜ ℝ` | `timelikeAffineClock a p ha hlower hupper` |
| `τ_p=Ψ_p.symm` | `timelikeTime a p ha hlower hupper` |
| `τ'_p(s)=D(τ_p(s))/a(τ_p(s))` | `timelikeTimeSpeed a p ha hlower hupper s` |
| `b_p(t)=p/[a(t)*sqrt(a(t)^2+p^2)]` | `timelikeAngularDensity a p` |
| `B_p(t)=∫₀ᵗb_p(u)du` | `timelikeAngularClock a p` |
| `φ_p=B_p∘τ_p` | `timelikeAngle a p ha hlower hupper` |
| `φ'_p(s)=p/a(τ_p(s))^2` | `timelikeAngleSpeed a p ha hlower hupper s` |

The core has actual `HasDerivAt` theorems for Ψ, τ, B and φ;
`timelikeAffineClock_contDiff`, `timelikeTime_contDiff`,
`timelikeAngularClock_contDiff`, `timelikeAngle_contDiff` prove the actual functions C∞.
The inverse uses the locally inspected `Homeomorph.contDiff_symm_deriv` API with
forward derivative equal to the already proved positive density.
`timelikeTime_surjective` explicitly records full cosmic range ℝ.
`timelikeAngularClock_zero`, `timelikeAffineClock_zero`, `timelikeTime_zero`,
`timelikeAngle_zero` give the actual anchor at zero.

The extension has no extra hypotheses. For `T=τ_p(s)`, `A=a(T)` and `d=deriv a T`,

- `timelikeTimeSpeed_hasDerivAt`: `τ''=-p^2*d/A^3`.
- `timelikeAngleSpeed_hasDerivAt`: `φ''=-2*(d/A)*τ'*φ'`.
- `timelikeTime_second_hasDerivAt` and `timelikeAngle_second_hasDerivAt` state these for the derivatives of the actual τ and φ functions, using function extensionality and `.deriv` from their first-derivative theorems.

The only nontrivial scalar simplification is isolated in the private lemma
`timelikeSpeedSecond_algebra`; it clears nonzero A,D and rewrites `D^2=A^2+p^2`.
It does not use any ODE, geodesic, causal or geometric conclusion as input.

## Exact reuse boundary and next work

Only the generic definitions/theorems in `BounceWindowCircleClocks` are invoked.
The import through `RadialWarpNullClocks` makes their existing dependencies available;
no BounceWindow metric, curvature, old witness or complete curve certificate is consumed.
The naming and chain-rule style mirror the real null-clock module.
The actual collar specialization is immediate by supplying
`ha := collarWarp_contDiff`, `hlower := fun t => (collarWarp_bounds t).1`,
`hupper := fun t => (collarWarp_bounds t).2`; no new regularity bound is required.

Root may promote the core after the Stage34 freeze ends, compile serially under the fixed harness, then use the full extension after the core is accepted.
No compiler acceptance, actual raw curve, norm/future/geodesic/maximality,
actual Good membership, gate/component statement, actual G/D, finite negative M,
Jacobi result, all-complete quantifier or final G2/G3/V closure is claimed here.
Those remain separate geometric work for `exp τ*(cos φ,sin φ,0,0)` and the actual Γ.

## Exact source API locations

- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:22` — `noncomputable def integralClock`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:24` — `theorem integralClock_hasDerivAt`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:38` — `noncomputable def integralClockHomeo`.
- `SingularityLab/Geometry/BounceWindowCircleClocks.lean:50` — `theorem integralClockHomeo_symm_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpNullClocks.lean:51` — `theorem nullTime_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpNullClocks.lean:73` — `theorem nullTime_warp_hasDerivAt`.
- `SingularityLab/Geometry/RadialWarpCollar.lean:48` — `theorem collarWarp_contDiff`.
- `SingularityLab/Geometry/RadialWarpCollar.lean:50` — `theorem collarWarp_bounds`.
- `SingularityLab/Geometry/RadialWarpControlProfile.lean:18` — `theorem nullAffineClock_contDiff`.
- `.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Sqrt.lean:84` — `theorem HasDerivAt.sqrt`.
- `.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Sqrt.lean:164` — `theorem ContDiff.sqrt`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Operations.lean:970` — `theorem Homeomorph.contDiff_symm_deriv`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean:103` — `theorem contDiff_infty_iff_deriv`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Basic.lean:602` — `theorem HasDerivAt.congr_deriv`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Pow.lean:109` — `theorem HasDerivAt.pow`.
- `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Inv.lean:173` — `theorem HasDerivAt.div`.
- `.lake/packages/mathlib/Mathlib/Algebra/Order/GroupWithZero/Basic.lean:715` — `lemma sq_le_sq₀`.

## Source SHA256 (read-only snapshot)

| Source | SHA256 |
|---|---|
| `SingularityLab/Geometry/BounceWindowCircleClocks.lean` | `45c042f3d97ee03303d72308fb657fa553bb4c00e20062a1b007bb4ca1469d45` |
| `SingularityLab/Geometry/RadialWarpNullClocks.lean` | `a37f44b7d0b145e7ff4a323289b121b0c397564cd51250d3383c810d8feb90f0` |
| `SingularityLab/Geometry/RadialWarpCollar.lean` | `47accab820c60d68383f0c056227d9e3aab9cb59e218e3b12d4ed9b578e8f841` |
| `SingularityLab/Geometry/RadialWarpControlProfile.lean` | `d830c0c0c517ab61adc7fbcc4507846a077c712892b37f0e7c9609cadc2fbe44` |
| `notes/SG_TIDAL_G2_FAST_TIMELIKE_ROUTE_20261125.md` | `ec1487d1aa290587c2293a69fc02c2d4e1a4b3c23ee8c548cd16ed1f9ea97253` |
| `.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Sqrt.lean` | `38c916b763ade8ed7174488bad31aee40735d03877a1bf9e540c1cf0107ec1ab` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Operations.lean` | `3ba61e517d6162ed2fd043f1deb48d80567c2470991d9b3ae99e7be1176eb1c2` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean` | `3033d2b35bcfdad1ab06168dee62c8587215de8fa049caa85e5445c54d4fb98c` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Basic.lean` | `da1d29570f45bd14f5a37aa5b024d46b3076a47f04e9315bf72cd65f6505d55b` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Pow.lean` | `e800a35ad837f14ee41c68f967af9e27222efa06288c6a6c08efc1af50a550c5` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Inv.lean` | `728a55b0c00e62076563a9018c801d6f61ff491ab040b923c7235879060f3477` |
| `.lake/packages/mathlib/Mathlib/Analysis/Calculus/Deriv/Add.lean` | `9208b59d49bcd81d464de04591c4dbd43bf0d244e6a484b1bad8b4c9d26897b8` |
| `.lake/packages/mathlib/Mathlib/Algebra/Order/GroupWithZero/Basic.lean` | `5ae904bb6c2caab184fbeb514e648544f96ad657860f307d43bbc2217ce535cb` |
| `lean-toolchain` | `7bc3447cbd72d5618fae8359a8f2eb94d86b4ad25dde7ce79df2a283247262e3` |
| `lake-manifest.json` | `d9fd5e809a4b2c1511743c712227d2a32486ba3ac0fa782bc2cf44db60c8d16a` |
