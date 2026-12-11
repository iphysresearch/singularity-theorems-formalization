# Stage23 actual forward clock and fixed control profile — draft API

2026-11-25 +08. **NOT COMPILED.** Only actual scalar/matrix functions and proposed proofs are supplied. No Lean/lake/validator/source-scan or agent was run. Production/root/audit/scripts/HEAD/old files are unchanged. HEAD read `7f6986f089de9374ad5af496b939c33d11fb5e15`. Root is the unique validator; G1/G2/G3/new final V retain their OPEN obligations.

Draft `notes/SG_TIDAL_CONTROL_PROFILE_20261125.lean.txt`: 101 lines, SHA256 `637c11384222dc83279ae7c57fee05b765f29b95ff0a3b3697db7c1d46b7858c`. Reference source hashes are bound in the paired snapshot. No type/axiom/kernel receipt is claimed for this notes-only txt.

## Forward-clock path

Actual `RadialWarp.nullClockDensity a t = sqrt(2)*a(t)` and actual `nullAffineClock a ha hlower : ℝ≃ₜℝ` are read from `RadialWarpNullClocks.lean`. Its forward coercion equals the real `BounceWindow.integralClock (nullClockDensity a)`, the integral from 0 to t. The existing source theorem `nullAffineClock_apply` is definitional. The inverse is a separate `nullTime`; no inverse C∞ theorem is used or claimed here.

`BounceWindowCircleClocks.lean:24` gives `integralClock_hasDerivAt (hρ : Continuous ρ) (t : ℝ) : HasDerivAt (integralClock ρ) (ρ t) t`. The proposed forward HasDerivAt uses this actual derivative, with the existing real density continuity. Function extensionality gives actual `deriv (nullAffineClock ...) = nullClockDensity a`. The density is C∞ from `contDiff_const.mul ha`. The exact mathlib API `ContDiff/Deriv.lean:103` is `contDiff_infty_iff_deriv : ContDiff 𝕜 ∞ f ↔ Differentiable 𝕜 f ∧ ContDiff 𝕜 ∞ (deriv f)`; differentiability comes from the actual HasDerivAt at every t. This is the same already-used proof pattern as `TidalBoundedCutoff.lean:68` and `C2SmoothVelocityIntegral.lean:72`, not an assumption of higher regularity of the homeomorphism/inverse.

Inputs remain the existing actual a C∞ and **∀t,1≤a(t)** required to construct that global clock homeomorphism. Nothing weaker is silently substituted. Smoothing the forward integral itself is valid for a C∞ density and needs no inverse or global causal fact.

## Fixed actual control functions

Inside `RadialWarp.ControlProfile`:

- `pulseLength = 200*pi` (fixed actual real constant).
- `r0(s) = 1 / (100*(1+s²)²)`. Explicitly `1+s²>0`, so the actual denominator is strictly positive everywhere and hence nonzero. The proposed C∞ proof divides a constant by the actual smooth polynomial with this explicit nonzero proof, using `ContDiff.div`. The actual bound `100≤100*(1+s²)²` gives **0<r0(s)≤1/100** by cross-multiplication with both denominator signs proved.
- `targetK(s) = rotatingPulseK pulseLength (s-10) - r0(s)•Id₂`. Translation is in the actual **affine variable s**. This fixes the profile before any Jacobi solution and before a metric realization; it does not define a physical curvature field.

The exact existing source APIs are `MatrixODE.rotatingPulseK_contDiff L i j` (`RotatingFinitePulse.lean:105`), `rotatingPulseK_symm L s` (`:103`), and `rotatingPulse_trace_nonpos L s` (`:150`). They have no L-sign premise. Thus composing each pulse entry with s↦s−10 and subtracting the actual smooth r0 multiple proves entry C∞. Transpose of the actual matrix difference and scalar identity gives symmetry. `Matrix.trace_sub`, `trace_smul`, `trace_one` give

`trace(targetK(s)) = trace(rotatingPulseK (200*pi) (s-10)) - 2*r0(s) < 0`.

The strict inequality is from the **proved actual pulse nonpositive trace** plus r0>0; it is not supplied as a field or an unproved strict pulse assertion. The underlying actual pulse trace identity (`RotatingFinitePulse.lean:113`) is `-(2/5)*A² - 2*(A'²+B'²)`, as read in source. No periodic-trace/L¹ identification is used.

The draft also composes each targetK entry with the **actual forward** nullAffineClock and applies the newly proposed clock C∞ theorem. The real scalar

`controlP(a,ha,hlower,t) = -(a(t))² * trace(targetK(nullAffineClock(t)))`

is strictly positive since a≥1 implies a>0 and targetK has strict negative trace. This is exactly the requested forward-clock scaling; it is a scalar control function, not actual Ricci. The proof does not assert that targetK has already been installed as any metric's physical affine-screen tidal matrix.

## Explicit remaining boundary

All functions are concretely defined; no curvature, Jacobi, regularity, positivity or end-point conclusions are fields. The proposed code still needs root's production elaboration check, especially homeomorphism coercion/transparent integral wrapper, Pi-matrix scalar application, and finite matrix trace simplification. There is no sorry or axiom placeholder in the script.

This block intentionally proves no L¹ assertion, trace integral value, negative six-matrix estimate, Q/L star construction, Young bound, Good/component/gates membership, final H/N or G2 witness. Those require subsequent actual same-spacetime proofs and must not be inferred from the current control functions.
