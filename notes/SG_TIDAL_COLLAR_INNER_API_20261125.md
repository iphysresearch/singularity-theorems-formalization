# Collar inner jets and actual background Ricci — notes-only continuation

2026-11-25 +08. **NOT COMPILED**. No Lean/lake/validator/source scan or subagent; no production/root/audit/scripts/HEAD/old file edits. HEAD read `7f6986f089de9374ad5af496b939c33d11fb5e15`. These proposed scripts are outside the frozen Stage23 seven-module validation scope and **do not borrow its receipts**.

Jets: `notes/SG_TIDAL_COLLAR_INNER_JETS_20261125.lean.txt`, 74 lines, SHA `d92e7421fe107da96da2ef7e4fe93ef85461793b9af972b5602565538232e0e3`. Bound: `notes/SG_TIDAL_COLLAR_INNER_RICCI_BOUND_20261125.lean.txt`, 66 lines, SHA `35b7aaa5bd06e48a51fd671eda8667349630849e4925c60428396870bacdae1c`. The second import `RadialWarpCollarInnerJets` is a proposed future production name for the first; root must choose/replace that module path. All actual references are hashed in the paired snapshot. The drafts make no compiled-declaration claim.

Actual `collarCore(t)=sqrt(1+4t²)` is already defined in `RadialWarpCollarRicci`, together with its positive value and actual first HasDerivAt `4t/core`. The new proposed global core identity core²=1+4t² and division rule give actual second HasDerivAt **4/core³** at every real t; every denominator is nonzero by existing core positivity. It is not guessed from the value at zero.

For any point with **t²<1/16**, the actual open set {s|s²<1/16} is a neighborhood of t, and the already-proved actual `collarWarp_collar` holds throughout it. Thus warp=core is a genuine `EventuallyEq` germ. The first derivative is transferred through `HasDerivAt.congr_of_eventuallyEq`; the second is transferred through the **derivative germ** `he.deriv` before differentiating again. `he.self_of_nhds` identifies the point denominators. This gives actual a'=4t/a and a''=4/a³ at all inner points. No derivative is inferred from point equality alone.

Actual ControlProfile coefficients then satisfy

`aRatio=4/a⁴`, `bRatio=(1+20t²)/a⁴`, `spatialTrace=(6+40t²)/a⁴>0`.

These use actual a(t)²=1+4t² and explicit a(t)>0 when clearing denominators. In particular the bRatio numerator is **1+20t²**, not 1+16t²; the extra 4t² comes from a². No new curvature field/regularity hypothesis is introduced.

The proposed actual bound is at p=`nullCirclePoint t φ`, arbitrary φ and actual V, for the **background collarMetric**. The existing computed `background_axis_ricci_screen` gives Ric=-3A*u²+cs*(e²+z). Actual `screenNorm_eq` and the actual background causal inequality give e²+z≤u². Because actual cs>0, multiplication preserves that inequality, and the exact coefficient is

`-3A+cs=(-6+40t²)/a⁴`.

Hence on the strict inner region, actual Ric≤((-6+40t²)/a⁴)*u². For **t²≤9/256**, the point is strictly inside t²<1/16 and the numerator -6+40t² is strictly negative. For actual nonzero background-causal V, u cannot vanish: otherwise V is perpendicular to actual radial timelike T and actual Lorentz positivity contradicts its causal norm≤0. Thus u²>0 and the displayed bound is itself strictly negative. This covers both time directions and adds no future assumption.

This is a minimal axis statement adequate for a later blend calculation; it does not yet prove perturbed blended Ricci negativity, off-axis negative Ricci, Good/component/gates or final H/N/G2. Those claims require separate actual metric and profile consumers. Parent must first validate these proposed scripts, including quotient-derivative field simplification and the existing wrapper reducibility; all unfinished obligations remain OPEN.
