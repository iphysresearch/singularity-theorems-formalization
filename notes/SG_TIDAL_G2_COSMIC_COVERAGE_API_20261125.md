# G2 all-complete causal cosmic-clock coverage — NOT COMPILED

2026-11-25. Pure notes-only bounded candidates. **No Lean/lake/build/validator command** was run; no production/root/audit/scripts/HEAD change was made. These files are not imported and do not have validation receipts. All new declarations below remain NOT COMPILED. Original ABV remains complete; this does not close the final G2 ALL-line matrix condition.

- `SG_TIDAL_G2_COSMIC_COVERAGE_REAL_20261125.lean.txt`: **193 lines / 9 public candidates** (8 theorems and 1 definition), suggested `Analysis/PositiveClockQuadratic.lean`.
- `SG_TIDAL_G2_COSMIC_COVERAGE_ANNULUS_20261125.lean.txt`: **241 lines / 29 public candidates** (24 theorems and 5 definitions), suggested `Geometry/RadialWarpCosmicAnnulus.lean`.
- `SG_TIDAL_G2_COSMIC_COVERAGE_GEODESIC_20261125.lean.txt`: **123 lines / 9 public candidates** (8 theorems and 1 definition), suggested `Geometry/RadialWarpCosmicCoverage.lean`.

Total: 557 lines / 47 syntactic public candidates, not a Lean-certified theorem inventory. The namespaces are `SingularityLab.Analysis.PositiveClockQuadratic` and `SingularityLab.Geometry.RadialWarp.ControlledTube.CosmicCoverage`.

## Actual dt(v)>0: the crucial existing theorem is already available

`Tube.metricField_future_iff` (`RadialWarpTubeMetric.lean:56`) states on the ENTIRE actual punctured parent domain, for actual nonzero causal v:

`metricField z (timeVector z) v < 0 ↔ 0 < radialU z v`.

`radialUForm_eq_fderiv_cosmicTime` identifies this actual radial covector with the actual Frechet differential of cosmicTime. The future-iff proof does **not** infer dt positivity merely from timeVector being timelike. It uses the actual global cutoff estimate `|χ*(quadraticAmplitude Q+quadraticAmplitude L)|≤2/25`, then actual weighted amplitudes `-2<A+B<2`, the true double-null update, and `DoubleNullUpdate.positiveRemainder_pos` / `causal_time_product_neg`. At non-angular points the actual metric agrees on a neighborhood with the bare warp, and the exact radial formula is used. The candidate `futureCausal_radial_pos` directly consumes this existing full-domain theorem on the fixed actual metric.

Thus there is no missing time-covector/spatial-positivity hypothesis in this route. No causality assumption stronger than the actual future nonzero causal cone is added.

## Actual parent compact annulus and normalized cone

The parent coordinate annulus is

`A(l,u)={z | exp(2l)≤radiusSquare z ∧ radiusSquare z≤exp(2u)}`.

It is defined in the full parent E4, NOT as a closed subset of a gated domain. It is closed by actual radiusSquare continuity. The lower exponential bound is positive, so the whole annulus lies in the actual punctured metric domain. The upper bound gives every coordinate square ≤radiusSquare≤exp(2u), and the elementary actual estimate |zi|≤1+zi² gives the **existing Pi/sup norm** bound `||z||≤1+exp(2u)`. Hence the annulus is an actual closed subset of an actual compact closed E4 ball. This proof does not identify the existing norm square with radiusSquare.

`exp_twice_cosmicTime` proves the exact actual identity `exp(2*ct(z))=radiusSquare z` inside the true domain. Therefore a curve point with ct∈[l,u] belongs to this actual parent annulus. No converse or logarithm at the removed origin is used.

The normalized future-direction set is the intersection of `A(l,u) × sphere(0,1)` with the TWO CLOSED inequalities `g(z)(v,v)≤0` and `g(z)(Tz,v)≤0`. Actual metric continuity is applied only on the compact product whose base lies in the true domain. This proves the normalized set compact by relative closedness. Its actual norm-one vectors are nonzero. If g(T,v)=0, the actual Lorentz metric and actual timelike T imply g(v,v)>0, contradicting its causal inequality. Therefore g(T,v)<0. **Only after this closed-cone equality is excluded** does the actual quantitative future-iff theorem prove dt(v)>0.

Actual joint continuity of radialU follows from actual smooth radialUForm and actual continuous evaluation. Compactness plus positivity gives `∃δ>0, δ≤dt(v)` on ALL normalized future directions. This is the proved minimum, not a supplied control. Normalize an arbitrary nonzero future causal v by its actual existing norm, prove both causal/future inequalities by bilinearity, use actual covector linearity and multiply back. The output is

`∀l u, ∃C>0, ∀z∈A(l,u), ∀v, actualFutureCausal(z,v) → ||v||≤C*dt_z(v)`.

Constants depend only on the actual parent metric and l,u, not on the gated V, a selected geodesic, or a chosen Jacobi field. The compact minimum theorem handles an empty annulus without a fake Nonempty witness.

## Actual Hessian, Christoffel bounds and the true second derivative

`cosmicHessian z := fderiv ℝ radialUForm z`. A whole actual neighborhood equality `radialUForm =ᶠ[nhds z] fderiv ℝ cosmicTime` is FIRST proved from the actual punctured-domain openness and existing pointwise differential identity; only then is it differentiated. Thus `cosmicHessian_eq_second_fderiv` proves this is the actual Hessian of ct, rather than a separately declared tensor.

`cosmicAcceleration z v := cosmicHessian z v v - radialUForm z (metric.Γ z v v)`.

The actual smooth covector gives a continuous actual Hessian on the domain; the actual smooth metric gives a continuous ACTUAL Christoffel map (via its proved C² lowering). Each is norm bounded on the ACTUAL compact parent annulus. The coefficient-bound theorem derives a common positive B controlling ||Γ||, ||Hess ct|| and ||dct|| from actual compactness and continuity. It is not a hypothesis of the final coverage theorem.

Actual continuous-linear-map operator norm bounds give

`|cosmicAcceleration(z,v)|≤(||Hess ct||+||dct||*||Γ||)*||v||²`.

Combining with the proved cone speed bound gives an explicitly constructed positive constant C (the draft chooses `(B+B²)*A²+1`) such that

`|cosmicAcceleration(z,v)|≤C*(dt_z(v))²`

for every actual future causal v over the annulus. No pointwise Ricci, global hyperbolicity, Einstein equation or causal-completeness hypothesis enters this bound.

For an ACTUAL metric affine geodesic γ on its ORIGINAL open D, `geodesic_clock_hasDerivAt` proves t'=radialU(γ,γ'). `geodesic_clockSpeed_hasDerivAt` uses actual covector-chain/linear-evaluation rules and the actual equation `γ''=-Γ(γ',γ')` to derive t''=cosmicAcceleration. `geodesic_clock_deriv_eq` identifies the actual scalar derivative. The actual **open-domain germ equality** between deriv(ct∘γ) and clockSpeed is then used before differentiating it, yielding `geodesic_clock_second_hasDerivAt` and `geodesic_clock_second_deriv_eq`. No equality merely at one point is differentiated.

These local statements retain an arbitrary actual D. Arbitrary total chosen curve values outside D are not used.

## Pure real reciprocal/log proof, including genuine finite integrability

On s≥0, let actual t'=v>0, v'=a, and a≥-Cv² with C>0. The draft proves:

1. w=1/v has actual derivative w'=-a/v²≤C, so actual mean-value comparison gives `w(s)≤w(0)+Cs`.
2. All denominators are positive. Multiply by the actual positive v(s) to obtain `v(s)≥1/(w(0)+Cs)`.
3. The prescribed function `logBarrier(d,C,s)=log(d+Cs)/C`, d=w(0)>0, has actual derivative `1/(d+Cs)`. `reciprocal_affine_intervalIntegral` FIRST proves the reciprocal is genuinely `IntervalIntegrable` on [0,s], then invokes actual FTC to prove its finite integral equals `(log(d+Cs)-log d)/C`. No total integral of a nonintegrable function is treated as zero.
4. The actual function t-logBarrier has nonnegative derivative on [0,∞). Actual mean-value monotonicity yields the exact logarithmic lower bound `t(s)≥t(0)+(log(w0+Cs)-log w0)/C`.
5. If t(s)≤M for all s≥0, choose the explicit positive s=`(exp(log w0+C*(M-t0+1))-w0)/C`. The logarithmic lower bound gives t(s)≥M+1, a contradiction. No asymptotic integral or unspecified divergent primitive is assumed.

For a globally defined positive-speed t with the proved annulus bounds, assume a finite upper bound on its future half. Strict positivity of t' gives t(s)≥t(0), so the entire future half lies in a SINGLE parent annulus [t0,M], from which the actual metric supplies C. Apply the above contradiction.

For the past half, define the real reflected clock `tR(s)=-t(-s)`. Its actual first derivative is v(-s)>0 and its actual second derivative is -a(-s). If the old past half is bounded below by M, it lies in [M,t0]; the same actual annulus estimate supplies the reflected lower acceleration bound. The same reciprocal/log proof rules it out. This argument uses the original actual future velocity at negative affine parameters; it does not silently flip a causal-cone inequality without a time-reversal dictionary.

Finally actual continuity and the intermediate value theorem, with values arbitrarily low on s≤0 and high on s≥0, prove **surjectivity onto all cosmic times ℝ**. Actual derivative positivity also proves strict monotonicity, so each actual cosmic slice is hit exactly once.

The pure analysis theorem `clock_surjective_of_annular_acceleration` accepts an annular differential estimate as an intermediate analysis premise. The ACTUAL metric consumers below discharge it using the derived parent compact bounds. It is not a new field of N, H, a spacetime or a final singularity theorem.

## Actual complete-line and proper-domain consumers

`complete_parent_geodesic_clock_cover` assumes only an ACTUAL parent metric geodesic on univ and its ACTUAL nonzero future causal velocity throughout that domain. This is the explicit complete-test-line guard. It returns `StrictMono (ct∘γ) ∧ Surjective (ct∘γ)` using the actual derivatives and the derived annulus constants; there is no external boundedness hypothesis.

`restricted_complete_geodesic_clock_cover V hV hVG` applies to the same actual generic restricted spacetime. It FIRST identifies the whole actual raw coordinate curve and actual preferred-chart velocity (the existing exact subtype dictionary), then lowers its geodesic equation through the proved domain-restriction equivalence to the same parent Γ. Causality/time orientation are the same actual g/timeVector. It invokes the parent coverage theorem. All annulus constants come from the full parent; it never assumes the restricted V is closed or has compact cosmic slices.

`restricted_maximal_clock_cover_of_complete` starts from an ACTUAL maximal G/D, its actual future nonzero causal velocity on D, and the explicit causal-completeness reductio. It DERIVES D=univ by applying that actual completeness predicate to this same G/D, then invokes the complete-line theorem. The displayed result retains the derived D equality alongside actual strict monotonicity/surjectivity. A final G2 hypothesis may not replace this with a preloaded D=ℝ. For N's already-defined complete test lines, the whole-domain guard comes from their actual complete-line predicate, not from a blanket claim about all maximal curves.

## Exact remaining status and integration

No new final mathematical control premise was introduced. The actual dt positivity interface was found, and the actual compactness/continuity/derivative interfaces needed for this route are present. The three sources remain NOT COMPILED; ordinary elaboration issues may concern relative closedness coercions, actual operator-norm expressions, scalar inv/log derivative normal forms, or reducible metric/subtype dictionaries. Root must fix actual compiler errors under new serial run tags, without substituting a supplied speed/acceleration bound.

This block would discharge cosmic-clock coverage only after root compilation/root import/type and axiom consumers/audit/review. It does not prove the subsequent inner-collar endpoint formula, compact initial-state separation, actual finite-window screen-flow dependence, high-p gate-distance control, or ALL-line negative finite-matrix condition. Those G2 steps, the final same-spacetime witness and combined final clean build/fresh kernel validation remain OPEN. No new receipt or goal completion is claimed by these notes.
