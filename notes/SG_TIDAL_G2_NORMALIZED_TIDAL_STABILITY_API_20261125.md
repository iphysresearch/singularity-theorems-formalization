# G2 normalized actual screen-tidal stability and fixed-six-matrix openness

2026-11-25 +08. **NOTCOMPILED. Pure notes mathematics only.**
No Lean, lake, leanchecker or validation command was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler. This API and its uniquely named draft/readback metadata
are the only writes of this subtask.

Candidate: `notes/SG_TIDAL_G2_NORMALIZED_TIDAL_STABILITY_20261125.lean.txt`.
Intended module `SingularityLab.Geometry.RadialWarpNormalizedTidalStability`.
19 proposed public declarations; actual elaborated types and axioms remain unverified.

## Dependencies and actual definitions

First promote/check the sealed normalized clocks, normalized clock stability, normalized identities,
actual full-three timelike frame and actual principal-two tidal formula candidates. Existing compiled
`RadialWarpControlledNullConjugate` supplies the actual null finite-matrix dictionary and the original
`RadialWarpTargetMatrixCertificate` supplies the strictly negative half-unit margin.

The explicit real data are the same actual `C∞` warp a, its proved bounds `1≤a≤sqrt2`, and the actual
`C∞` entries of the two profiles Q,L. No genericity, completeness, Jacobi, focal point, matrix
convergence or negative direction appears as a field. The homogeneity lemma requires no geometric
assumptions. The elementary null-formula lemma only needs the actual positive warp bound.

For each real q and s put τ=τ_q(s), A=a(τ),

`αbar(q,s)=sqrt(1+A²q²)/[sqrt2 A sqrt(1+q²)]`,
`βbar(q,s)=1/[sqrt2 sqrt(1+q²) A²]`.

The draft defines

`Kbar(q,s)=circleScreenTidalFormula(a,Q,L,τ,αbar,βbar)`.

Entry i,j is explicitly

`[(1+a'(τ)²) βbar² − (a''(τ)/A) αbar²] δij`
`+ 1/2 [(Qij(τ)+Qji(τ)) ((αbar+A βbar)/sqrt2)²`
`       +(Lij(τ)+Lji(τ)) ((αbar−A βbar)/sqrt2)²]`.

There is **no angle variable** in this formula. Every profile and derivative is evaluated at the
actual inverse τ_q, rather than at an independent clock or a presumed limit curve.

## Continuity and uniformity are derived

The direct joint density formula is continuous on all real (q,t); its denominator radicand is ≥1.
The previously derived all-q bound `1≤ν_q≤2` gives true dominated convergence, hence for fixed signed t
`q↦F_q(t)` is continuous. The majorant is the explicit constant 2 on a finite interval, with actual
measurability and interval integrability established.

Joint inverse continuity uses the true homeomorphism inverse and the proved actual 1-Lipschitz bound:
for t0=τ_q0(s0),

`|τ_q(s)−t0| ≤ |s−F_q(t0)| → 0` as `(q,s)→(q0,s0)`.

This proves joint continuity on all ℝ² and includes q=0. Separately the draft exposes the actual
quantitative bound on any fixed interval [A,B]:

`|τ_q(s)−τ_0(s)|≤q² max(|A|,|B|)`.

The smoothness of a supplies continuous a',a''; all profile entries are continuous; the actual
positive warp bound proves every denominator nonzero. Thus the entry formula gives actual joint
continuity of Kbar. On `[-1,1]×[A,B]`, Heine–Cantor and the compact-product uniform-convergence theorem
prove `Kbar(q,·)→Kbar(0,·)` uniformly on the fixed window. No uniform-convergence hypothesis is supplied.

## Original finite integral matrix, fixed tests and concrete negative margin

`tidalSixMatrix` is the existing six-by-six matrix of actual bilinear interval integrals. The draft
proves every entry is continuous in q by a general helper for a jointly continuous integrand on a
fixed compact interval, using `continuous_parametric_integral_of_continuous` and the actual
Icc/Ioc/interval-integral dictionaries. Reversed orientation is also handled. In particular the
constant coefficient vector c gives a continuous real quadratic expression `cᵀM(q)c`.

A generic openness theorem takes the explicit scalar premise `cᵀM(0)c<−1/2` and derives a δ>0 such
that **every** `0<q<δ` has `cᵀM(q)c<−1/4`. That ordinary theorem premise is subsequently proved in the
concrete instance; it is not used as a witness field or a new unproved control.

For the concrete same profiles, the preset values remain exactly

- interval `[9,pulseLength+11]`, `pulseLength=200π`;
- cutoff `tidalUnitRampCutoff pulseLength`;
- frequency `2*(pulseLength+2)`;
- coefficients `rotatingSixCoefficients`.

They are fixed independently of q, Jacobi solutions, conjugate points and the openness proof.
The q=0 entry formula is proved equal to the actual canonical null tidal matrix on the same Tube
spacetime. Its actual finite matrix equals the existing target matrix. The already proved actual
`targetTrial_index_margin<−1/2`, via the actual six-test quadratic identity and the existing exact
trial/derivative dictionaries, proves the concrete q=0 premise. Therefore the concrete δ exists;
q=δ/2 gives an actual positive scalar parameter with this same negative test.

## Actual timelike dictionary

For q>0, p=q⁻¹ and α(q)=q/[sqrt2 sqrt(1+q²)], the draft proves

`Kbar(q,s)=α(q)² * principalTwo(K_actual_unit_p(α(q)s))`.

Here the right side is explicitly the first two entries of the actual full 3×3 `S.toC2.tidalA`
for `Tube.completeTimelikeCircle` and `timelikeCircleFrame`. It uses the proposed actual mixed
Riemann/tidal dictionary, the whole-function actual clock identity and the actual velocity
identities, followed by directly proved quadratic homogeneity. It is not a freely defined K or a
hypothesis that a two-dimensional screen is invariant under Riemann.

Subsequent consumers must use the existing positive affine finite-matrix identity to transfer this
negative normalized matrix to the actual unit-p interval `[9α,α(pulseLength+11)]`, then use the actual
2-into-3 criterion. This draft does not claim that transfer/criterion or its Good-restriction
consumer has been compiled.

## Precise remaining obligations

All statements in this draft, and the prerequisite normalized/frame/tidal drafts, need Lean
elaboration and root-only public-type/axiom receipts. Elementary tactic/elaboration issues may remain.
The normalized actual K dictionary is stated for Tube; its equality to the same Good restricted
curve/full frame needs the actual restriction dictionaries. Gates and connected component are still
unconstructed, and ALL prescribed complete causal lines satisfying N is still OPEN. No final G2
witness, endpoint consumer, new total N theorem or final isolated clean/fresh validation is claimed.

## Referenced primary Mathlib APIs

- `intervalIntegral.continuous_of_dominated_interval` in `MeasureTheory/Integral/DominatedConvergence.lean`.
- `continuous_parametric_integral_of_continuous` in `MeasureTheory/Integral/Bochner/Set.lean`.
- `integral_Icc_eq_integral_Ioc`, `intervalIntegral.integral_of_le`, `integral_of_ge`.
- `squeeze_zero_norm` and actual homeomorphism inverse identities.
- `IsCompact.uniformContinuousOn_of_continuous`, `UniformContinuousOn.tendstoUniformlyOn`.

No reference is a replacement for an actual compiler receipt; readback metadata binds the source
hashes and expressly records NOTCOMPILED.
