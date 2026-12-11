# Stage24 whole ControlledTube slice — actual germ and negative Ricci draft

2026-11-25 +08. **NOT COMPILED.** Proposed code only; no Lean/lake/validator/source scan or subagent was run. Only new notes/logs were written, and production/root/audit/scripts/HEAD/old files were unchanged. HEAD read `12ece7e6639cda0cfaa65b8aa37ea3e288cfc916`. Parent is the unique validator. No stage23 receipt is borrowed for this new script.

Draft `notes/SG_TIDAL_CONTROLLED_SLICE_RICCI_20261125.lean.txt`: 98 lines, SHA `da5714623d9ca4126aa0afa54392bd167f69d551ceeb350ec44a61a225d4a69f`. It imports existing actual production ControlledSpacetime, CollarRicci and MetricJetComparison, and needs no uncompiled inner/convex draft. All referenced actual bytes are bound in the paired snapshot. No compiled theorem/type/axiom receipt is claimed for the draft.

## Actual zero-control algebra and whole-neighborhood germ

The general helper has explicit actual matrix-value hypotheses `Q(cosmicTime z)=0`, `L(cosmicTime z)=0`. It unfolds the actual quadratic amplitude (four actual transverse quadratic terms) to get amplitudes zero. Pointwise scalar evaluation of the actual `Tube.metricField = g + cutoff•doubleCoframePerturbation` then gives metricField=g, independently of raw angular coframe regularity or angular-domain membership. It does not assume an actual connection/curvature conclusion.

For the **fixed actual** `ControlledTube.metric`, the real qControl/lControl definitions are blend(t) times qStar/lStar. At any actual z∈domain with cosmicTime(z)²<1/64, real `cosmicTime_contDiffOn.contDiffAt (isOpen_domain.mem_nhds hz)` gives actual ambient ContinuousAt. The precise mathlib `ContinuousAt.eventually_lt` API applied to its square and the constant gives a true ambient neighborhood on which ct²<1/64. The already-proved actual `ControlProfile.blend_zero` makes Q(ct)=L(ct)=0 throughout that neighborhood, and the helper proves

`ControlledTube.metric.g =ᶠ[𝓝 z] collarMetric.g`.

This is a germ equality of the **whole actual continuous-bilinear-form valued metric fields**, not just metric values or causal norms at one point. It holds at every actual slice point, including the full W=0 circle, without claiming the raw coframe is smooth there. The zero perturbation is proved before taking any derivative.

## Actual 0/1/2 jets and Ricci

For actual `x : OpenMetric.Carrier ControlledTube.metric` with actual radiusSquare(x.val)=1, the real cosmicTime formula gives ct=0. Thus the strict small-clock neighborhood exists at every point of this **same carrier** radius-one set.

Mathlib `Analysis/Calculus/FDeriv/Congr.lean:258` gives `EventuallyEq.fderiv_eq`, and `:261` gives protected `EventuallyEq.fderiv` as a **new derivative germ**, not just point equality. The script takes:

1. h0 = metric germ at x, evaluated at x;
2. h1 = actual `fderiv ℝ metric.g x = fderiv ℝ collarMetric.g x`;
3. hdg = actual full-neighborhood derivative-field equality from hg.fderiv;
4. h2 = actual derivative-of-derivative equality from hdg.fderiv_eq.

It then calls the existing actual `LorentzMetric.ricci_eq_of_secondJet` with **explicit M=collarMetric, N=ControlledTube.metric**, actual membership in both U=domain, and those actual zero/first/second jets. This yields actual Ricci equality at the real coordinate point for arbitrary V,W. It never differentiates a pointwise equality or transfers Ricci from h0 alone. Named metrics also avoid inferring a fictitious receiving metric/provider.

## Same-coordinate old Carrier consumer and full Σ0 negativity

The original proven `collarMetric_ricci_unitSlice_bound` is over `RadialWarp.Carrier`; the new prototype has its own `OpenMetric.Carrier ControlledTube.metric`. The script **explicitly constructs** `xb : RadialWarp.Carrier := ⟨(x:E4), x.property⟩`. Both memberships are visibly in the same actual punctured coordinate domain, and xb's value is definitionally the original x value. Actual radiusSquare=1 proves xb belongs to the old radius-one slice. No arbitrary changing-open-domain carrier equivalence is presumed.

Actual h0 transfers only the causal metric inequality to the background at this stage; the earlier h0/h1/h2 theorem separately transfers Ricci. The old actual bound on xb then gives, for **every** actual x in the new carrier's radius-one set and **every nonzero actual metric-causal V**,

`ControlledTube.metric.ricci x.val V V ≤ -6*(radialU x.val V)² < 0`.

The final negative theorem follows by transitivity. There is no future/past restriction, no axis-only quantifier and no external Ricci/causality conclusion field. The stated causal inequality and V≠0 are the actual vector inputs. The actual background bound already proves radialU≠0 from real Lorentz positivity, so strictness is not supplied as an extra hypothesis.

These are actual coordinate-tensor statements at the same fixed S's own carrier points. Reading them in the same S.met/preferred singleton chart can use the existing actual OpenMetric/Tube chart dictionary after root validates the code; no different spacetime is substituted. This draft does not assert a new metric or manufacture a global C∞ spherical chart.

## Scope still open

This notes-only block does not yet construct Good/open/component/gates, transfer complete TL/null tests to any restriction, prove all-maximal genericity/N/L¹/negative-six estimates, or produce a final G2 witness or finite endpoint. It is independent of the separately proposed inner-jet/axis-blend continuation. Root must validate actual scalar-CLM normalization and subtype/metric U wrapper elaboration; no extra unproved mathematical hypothesis is intended to repair those implementation details.
