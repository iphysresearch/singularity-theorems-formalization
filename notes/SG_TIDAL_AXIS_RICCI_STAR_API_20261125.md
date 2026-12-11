# Stage23 actual axis Ricci star decomposition — draft/API

2026-11-25 +08. **NOT COMPILED.** This is notes-only actual-coordinate mathematics and proposed Lean scripts. No Lean/lake/validator/source scan/subagent was run; production/root/audit/scripts/HEAD/old files are unchanged. HEAD read `7f6986f089de9374ad5af496b939c33d11fb5e15`. Current production reference bytes, including the concrete ControlTraces API, are bound by SHA in the paired snapshot; this is not a kernel/type receipt for the drafts or a final validation claim for those WIP modules.

Generic draft `notes/SG_TIDAL_AXIS_RICCI_STAR_20261125.lean.txt`: 163 lines, SHA `9366e17e2d8c195c039fa63782ef463132bd82bda43f8124880a58bdb611f951`. Concrete consumer `notes/SG_TIDAL_AXIS_RICCI_STAR_CONSUMER_20261125.lean.txt`: 40 lines, SHA `491a1ab819bf567ec8fc3897586f3ac1a89858b4eda9108fca02e9388da253c9`. The second file's import `RadialWarpAxisRicciStar` is a proposed future production filename for the first; root must choose/replace that module path. The original generic txt is preserved while the new consumer is separate.

## Concrete inputs and exact output

For actual a C∞ with ∀t,a(t)>0 and actual Q/L componentwise C∞, fix an arbitrary actual axis point p=`nullCirclePoint t φ`. Define actual scalar functions

`A=a''(t)/a(t)`, `B=(1+a'(t)^2)/a(t)^2`, `c=B-A`, `eta=-2*A-B`, `cs=A+2*B`, `d=eta+cs^2+1`.

The first draft names these `RicciControl.axisA/axisB/axisC/axisEta/axisCs/axisD`. They are real derivative expressions, not geometric provider fields. Its generic exact Ricci identity assumes only actual profile trace values at t,

`trace(Q t)=-P-c`, `trace(L t)=-(c^2+c+2+2*d^2/P)`.

P>0 is **not needed for the equality**, only for final strict negativity. That final generic theorem additionally assumes actual V≠0 and `(Tube.metric ...).g p V V≤0`; it concludes that this very actual metric's `ricci p V V<0`. It requires no future sign (both causal time directions), no Qsym/Lsym, no external metric/curvature/Jacobi/core conclusion, and no unspecified regularity or compactness hypothesis.

## Actual residual and metric dictionary

`screenNorm a p V` is actually `g0(W,W)` where `W=DoubleNullUpdate.residual (g a p) (timeVector p) (angularSpaceVector a p) V`. It is not an input z. The proved actual `g_radial_left` identifies the DoubleNull timeCoordinate with `u=radialU p V`. Actual `angularSpaceVector_g` identifies its spaceCoordinate with `e=angularEta a p V`. The actual T is unit timelike, actual angular S is unit/perpendicular by the existing production lemmas. Thus:

- `DoubleNullUpdate.residual_nonneg`, actual Lorentz signature and actual T/S prove z≥0.
- `DoubleNullUpdate.residual_norm` proves **z=g0(V,V)+u²−e²**.
- Actual coframe identifications `doubleNullPlus_eq_update`/`doubleNullMinus_eq_update` and actual `plus_pair`/`minus_pair` give θ+²=(u+e)²/2 and θ−²=(u−e)²/2.

The actual background identity `g_eq_radial_angular` gives a(t)²*angularQ(p,V,V)=e²+z. The actual `RadialWarp.ricci_eq`, with `nullCirclePoint_cosmicTime=t` and nonzero a(t), therefore yields

`Ric_g0(V,V)=-3*A*u²+(A+2*B)*(e²+z)`.

The division cancellation explicitly uses hp(t).ne'. No metric derivative or curvature conclusion is imported as a field.

## Exact star algebra and strict negative consumer

Set X=u+e and Y=u−e. The background formula becomes `(c/2)*(X²+Y²)+eta*X*Y+cs*z`. The actual `Tube.metric_ricci_all` supplies the real tensor difference `traceQ*θ+²+traceL*θ−²`; it is a proved computed Ricci identity for the constructed metric, not an assumption in the draft. Substituting the two actual trace values gives exactly

`starQuadratic P c eta cs X Y z = -(P/2)*X² - ((c²+2+2*d²/P)/2)*Y² + eta*X*Y+cs*z`.

The existing `starQuadratic_neg` input type is exactly P>0, z≥0, z≤X*Y, X≠0∨Y≠0. Here all but P>0 are derived from actual geometry: actual axis metric first-jet equality turns the Tube-causal inequality into g0(V,V)≤0, so the actual residual norm identity gives z≤u²−e²=X*Y. If u were zero, V would be orthogonal to the actual timelike radial T; actual `g_pos_of_perp_radial` and V≠0 would force g0(V,V)>0, contradiction. Hence u≠0 and X/Y cannot both vanish. The script then consumes the existing numerical star estimate. There is no hidden causal/focal/conjugate/endpoint hypothesis.

## Actual qStar/lStar consumer

Current `RadialWarpControlTraces.lean` defines actual `ControlProfile.aRatio/bRatio/cTrace/etaTrace/spatialTrace/youngD` by exactly the same expressions as the six generic axis functions. In particular the needed c/d equalities are genuinely rfl. It also defines actual qStar/lStar and proves `qStar_contDiff`, `lStar_contDiff`, `qStar_trace`, `lStar_trace`. Actual `ControlProfile.controlP_pos` comes from the prior real target profile and actual forward clock.

The second txt constructs an actual `starMetric` by calling already-constructed **Tube.metric** with the actual full qStar/lStar functions, their actual C∞ proofs, and actual positivity `nullWarpPositive hlower`. Its input a∞ plus **∀t,1≤a(t)** is the existing global clock requirement. `starMetric_axis_ricci_neg` explicitly supplies actual controlP_pos and the actual qStar/lStar trace lemmas to the generic theorem, so **no trace or positivity hypothesis remains external in that concrete consumer**. No actual Ricci value/provider is supplied. The result is strict actual Ricci on every nonzero starMetric-causal vector at every p(t,φ).

This starMetric is only a real control metric; the consumer intentionally does not use blended qControl/lControl or claim their transition Ricci negativity. It does not claim strict Ricci away from the axis, full compact-slice containment in Good, final component/gates/complete-family inheritance, all genericity/N, negative-L¹/six-matrix estimates, G2 witness or final V. Those obligations remain OPEN. Root must validate both proposed production scripts; tactic normalization (`field_simp`, residual wrappers and the last `linear_combination`) may need elaboration repair without changing these actual hypotheses.
