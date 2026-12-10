# D2 actual AC calculus bridge: source API and proof draft

Status: **NOT COMPILED**. This is a notes-only full proof candidate for
`SingularityLab.Geometry.ACChartBridge`; only root compiles. The draft is
`SG_TIDAL_D2_AC_CALCULUS_API_DRAFT_20261126.lean.txt`. No production file,
author's existing note, root, audit, script, HEAD or verification output
was changed. No Lean/Lake/scanner/validator command was run.

The actual Mathlib predicate is `AbsolutelyContinuousOnInterval z a b`,
for a function on all of ℝ with AC required only on `uIcc a b`. It uses
the ordinary finite-disjoint-interval epsilon-delta definition, proved
equivalent at `Function/AbsolutelyContinuous.lean:163`. Thus storage
outside the relevant closed parameter interval adds no hypothesis.

The public draft API, in namespace `SingularityLab.Geometry.ACChartBridge`:

- `comp_lipschitzOn_image hz hf`: AC z and a map f Lipschitz on the actual
  image `z '' uIcc a b` imply AC `(fun t => f (z t))`;
- `comp_contDiffAt_image hz hf`: AC z and actual C1 germs of f at every
  point of that same image imply the same composition AC;
- `locallyLipschitzOn_absolutelyContinuous hz`: local Lipschitz regularity
  on `uIcc a b` implies AC on that interval;
- `coordinate_absolutelyContinuous_E4 hz i`: each actual raw coordinate
  of an E4 AC curve is AC;
- `ae_differentiableAt_E4 hz`: the actual E4 curve is differentiable a.e.
  on `uIcc a b`;
- `scalar_comp_deriv_integrable_FTC hz hf`: for scalar f, the derivative
  of the composition is interval integrable and its integral equals
  `f (z b) - f (z a)`.

All proof terms are present. The main composition proof applies the
epsilon-delta definition to `ε/(K+1)` and bounds every image increment by
K times the original increment. The K=0 case is included. It does not
infer AC from continuity or uniform continuity.

The smooth composition theorem uses AC→continuous, compactness of the
actual image, C1→a Lipschitz neighborhood at each image point, and the
existing compact local-Lipschitz theorem to obtain one Lipschitz constant
on the actual image. The image need not be convex. In particular, the
clock AC required by the geometric proof can be derived by supplying the
actual already proved CT C1 germs on the same Good/Gate image; it is not
an independently supplied clock-AC field.

The existing Mathlib `AC.ae_differentiableAt` is scalar only. The E4 helper
first proves AC of each of the four coordinate projections, uses scalar
a.e. differentiability in all four coordinates simultaneously via
`ae_all_iff`, and then `differentiableAt_pi`. This avoids assuming a vector
AC differentiability theorem absent from this source API.

Exact existing source chain:

- `MeasureTheory/Function/AbsolutelyContinuous.lean:245`: AC.continuousOn;
  `:294`: LipschitzOnWith.absolutelyContinuousOnInterval;
  `:405`: scalar AC.ae_differentiableAt.
- `Analysis/Calculus/ContDiff/RCLike.lean:131`:
  ContDiffAt.exists_lipschitzOnWith.
- `Topology/Algebra/MetricSpace/Lipschitz.lean:58`:
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact. Its inputs are the
  compact set and actual local Lipschitz proof; it requires no convexity.
- `Analysis/Calculus/ContDiff/Operations.lean:145`: contDiff_apply.
- `Analysis/Calculus/FDeriv/Prod.lean:438`: differentiableAt_pi.
- `MeasureTheory/Integral/IntervalIntegral/DerivIntegrable.lean:160`:
  scalar AC.intervalIntegrable_deriv.
- `MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean:225`:
  scalar AC.integral_deriv_eq_sub.

Degenerate intervals and either ordering of a,b are handled by the uIcc
predicate; the later geometric integral inequality should assume `a≤b`
for its future orientation. The calculus helpers add no causal cone,
metric, spacetime or Cauchy premise. The parent geometric draft remains
responsible for actual CT germs, the a.e. chain rule, measurable causal
speed, its integrable domination, and the future-normal endpoint data.
