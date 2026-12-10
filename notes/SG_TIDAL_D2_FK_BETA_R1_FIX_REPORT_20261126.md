# Beta module r1 repair — NOT_COMPILED

This is a notes-only proposed repair for every Beta-module error reported in
`logs/tidal_fk_scalar_beta_r1/command.log`. Root owns the independent
`FK20ScalarCertificate` repair. No production or old sealed file was edited
by this worker, and no Lean/lake/scanner/validator command was run. Root must
apply and compile this patch before any acceptance claim.

Patch: `notes/SG_TIDAL_D2_FK_BETA_R1_FIX_20261126.patch`.

Original production bytes read:
`ee363e942aa422f14ac7c99d1f625189eeca387406401d89f6d730bf06393566`.

Patch SHA256:
`174c66bdd0ef2c706bf5caeb88410485bfdc308c40680158b90260b85273a100`.

Expected production bytes after applying only this patch:
`e184d3af690981fce1dcb5d39015027b127b2f2cccb4aab73cb326b9e7600390`
(482 lines). These are text hashes, not Lean results.

## Error classes and exact repairs

Line numbers in the following table refer to the original production source
in the r1 log, before this patch.

| Original line(s) | Actual error | Proposed repair |
|---|---|---|
| 44 | `Continuous.integral_hasStrictDerivAt` absent from the environment | Import `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`; this exact theorem exists there at lines 656–659 |
| 67 | Power-derivative identity leaves natural-cast zero `↑0=0` | Use `simp` with the same exact derivative identity and strict-order inequality, so the cast is discharged |
| 108, 246, 275 | `simp` does not prove finite order ≤ the coerced smooth order | Use `WithTop.coe_le_coe.2 le_top`, expressing `(j:ℕ∞)≤⊤` under the actual coercion to `ℕ∞ω` |
| 121 | `rw [profile_one]` cannot see through pointwise function power | Explicitly `change 0 < (profile m 1)^2`, then rewrite the endpoint theorem |
| 155 | Integral affine substitution cannot infer the squared integrand through a higher-order pattern | Supply the exact function `fun t : ℝ => iteratedDeriv j p t ^ 2` to `integral_comp_add_mul` |
| 223, 229, 368, 376 | Neighborhood lemmas used with reversed orientation | Use `gt_mem_nhds` for a neighborhood lying below a right endpoint, and `lt_mem_nhds` for one above a left endpoint |
| 252, 416, 423, 464 | `rw` cannot expose the derivative expression under the applied lambda in `EqOn` | Apply `congrArg (fun z : ℝ => z^2)` to the already proved actual jet identity, with the appropriate equality orientation |
| 257 | Same applied-lambda issue for the zero right-hand branch | Explicitly change to `0=(actual jet)^2`, rewrite the actual zero jet, then normalize |
| 308 | `⊤≠0` has type `ℕ∞` instead of the required `ℕ∞ω` coercion | First restrict the already smooth profile to `ContDiff ℝ (1:ℕ∞ω) p`; apply compact convex C¹ Lipschitz existence with `1≠0` |
| 309, both errors | `ℝ≥0` parsed without the required notation scope | Use the underlying unambiguous type `NNReal` for `Ku` |
| 408 | `.mp` was parsed as a nonexistent fully qualified declaration because no arguments instantiate the iff theorem | Parenthesize the actual `IntervalIntegrable.iff_comp_neg`, explicitly instantiate integrand and interval, and then project `.mp` |
| 438, 466 | Integral reflection cannot infer the squared integrand through a higher-order pattern | Supply the exact function `fun t : ℝ => iteratedDeriv j (futureCut p v) t ^ 2` to `integral_comp_neg` |

The missing FTC theorem was checked in the locked local Mathlib source. Its
actual statement is: continuous `f` gives a strict derivative of
`u ↦ ∫ x in a..u, f x` equal to `f b` at `b`. The existing proof then divides
by the actual positive mass. This is an import repair, not a substituted
regularity hypothesis.

The exact reflection API is an iff between interval integrability on `[a,b]`
and that of `f(-x)` on `[-a,-b]`. Taking the symmetric interval afterwards
gives `[-τ₀,0]`. Integral reflection itself changes bounds to `[-b,-a]`.
The patch keeps those two orientations distinct.

The endpoint-jet changes are proof-term changes only. In the final
past-only norm theorem the equality runs from the actual extended jet to
the reflected one, so that occurrence uses the unreversed jet identity.
The earlier norm decomposition runs in the other direction and uses its
symmetry. The patch handles both explicitly.

## Mathematical risk and preserved statements

No theorem statement, profile definition, norm definition, cutoff, affine
scale, endpoint quantifier, or order quantifier is changed. The repair keeps:

* all natural profile parameters `m`, with the original positive-order
  assumptions exactly where endpoint jets need them;
* all actual derivative orders `j`, including `j=0`, in the norm formulas;
* `actualA`, `actualB`, and `actualC` as original Eq.(36) actual integrals of
  actual derivatives, without norm-identity fields;
* the exact all-order affine factor `((u⁻¹)^j)^2*u` and its past analogue;
* true FTC from continuity of the explicit polynomial weight;
* absolutely continuous forward trials for `m=1`, without asserting false
  C¹ regularity at the cutoff;
* actual derivative equality on open pieces and interval-integral congruence
  on `uIoo`, which legitimately discards only finitely many joining points.

The central mathematical boundary is unchanged: a piecewise cutoff can fail
to be differentiable at a joining point, while its actual iterated
derivative has the specified values off that point and the same actual
integral norm. These statements do not by themselves identify arbitrary
higher weak derivatives or claim the cutoff is globally C^m. Later smooth
approximants use the separate all-m endpoint-jet and convergence proofs.

There is no increased heartbeat/recursion depth and no weakened smoothness,
integrability, or FTC premise. New errors exposed after the preceding type
errors are repaired remain possible; only root's next actual compilation
can settle elaboration. The source and patch hashes above make that next
iteration reproducible.
