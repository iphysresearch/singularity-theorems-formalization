# NormalExtendedScalar r9 repair — NOT_COMPILED

Scope: only the five actual error groups in
`logs/tidal_fk_bounds_scalar_r9/command.log` for
`SingularityLab/Geometry/NormalExtendedScalar.lean`. The production source
already uses `integralPrefix`; theorem names beginning `prefix_` are kept.
No production, root, audit, scripts, old sealed candidate, or other module
was modified by this worker. No Lean/lake/scanner/validator was run.

Base source SHA256:
`2303a66d24099567a2ac82203cdd80096c73173acac259f31fa13a9e657c3545`.

Proposed patch:
`notes/SG_TIDAL_D2_NORMAL_EXTENDED_SCALAR_R9_FIX_20261126.patch`, SHA256
`65092d051db835f2f20d0b6dac40a6a5a8914e721947e0cb0eb57cd1c8ca6690`.

Expected bytes after applying only this patch:
`29989998ea34a20ab5d775ca4d8bbea95a457c2b7476036fcefd99f0e86e9898`
(200 lines). Root remains sole compiler; these are text hashes, not PASS.

| Original line | Actual failure | Repair |
|---|---|---|
| 85 | A standalone `have h := integral_nonneg ...` leaves measure μ unconstrained | Give the expected real integral inequality and specify `(μ := volume)` |
| 94 | `exact_mod_cast` does not unfold the applied Antitone lambda or local endpoint definitions | `change` to the exact EReal-coerced prefix inequality; use `EReal.coe_le_coe_iff.2 hreal` |
| 99 | `rw` does not see `max T 0` under both applied lambdas of eventual equality | `change` to the explicit prefix equality, then use `max_eq_left hT` |
| 105 | Bare `iInf_le _ 0` does not infer the defining family through `actualHalfImproperValue` | Unfold that definition and give the exact indexed family explicitly |
| 128 | `apply le_liminf_of_le` exposes its first explicit autoParam instead of the eventual inequality | Supply `(by isBoundedDefault)` for coboundedness before the eventual EReal lower bound; use `EReal.coe_nonneg.2` |

The last API was checked in locked local Mathlib
`Mathlib/Order/LiminfLimsup.lean:145`: `le_liminf_of_le` has the coboundedness
autoParam as its first explicit argument, followed by the eventual bound.
`EReal` is a complete lattice, so its automatic coboundedness does not
require an external finite real bound. The patch does not add an L¹ bound,
convergence premise, finite liminf premise, or assumption excluding either
infinity.

All predicate definitions, theorem statements, affine starting conventions,
future orientation, `c≥0` quantifiers, and actual improper-integral statement
remain unchanged. Finite-interval integrability remains explicit in the
improper-limit theorem. No heartbeat or recursion limit is increased.
Only root's next compilation can certify elaboration.
