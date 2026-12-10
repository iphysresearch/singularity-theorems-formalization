# Explicit compact trapped-surface input

Registered 2026-11-22. `C2TrappedSurfaceData` is a same-spacetime input
contract with a nonempty, closed, compact carrier.  At each carrier point it
stores one local surface chart, two null normals, one orthonormal tangent frame,
and both negative null expansions.  `toCompactSupport` forgets the second
normal and expansion to feed the existing Q4 compact-support interface.
No distinctness, orientation relation, embedded compatibility, or normal-bundle
completeness between the two stored normals is assumed by this contract.

`c2_trapped_surface_focal_input` returns the complete local witness together
with SG34 `SurfaceFocalScreen`, `SurfaceFocalIndex`, and
`TrappedFocalIndexPackage`.  It does not construct an embedded compatible atlas,
normal congruences, a nonempty witness in a concrete spacetime, or a Q5 Cauchy
projection.  The negative audit omits the trapped witness itself and therefore
fails as expected.

Validation: source emission rc 0, positive audit rc 0 with only
`propext`/`Classical.choice`/`Quot.sound`, negative audit expected rc 1,
`leanchecker` rc 0, root `lake build SingularityLab` rc 0 (9084 jobs).
