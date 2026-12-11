# Read-only named-API precheck of G2 candidate predecessors

2026-11-25 +08. NOTES ONLY, NOTCOMPILED. No compiler, Lean/lake/validator/source audit,
production/root/audit/scripts/HEAD/git/global-status edits or old sealed-byte edit was performed.
This is a bounded manual name check, not an exhaustive elaboration or dependency validation.

Confirmed obvious nonexistent PUBLIC predecessor names: **none found in this bounded check**.
Thus the shortest confirmed name-replacement list is empty. This is not a claim that the
candidates compile. Actual dictionary aliases, implicit arguments and mathematical proofs
remain subject to root-only Lean checks.

Specific source evidence read:

- `hasDerivAt_prod_fst` / `hasDerivAt_prod_snd` are real project APIs in
  `Geometry/C2PhaseFlow.lean:33` / `:37`. Their E may be instantiated to E4×E4
  for the outer product in the 16D augmented field; they are not missing Mathlib names.
- Actual smooth `LorentzMetric.contDiffAt_g`, `contDiffAt_Γ`, `differentiableAt_Γ`
  exist in `Geometry/LeviCivita.lean:82/:141/:152`.
  Actual `LorentzMetric.continuousAt_fderiv_Γ` exists in `Geometry/Jacobi.lean:247`,
  which the reference-stability candidate explicitly imports.
- `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` is real
  Mathlib `Analysis/InnerProductSpace/PiL2.lean:1047`. It takes finrank=card first,
  then an orthonormal restricted family, matching the initial-extension route.
- `IsCompact.eventually_forall_of_forall_eventually` is real Mathlib
  `Topology/Compactness/Compact.lean:464`, as used by reference-axis compact uniformity.
- `FormAlg.exists_orthonormal_perp_timelike` / `FormAlg.timelike_expand`
  exist in `Geometry/LorentzFrameAlg.lean:61/:142`.
- `dot_self_cross`, `dot_cross_self`, `cross_dot_cross` exist in Mathlib
  `LinearAlgebra/CrossProduct.lean:87/:94/:112`. Their displayed products are
  in literal Fin3 coordinate functions, not an invented E4 Euclidean norm.
- `ControlledTube.metric_inner_collar_Γ_eq` is a DECLARATION of the sealed O4 draft,
  line235. It is not yet production, and endpoint identification therefore must
  import the promoted O4 predecessor first. The draft imports the actual
  `RadialWarpControlledSliceRicci` germ proof; this name is not assumed external.
- `collarWarp_at_zero_for_gate` is a declaration of the sealed O4 draft, line196.
  Production separately has `collarWarp_zero` in `RadialWarpCollarRicci.lean:45`.
- The repeated actual factory aliases can require a local Nonempty instance for
  syntactically exact `OpenMetric.Carrier(metric.restrictDomain ...)`. Such an instance
  is already an actual carrier/anchor fact; do not add a final mathematical hypothesis.

Correction of an unsealed drafting observation: production has the literal
`ControlProfile.pulseLength = 200*Real.pi` (`RadialWarpControlProfile.lean:30`),
not a public theorem `pulseLength_pos`. Manual `rg` of the current
`notes/SG_TIDAL_G2_*20261125*.lean.txt` found no remaining `pulseLength_pos` reference.
It was used only transiently while the new unsealed ALL-line notes were drafted,
then replaced before sealing by `unfold pulseLength; positivity`. It must NOT be
reported as an actual defect in any older sealed predecessor or failed Lean receipt.

The essential suggested compile order is recorded in the new
`SG_TIDAL_G2_GATE_ALL_LINE_ASSEMBLY_API_20261125.md`. Prospective import paths have
no existing production olean until root promotes and compiles them. This fact is
an expected candidate boundary, not a new mathematical gap or proof receipt.
