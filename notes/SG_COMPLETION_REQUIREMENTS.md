# Historical SG completion requirements audit (2026-11-23)

Current goal (2026-11-24) is the separate A/B/V conjunction in `notes/SG_ABV_20261124.md`.
All final gates remain OPEN. In particular the historical named weak package is now proved
uninhabited; its conditional kernel checks cannot satisfy B or current goal completion.

This matrix audits the nine explicit completion requirements against current Lean evidence. It does
not treat a conditional theorem or a provider field as a constructed global hypothesis.

| # | Requirement | Current status | Authoritative evidence / missing item |
|---|---|---|---|
| 1 | SG34 baseline, build entry, theorem inventory | proved | `notes/SG_STAGE_MATRIX.md`, `notes/SG_REMAINING_CHAIN.md`, root `lake build SingularityLab`, latest global audit receipts |
| 2 | Surface variation / second variation / focal-index interface | proved conditional | SG34/SG35 focal-index and second-variation roots; Q2 general timelike/provider geometry remains conditional |
| 3 | Explicit timelike correction estimate | proved conditional | `C2TimelikeCorrectionEstimate`, `C2FocalTimelikeResult.to_correction_estimate`, SG40 provider fields remain supplied |
| 4 | Local causal structure → global causal continuation | proved scoped | finite `C2Q3Continuation`/chain/push-up interfaces; limit-curve, global boundary generator and maximal global continuation remain open |
| 5 | Compact trapped surface and focal-index input | proved conditional | `C2TrappedSurfaceData`, `C2TrappedFocalPointData`, `toDichotomy`; Jacobi/Ricci, atlas and congruence construction remain external |
| 6 | Cauchy projection → incompleteness/causal obstruction | proved conditional | `C2Q4CauchyProjectionData`, `C2CauchyDoubleMeetWitness`, `C2TrappedFocalPointData.to_incomplete_or_cauchy_endpoint_obstruction`; same-spacetime two-meet/projection construction remains open |
| 7 | Witness/nonempty/same-spacetime/control status | proved as bookkeeping | point/carrier compatibility, nonempty fields and provider boundaries are explicit; control models are not target-spacetime witnesses |
| 8 | All additions Lean-checked | proved for current additions | `logs/weak_penrose_conditional_final/` (source/module/audit/root/fresh all rc=0); global audit `logs/global_audit_weak_penrose/` reports 10515/8094 |
| 9 | No overclaim of full Penrose theorem | satisfied as boundary | P-03 remains `OPEN`; P-07+ remains `OPEN_WITH_CONTROLS`; SCC/WCCC global bridge is not formalized |

The remaining chain is: SG40 provider geometry → actual corrected family → global limit/boundary
continuation → Q4 atlas/congruence compatibility → same-surface Q5 two-meet/projection → global
causal contradiction or incompleteness. Each arrow still has explicit missing hypotheses in
`notes/SG_REMAINING_CHAIN.md`.
