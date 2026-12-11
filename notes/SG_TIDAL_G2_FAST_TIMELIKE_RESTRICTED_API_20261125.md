# G2 actual timelike family on the restricted Good carrier

2026-11-25 +08. **NOTCOMPILED. Notes-only independent mathematical draft.**
No Lean/build/validator was invoked by this agent; root alone operates the serial validator.
No production/root/audit/scripts/HEAD mutation. Observed HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`.
Original ABV COMPLETE is preserved. G2/G3/final V and the final gates/components remain open.

Draft `notes/SG_TIDAL_G2_FAST_TIMELIKE_RESTRICTED_20261125.lean.txt`: 175 lines, 28 public declarations and two private actual-witness Nonempty theorems.
SHA256 `52dba4f594da5601bf2d522dd8be6c98bbabd1628f421d59820cdf689ed85666`.
Intended production module: `SingularityLab.Geometry.RadialWarpRestrictedTimelikeCircle`.
The imported `RadialWarpTubeTimelikeCircle` is the separately sealed preceding candidate; root must accept/promote its predecessors before compiling this file.
Snapshot `logs/tidal_g2_fast_timelike_restricted_snapshot_20261125.json`; final actual readback `logs/tidal_g2_fast_timelike_restricted_readback_20261125.json`.

## Closed concrete result proposed by the candidate

For the already concrete `ControlledTube.negativeRegionSpacetime`,
`negativeRegionTimelikeLine (p : ℝ)` is an actual curve on that spacetime's own carrier.
For **every real p**, the candidate concludes:

- `negativeRegionTimelikeLine_test p`: actual `P07PlusSpec.IsCompleteTimelikeLine`;
- `negativeRegionTimelikeLine_unit p s`: actual metric norm −1;
- `negativeRegionTimelikeLine_future p s`: actual future velocity;
- `negativeRegionTimelikeLine_isMaximal p`: actual maximal geodesic with this curve's proved parameter domain `univ`;
- `negativeRegionTimelikeLine_anchor p`: its actual coordinate at s=0 is `nullCirclePoint 0 0`, the same anchor for every p.

`negativeRegionSpacetime_nonemptyTimelikeCircle` gives an actual nonempty complete TL test family.
`negativeRegionSpacetime_nonemptyPositiveTimelikeCircle` explicitly chooses real `p=1>0`.
The all-p statements include the requested real `hp0 : 0<p` subfamily without a dummy positivity requirement on identities valid for all real p.
No outside whole-image, Nonempty, geodesic, unit, future, completeness or maximality control occurs in these concrete declarations.

## Actual construction and exact order of prerequisites

1. `fastTimelikeWarpUpper` proves the collar's upper bound from existing `collarWarp_bounds`.
2. `fastTimelikeCoords` fixes the same actual raw curve from the preceding module, at the fixed collar warp.
3. `fastTimelikeParentLine` uses the preceding `Tube.completeTimelikeCircle` in the actual fixed parent metric.
4. Before any new parent charted statement is elaborated, private `fastTimelikeParentNonempty` supplies a genuine witness `fastTimelikeParentLine 1 0` and is installed locally as an instance. This mirrors the existing checked null restricted-frame pattern; no new externally supplied class is used.
5. `fastTimelikeParentLine_test` and `_unit` consume the genuine preceding Tube conclusions in the same concrete parent spacetime.
6. `fastTimelikeCoords_mem_good p s` uses the existing actual `axis_mem_good` at the real τ/φ coordinates. It proves the whole image lies in actual Good, with no hImage input.
7. `restrictedCarrier_nonempty_of_timelike_image` is declared **before** any generic restricted Nonempty instance. It constructs `⟨⟨fastTimelikeCoords p 0, hImage 0⟩⟩`.
8. The generic `restrictedTimelikeCircleLine` factory declares `(V,hV,hVG,p,hmem)` before its return type. Its return is only the actual open subtype, so this factory itself has no Nonempty parameter.
9. Generic charted results are in a section with `[Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]` declared **before** their target types. Their only geometric restriction input is the explicitly exposed `hmem : ∀s, fastTimelikeCoords p s∈V`.
10. For concrete Good, `negativeRegionTimelikeCarrier_nonempty p` instantiates the actual image-zero bridge using the proved Good image. Private `fastTimelikeGoodNonempty` selects p=1 from that theorem and is installed locally **before** the concrete line factory and charted result types. Thus the concrete API leaves no Nonempty control to the caller.

The generic `[Nonempty]` section is an explicit low-level dictionary, not a claimed final carrier factory from a missing typeclass. The concrete Good conclusions close both the whole-image and Nonempty obligations with actual witnesses.

## Same curve and actual restriction dictionaries

`restrictedTimelikeCircleLine_coordinateFunction` proves the **whole raw coordinate functions** in the new carrier and the parent carrier are equal by definition.
`restrictedTimelikeCircleLine_vel` records equality of their actual chart velocity functions.
`restrictedTimelikeCircleLine_gA` records that their actual gA pairings are the same ambient metric expression.
No derivative is inferred merely from a pointwise equality on an unrelated domain.

The actual restricted geodesic proof follows exactly the existing null route:

`OpenMetric.spacetime_geodesic_iff` →
`LorentzMetric.restrictDomain_isGeodesic_iff` →
parent `Tube.spacetime_geodesic_iff` plus the actual proven parent geodesic and explicit raw whole-image membership.

The unit/future/timelike cone statements use those same actual raw functions and actual unchanged restricted metric/time field.
Maximality uses the new curve's actual `univ` domain; arbitrary maximal geodesic domains are not assumed to be ℝ.

## Scope left open

This is the actual intermediate Good restriction only. It does not construct or identify a connected component, prove final gate membership, choose a cap radius or sufficiently large p, transfer a parent complete curve into a smaller domain without whole-image membership, establish negative finite M for these TL curves, prove ALL N, or close G2/G3/final V.
No chronological/genericity/curvature/Jacobi conclusion is introduced as a new input field.

## Exact referenced APIs

- `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt:37` — `noncomputable def completeTimelikeCircle`.
- `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt:104` — `theorem completeTimelikeCircle_test`.
- `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt:69` — `theorem completeTimelikeCircle_unit`.
- `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt:121` — `theorem timelikeCircleCoords_mem_good`.
- `notes/SG_TIDAL_G2_FAST_TIMELIKE_GEODESIC_20261125.lean.txt:107` — `theorem timelikeCircleCoords_zero`.
- `SingularityLab/Geometry/RadialWarpControlledRestriction.lean:14` — `noncomputable def restrictedMetric`.
- `SingularityLab/Geometry/RadialWarpControlledRestriction.lean:32` — `noncomputable def restrictedSpacetime`.
- `SingularityLab/Geometry/RadialWarpControlledRestriction.lean:60` — `noncomputable def negativeRegionSpacetime`.
- `SingularityLab/Geometry/RadialWarpRestrictedNullLine.lean:10` — `theorem restrictedCarrier_nonempty_of_null_image`.
- `SingularityLab/Geometry/RadialWarpRestrictedNullLine.lean:19` — `theorem restrictedNullLine_geodesic`.
- `SingularityLab/Geometry/RadialWarpRestrictedNullLine.lean:28` — `theorem restrictedNullLine_test`.
- `SingularityLab/Geometry/RadialWarpRestrictedNullFrame.lean:9` — `private theorem parentCarrierNonempty`.
- `SingularityLab/Geometry/RadialWarpRestrictedNullFrame.lean:21` — `theorem restrictedNullLine_vel`.
- `SingularityLab/Geometry/RadialWarpControlledNullL1.lean:12` — `theorem warpLower`.
- `SingularityLab/Geometry/MetricDomainRestriction.lean:28` — `theorem restrictDomain_isGeodesic_iff`.
- `SingularityLab/Geometry/OpenMetricCoordinates.lean:29` — `theorem spacetime_geodesic_iff`.
- `SingularityLab/Geometry/OpenMetricCoordinates.lean:45` — `theorem spacetime_vel`.
- `SingularityLab/Geometry/RadialWarpControlledGood.lean:21` — `theorem axis_mem_good`.

## Predecessor production availability at snapshot

- `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean`: SHA256 `e9afb13187502bf3d88fc32859e23c42d43b6ff3539a176e449d3c4379b91932`.
- `SingularityLab/Geometry/RadialWarpTubeTimelikeCircle.lean`: not yet present; planned module import only.

## Read-only source SHA256

| Source | SHA256 |
|---|---|
| `notes/SG_TIDAL_G2_FAST_TIMELIKE_GEODESIC_20261125.lean.txt` | `e9afb13187502bf3d88fc32859e23c42d43b6ff3539a176e449d3c4379b91932` |
| `notes/SG_TIDAL_G2_FAST_TIMELIKE_TUBE_20261125.lean.txt` | `8b349f3d7fc84afe7320e302ab46096f47d7efed88cf34fdcb41166729ec16f2` |
| `SingularityLab/Geometry/RadialWarpTimelikeClocks.lean` | `21958f6eee2ac320ba4c605b59aa8035e0b2681545689b1b49f9e1a917707cd8` |
| `SingularityLab/Geometry/RadialWarpControlledRestriction.lean` | `03610501d914928e29461d2d63de1b83f029cb60ddf688540e8456bf2dcb5770` |
| `SingularityLab/Geometry/RadialWarpRestrictedNullLine.lean` | `cb6e8fba63814bfc0497e49ece3ceb99cbf2fa4591a05caaa0b0b6664bc790db` |
| `SingularityLab/Geometry/RadialWarpRestrictedNullFrame.lean` | `c2a3c3129ef218431f0d461fa4198a253beeac7865088604c0bfe729d7c4d55c` |
| `SingularityLab/Geometry/RadialWarpControlledNullL1.lean` | `f27eccc4364122f5b3877b68eb671b8d4047439b14dd0edfcdec372935a911ea` |
| `SingularityLab/Geometry/MetricDomainRestriction.lean` | `9585b15ea875b98b036aa927438d2c1b16ec638b2512dbaf1f30e58f2e028685` |
| `SingularityLab/Geometry/OpenMetricCoordinates.lean` | `fdcec89c511a8d06088ea5d04ff1a6956675242b24fabcfc8614f68ba9411718` |
| `SingularityLab/Geometry/OpenMetricSpacetime.lean` | `0b1a247cb662d3f377dbee7a981eb3fac5ad79e16296b6e09b7ae7c27fee0928` |
| `SingularityLab/Geometry/RadialWarpControlledGood.lean` | `672100f36defa8643ad0a038ea1007ddc6e4fe4776d48e3705a97f162ad3a18b` |
| `SingularityLab/Geometry/RadialWarpControlledSpacetime.lean` | `d2db4e8e880fbc0d958afe2f2f2decaf6cae501f5a208ddfd5d55a1f66cf8945` |
| `lean-toolchain` | `7bc3447cbd72d5618fae8359a8f2eb94d86b4ad25dde7ce79df2a283247262e3` |
| `lake-manifest.json` | `d9fd5e809a4b2c1511743c712227d2a32486ba3ac0fa782bc2cf44db60c8d16a` |
| `SingularityLab/Geometry/RadialWarpTimelikeGeodesic.lean` | `e9afb13187502bf3d88fc32859e23c42d43b6ff3539a176e449d3c4379b91932` |
