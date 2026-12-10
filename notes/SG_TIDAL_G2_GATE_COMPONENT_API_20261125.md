# G2 actual gated anchor component — NOT COMPILED

2026-11-25. Pure notes-only mathematical candidates; **no Lean/lake/build/validator command** and no production/root/audit/scripts/HEAD edit. The two companion `.lean.txt` files are not imported and have no verification receipt. Root must compile copies under new serial tags before treating any new candidate as proved. Original ABV and the intermediate Good results are preserved; final G2 and ALL-line N remain OPEN.

- `SG_TIDAL_G2_GATE_COMPONENT_TOPOLOGY_20261125.lean.txt`: **225 lines / 38 public candidates** (28 theorems, 10 definitions), suggested `Geometry/RadialWarpGateComponent.lean`.
- `SG_TIDAL_G2_GATE_COMPONENT_GEOMETRY_20261125.lean.txt`: **189 lines / 31 public candidates** (23 theorems, 8 definitions/abbrevs), suggested `Geometry/RadialWarpGateGeometry.lean`.

All names are in `SingularityLab.Geometry.RadialWarp.ControlledTube.Gate`. These are 69 declarations, not a theorem inventory certified by Lean. There is no new axiom, placeholder, abstract exit or compactness field.

## Actual U, V, two points and scale

`height=1/32`. The anchor is the actual raw point `nullCirclePoint 0 0`, with an explicit coordinate proof that it equals `Minkowski.ev 0` and belongs to the whole radiusSquare=1 slice.

`cosmicNullPoint t = nullCirclePoint t (angularClock collarWarp t)`. Thus `pointPlus=cosmicNullPoint height` and `pointMinus=cosmicNullPoint (-height)` are the actual canonical null line's points at prescribed COSMIC times ±h. The candidate `nullCoords_at_affineClock t` proves they are actual points on that same complete curve at actual affine parameters Φ(±h). It does **not** confuse cosmic ±h with affine ±h. `cosmicNullPoint_time` and `cosmicNullPoint_good` use actual already proved clock/radius and actual axis Good facts.

The gate ball is the actual existing E4 norm ball. With `atGate t p ε = {z | cosmicTime z ≠ t} ∪ ball p ε`, define

`Uε = good ∩ (atGate h P+ ε ∩ atGate (-h) P- ε)`

and

`Vε = connectedComponentIn Uε anchor`.

`carrierSet_subset_good`, `anchor_mem_carrierSet`, `carrierSet_nonempty`, `isConnected_carrierSet` and `isOpen_carrierSet` are explicit candidate theorems. The actual restricted carrier `GateCarrier ε` is constructed after proving real anchor nonemptiness; `gateCarrier_connected ε` returns actual `ConnectedSpace (GateCarrier ε)` rather than accepting it as a hypothesis. These topological and whole-slice facts hold for any real ε; canonical whole-null membership uses ε>0.

## Openness: no global continuity mistake at the removed origin

The raw function cosmicTime is log(radiusSquare)/2. It is not globally continuous at the removed origin in the existing E4. The proof `atGate_mem_nhds` is restricted to an actual Good point, uses Good⊆punctured domain, actual `cosmicTime_contDiffOn` and the open punctured domain to obtain the true pointwise continuity. For a point off its literal cosmic gate, the complement singleton is a neighborhood after this actual local continuous pullback. For a point in a gate cap, its open metric ball is a neighborhood. Intersect those with the actual open Good neighborhood. This proves actual Uε open without declaring global continuity of cosmicTime.

E4 is an actual real normed vector space and hence locally connected. Mathlib's actual `IsOpen.connectedComponentIn` proves Vε open. The actual connected-component maximality theorem `IsPreconnected.subset_connectedComponentIn` is used for every inclusion below; no global geometry or curve-survival inference is hidden in the definition.

## Whole S³ in the SAME component

The current E4 norm is the Pi/sup norm; `radiusSquare=Σzi²` is explicitly not its norm square. Therefore the draft does **not** identify the physical radius-one slice with E4's sup norm sphere.

Instead `euclideanCoordinates : EuclideanSpace ℝ (Fin 4) ≃ₜ E4` is the actual continuous linear equivalence/homeomorphism. `radiusSquare_euclideanCoordinates` computes its actual radiusSquare as the Euclidean L2 norm square. `slice_eq_euclideanSphere_image` proves that the whole physical unit slice is the image of the actual L2 unit sphere. Actual finite dimension four implies rank>1; Mathlib's proved preconnectedness of that sphere transports through the actual homeomorphism. At every point of this whole slice cosmicTime=0, so it lies off both literal gates, and the previously proved whole-slice Good inclusion puts it in Uε. It contains the same anchor. Connected-component maximality then proves **whole `unitSliceCoords⊆Vε`**, including the entire formerly omitted W=0 circle.

`gateEmbeddedUnitSlice ε` feeds that exact inclusion to the already proved generic restriction/graph-chart/compact-hypersurface constructor. The output is an actual embedded compact spacelike hypersurface of the SAME `gateSpacetime ε`; no local chart, regularity or compactness provider is added.

## Whole canonical complete null curve in the SAME component

`nullCoords` is exactly the existing actual canonical `nullCircleCoords collarWarp ...`, not an independent witness. Actual HasDerivAt gives its continuity, and the actual integral clock proves its value at 0 is the same anchor. `nullCoords_eq_cosmic` gives the literal raw representative at its own cosmic time.

At every actual hit cosmicTime=h, it equals P+, so its distance to P+ is zero; similarly at every hit -h it equals P-. Every other point automatically satisfies the corresponding off-gate alternative. All points are in Good by the already proved actual axis membership. Thus the entire actual continuous curve is in Uε for ε>0 and, since its image is preconnected and contains the anchor, its **whole image lies in Vε**. This proves whole-image compatibility before instantiating the restricted curve.

The actual `gateNullLine`, its complete-null test, actual maximality on univ, actual null-family nonemptiness, actual Ricci L1/negative whole integral, ¬NewFixed, ¬OldFixed and the actual negative six-matrix / actual conjugate-point consumer all call the existing generic restriction theorems on precisely this new carrier and proved whole-image inclusion. The conjugate-point path re-invokes the actual new-spacetime matrix criterion through the existing generic consumer; it does not simply label the old parent's Jacobi pair as new geometry.

This concrete curve's actual domain is univ because it is a separately constructed complete curve. No statement forces arbitrary maximal geodesic domains to be univ.

## Fast timelike membership: exact TWO-GATE control remains OPEN

`timelikeCosmicPoint p t = nullCirclePoint t (timelikeAngularClock collarWarp p t)`. The candidate `fastTimelikeCoords_at_affineClock p t` proves these are actual points of the already constructed unit timelike circle, at its actual affine clock Ψp(t). This establishes that the gate control concerns actual curve hits, not unrelated free raw points.

`FastTimelikeGateControl ε p` is explicitly the conjunction

`dist (timelikeCosmicPoint p h) P+ < ε` and `dist (timelikeCosmicPoint p (-h)) P- < ε`.

It contains **only the two actual raw distance inequalities**. The draft does **not** prove `∀ε>0,∃p>0,FastTimelikeGateControl ε p`, eventual largeness in p, matrix negativity on fast timelike curves, or ALL-line N. Those remain the separate high-p stability task.

The generic `curve_image_subset_carrierSet_of_gate_hits` accepts an actual continuous anchored curve, actual whole Good membership and verified distances at every literal cosmic gate hit. For the actual fast timelike family, `fastTimelikeCoords_eq_cosmic` and the actual angle primitive identify every hit with the two actual prescribed cosmic points. The existing actual entire-image Good theorem and actual zero-anchor theorem discharge the other inputs. Consequently the conditional theorem `fastTimelikeCoords_mem_carrierSet` proves its whole image in Vε **only after the displayed control is supplied**.

The actual new-carrier timelike curve/test/maximality/nonempty-family consumers are correspondingly conditional on this same `FastTimelikeGateControl ε p`. This is controlled geometry, not a closed same-spacetime timelike nonempty witness yet. The generic family allows any real p; a final positive-family witness still needs an actual p>0 and both gate inequalities, from the planned high-p estimates.

## What the new restricted spacetime actually obtains

Once compiled, all its unconditioned topology/geometry applies to one explicitly defined connected, nonempty open carrier of the actual fixed smooth four-dimensional Lorentz metric, restricted using actual metric/connection/Riemann dictionaries. It carries the whole actual compact embedded slice, actual chronology (including the original primary smooth-curve form), and original ALL-maximal causal HP normalized antisymmetric genericity from actual Good Ricci negativity on that carrier. For ε>0 it also carries the actual canonical complete null test family and its negative-integral/matrix certificate. A complete timelike family is added only when the separate two-gate control is proved for some p.

No Einstein equation, physical matter model, all-line averaged condition, all-complete-line WholeLineMix, final `P07PlusGoalWitness`, or global incompleteness theorem is asserted by these drafts. Stage36's compact branch may later consume this actual carrier only after its ALL-line curvature condition is proved. Actual connectedness alone is not that condition.

## Next bounded integration and exact remaining obligations

Root may first compile the topology file, fixing only actual elaboration failures, then the geometry file. The expected proof-engineering risks are standard homeomorphism coercions in the L2-sphere image equality, proof-irrelevant warpLower arguments, and reducible aliases in the new restricted carrier. No mathematical assumption should be added to repair those.

Remaining G2 obligations are:

1. prove the actual high-p two-gate distance control, and produce p>0 on the SAME chosen ε;
2. finish the normalized fast-timelike actual-frame/tidal and finite-matrix stability path;
3. prove complete causal cosmic-time surjectivity, actual inner-collar endpoint/initial-state compact separation and finite-window actual-flow/screen continuity, so sufficiently small actual gates force **every prescribed complete causal line** into the negative-matrix condition;
4. select an ε whose universal condition is proved, combine all controls on this one connected carrier and invoke the real endpoint consumer;
5. root import / true types / consumer / axiom / source scan / independent review, then combined final isolated build/fresh verification when G1/G2/G3 mathematics are all closed.

All new candidates remain NOT COMPILED. Only the existing production APIs quoted here were previously checked; these notes are not new receipts.
