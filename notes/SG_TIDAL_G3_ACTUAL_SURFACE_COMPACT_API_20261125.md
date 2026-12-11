# G3 actual future surface compactness and primary-core consumer — NOT COMPILED

2026-11-25. Notes-only candidate, no Lean/lake/validator run, production/root/audit/scripts/HEAD edits, or new geometry. The companion `SG_TIDAL_G3_ACTUAL_SURFACE_COMPACT_CONSUMER_20261125.lean.txt` has **221 lines / 7 public theorem candidates**. Root reports that its four staged native-budget / actual-normal-focal / bound-free-post-focal modules passed incremental checking; this companion consumer itself is **NOT COMPILED**, is not imported by the root, and has no validation receipt. Suggested production module `Geometry/C2PlateauSurfaceCompact.lean`.

## Exact public candidates and assumptions

All declarations use the same actual C² manifold, time orientation, connection, Riemann/Ricci tensors, C² embedded trapped carrier and chosen global initial affine scale; dim4 is a `Fact` typeclass. No undefined regularity/compactness is introduced.

1. `C2EmbeddedFutureTrappedSurface.pointwise_fixedScale_ifut_exit_of_plateauBudget_complete D hbudget hcomplete q` derives one actual exit for EVERY actual normal-direction datum q. Assumptions are only the existing actual embedded future trapped surface D, the transparent ALL-complete-null finite curvature budget, and the explicit completeness reductio. It returns `∃ b>0, b∈D.fixedScaleNormalDom q ∧ D.fixedScaleNormalGeo q b∈S.C2IFut D.carrier`.
2. `...isCompact_c2EFut_of_plateauBudget_complete D hbudget hcomplete` derives actual compactness of `S.C2EFut D.carrier` from those same assumptions. No chronology, all-conjugacy or genericity is needed for this compactness theorem.
3. `...isFutureTrapped_inner_of_mix_budget_complete` derives the actual faithful future-trapped inner source `D.carrier \ S.C2IFut D.carrier`. Extra assumptions are preset smooth χ with χ(0)=χ(1)=0, the existing `WholeLineMix S χ ω`, original C² chronology and original ALL-maximal HP-normalized antisymmetrized genericity. Actual all-conjugacy follows under the explicit completeness reductio; actual strong causality and local achronality follow by existing theorems. They are not extra inputs.
4. `...isHPFutureTrapped_inner_of_mix_budget_complete` states the same output in the ORIGINAL primary curve-class trapped-set predicate, using the proved endpoint dictionaries and primary smooth chronology.
5. `...notCausallyComplete_of_mix_budget_primaryCurves` takes the original HP `ConnectedSpace X`, D, the same χ/ω/WholeLineMix/budget, original primary chronology and original HP genericity. It **literally calls `c2_hp1970_causalCore_primaryCurves`** on the actual constructed inner future trapped set. There is no external global-core parameter or implicit appeal to a textbook result.
6. `...finiteAffineEndpoint_of_mix_budget_primaryCurves` calls actual `c2_exists_incomplete_end` on candidate 5, returning an ACTUAL maximal affine G/I, nonzero future causal velocity throughout I, finite T and `(IsLUB I T ∧ ∀t∈I,t<T) ∨ (IsGLB I T ∧ ∀t∈I,T<t)`. No final hypothesis preloads I=ℝ, a focal point, an exit, an endpoint or incompleteness.
7. `newFixed_futureSurface_finiteAffineEndpoint_primaryCurves` lowers frozen smooth `NewFixed S` to BOTH actual C² curvature inputs on the SAME `S.toC2`, then invokes candidate 6. χ/ω are explicit arguments to avoid the unused implicit-frequency issue from Stage36's scalar-only audit consumer. The actual compact embedded D is also on this same spacetime. OldFixed can call this through the already proved Old→New theorem. No NCC field is assumed in NewFixed.

The source does not assume or conclude that the original carrier is globally achronal. To extract the faithful trapped inner source, it uses actual strong causality derived from chronology plus actual all-maximal conjugacy. Merely compact EFut and the budget are not silently treated as sufficient to transfer horismos to the inner source.

## Pointwise exit proof, with no old numerical focal bound

`fixedScale_normal_extension` returns an actual selected point P, an actual embedded chart CP for the SAME carrier, and a C¹ normal ell whose initial value equals the actual globally fixed normal datum. It is a constant positive rescaling of one actual branch; the continuous global normalization is never differentiated. Actual curve and maximal-domain equalities follow from the SAME initial base/vector.

`fixedScaleNormalGeo_maximal_future_null` gives the actual max geodesic and all-domain future nonzero null velocity. Only after applying completeness to THIS curve does the proof derive its actual D=univ and the corresponding normalDom=univ. Therefore this actual normal belongs to the complete-null test family of `C2FutureNullPlateauBudget`; no future-only completeness is silently substituted for double completeness.

At a=0 use the actual negative null expansion. `normal_focal_of_plateauBudget` constructs the actual surface Jacobi fields by C² IVP with the SAME initial tangent values and actual Weingarten derivatives. Its output `Σ cJ(t₁)=βγ′(t₁)`, `c≠0`, `0<t₁≤2R` is consumed directly by the now staged bound-free `c2_surfaceFocal_mem_ifut_after_b`, with specified actual b=t₁+1 and actual carrier chart CP. The old NCC certificate's `t₁≤2/(-θ)` is never filled or used. The full proper-domain local theorem is retained; equality to univ is obtained only in this explicit reductio.

## Actual compactness proof, no uniform-R assumption

The draft calls existing `c2_isCompact_EFut_of_exits` with:

- index `Unit`, parameter type actual tangent-vector total space;
- compact initial set `range D.fixedScaleNormalMap`, compact by the proved intrinsic normalized-normal total space;
- actual evaluation `S.tangentMaxGeo`;
- true actual-domain joint continuity from `continuousAt_tangentMaxGeo`, swapping `(z,t)` to `(t,z)`;
- actual finite causal pieces between any 0≤s≤t, from this same max future-null geodesic; equality uses the reflexive causal alternative;
- actual initial base point in D.carrier by `maxGeo_spec`;
- every q's actual exit, as candidate 1;
- ALL horismos-point coverage from `exists_fixedScaleNormalGeo_to_efut` plus the carrier alternative.

The existing compact-exits proof then uses actual IFut openness and joint continuity to persist each exit in a neighborhood, extracts a finite subcover of the actual compact initial-data set, sums finitely many exit times, propagates IFut forward by actual mixed causal push-up, builds an actual compact finite development and writes EFut as that compact envelope minus open IFut. Thus pointwise focus is not mistaken for a uniform bound, and no continuous choice of local frame/J/coefficients/focal time is required.

## Literal p.538 call and directions

The final primary wrapper keeps the ORIGINAL connectedness assumption and sends the actual inner `C2HPIsFutureTrapped` witness to `c2_hp1970_causalCore_primaryCurves`, with its original primary chronology and actual all-maximal conjugacy derived from WholeLineMix. The previous Stage36 compact-hypersurface branch used the older contradiction API; this new future-surface source has an explicit syntactic call to the requested primary core.

This is a FUTURE surface branch. A past trapped surface must use actual `revC2 S`, its actual future-null budget, the reversed original chronology/genericity/WholeLineMix dictionaries, and the SAME carrier. A forward-only budget does not automatically supply that reversed budget. The original two-direction / every-start half-average hypothesis can supply both after those dictionaries are proved. Time-dual APIs and cone vertex/all-generator consumers are separate OPEN work; no cone claim is made here.

## Validation and minimal remaining obligations

No numerical/global mathematical input is newly missing in this route: every compactness/coverage/flow premise is discharged by an existing actual theorem. The candidate still requires root compilation, root import, true-type/axiom consumer, scan, review and same-manifest receipts. Ordinary elaboration risks are domain/curve definitional reductions in the actual tangent-bundle evaluation, the nested dependent normal-extension tuple, and implicit d/S arguments in the bound-free focal consumer. Fix those in production with actual logs, never by amending historical receipts or adding an exit/global-core hypothesis.

Stage37 may include this bounded future-surface branch if it compiles. Total N, past/time-dual dictionaries, original cone geometry, final G2 connected all-line witness, combined final isolated clean build/fresh kernel verification and literature comparisons remain OPEN. Only root may perform validation. No fresh-final verification is claimed by these notes.
