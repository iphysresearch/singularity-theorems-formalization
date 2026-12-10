# G3 whole-line scalar branch and mixed-N candidate — NOT COMPILED

2026-11-25. Scope: notes-only, actual C² geometry and the same smooth→C² lowering.
No Lean/lake/validator was run; no production/root/audit/scripts/HEAD/old receipt was changed.
The original N-quantifiers report remains immutable and N remains UNFROZEN. G2/G3/new finalV remain OPEN.

## Deliverables and scope

* `SG_TIDAL_C2_WHOLE_LINE_SCALAR_20261125.lean.txt`: 124 lines, 9 public candidates (2 transparent scalar-input definitions and 7 theorem wrappers).
* `SG_TIDAL_WHOLE_LINE_MIX_CANDIDATE_20261125.lean.txt`: 68 lines, 7 public candidates. Defines actual full-3-frame timelike principal 2×2 tidal block, actual six-matrix negative conditions, and a line-by-line scalar OR matrix; proves scalar inputs/NewFixed/OldFixed imply this candidate through scalar left branches.
* `SG_TIDAL_C2_JACOBI_AFFINE_20261125.lean.txt`: 106 lines, 4 public candidates. This β-generalized actual Jacobi/conjugacy draft is BACKUP ONLY, NOT recommended for this production stage. Existing positive scaling already suffices for actual unit timelike normalization.

All three are NOT COMPILED. Their imports of proposed modules are prospective. No saved txt is retroactively a successful Lean artifact.

## Existing public proof chain, read from actual source

| Existing declaration | Actual inputs and output used here |
| --- | --- |
| `SG31Spec.C2ActualTimelikeFocusing` / `LorentzSpacetimeC2.c2ActualTimelikeFocusing` | Actual complete γ on univ; all actual velocity norms <0; actual `PlateauAverageNonneg (ricA γ)`; one actual `IsGenericAtC2` point; d+1 dimension. Produces an actual same-γ conjugate pair. No NCC. |
| `SG31Spec.C2ActualNullFocusing` / `LorentzSpacetimeC2.c2ActualNullFocusing` | Actual complete γ; null at every t; nonzero velocity at one t; actual full-line plateau average; one actual generic point; d+2 dimension. Produces actual pair AND actual screen-nontrivial Jacobi field. No NCC. |
| `LorentzSpacetimeC2.c2_hpCausalGenericAntisym_iff` | Original normalized HP antisymmetric tensor with ALL maximal causal G/D quantifiers ↔ frozen actual C² genericity, on same S and same domains. |
| `LorentzSpacetimeC2.isMaximal_of_univ` | Actual geodesic on univ → actual maximality, by every extension domain ⊆univ. Used only for already complete test curves. |
| `LorentzSpacetimeC2.null_initial_frame` and `.transport_nullFrame` | Construct actual full null frame from actual Lorentz signature and transport on original actual geodesic domain. No external frame provider. |
| `LorentzSpacetimeC2.continuous_tidalA_univ` and `.tidalA_trace_null` | Actual full parallel frame yields continuous actual K and trace K=actual Ricci. `Continuous.matrix_trace` then proves actual Ricci continuity. |
| `TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous` | Actual continuous r and both half-line conditions at EVERY start → full-line plateau average. Local integrability is proved by continuity before splitting true interval integrals. |
| `LorentzSpacetimeC2.conjugateScaleProps` | Positive l, actual γ/I: actual pulled-back geodesic on literal preimage, actual covDA factor l, actual Jacobi pullback, actual pair (a/l,b/l). This is already proved in SG30Scale. |
| `LorentzSpacetimeC2.c2_timelike_pair_of_finiteTidalMatrix_neg` | Actual unit full THREE-normal parallel frame, actual finite test functions and derivatives/endpoints, genuine finite matrix negative → actual pair on the SAME original affine I. J columns come from actual `point_source.1`. |
| `LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg` | Actual null full frame, actual χ∞/χ0=χ1=0, genuine six-matrix negative → actual pair on SAME original I. No Jacobi/provider input. |
| `C2EmbeddedCompactSpacelikeHypersurface.contradiction_of_HP` | Same actual embedded compact spacelike carrier, dimension4, actual chronology, derived ALL-maximal-causal conjugacy → False. No surface normal or cone budget. |
| `LorentzSpacetimeC2.c2_exists_incomplete_end` | ¬actual causal completeness → actual maximal G/D with original future nonzero causal quantifiers and finite UNATTAINED upper OR lower affine endpoint. |

These are SOURCE-signature/API references and bindings, not a newly executed #check/axiom dump. All old production verification receipts retain their original independent scope.

## New scalar wrappers: exact quantifiers

`C2UnitTimelikePlateauAverage` quantifies every γ:ℝ→X with actual `IsSpacetimeGeodesic γ univ`, actual future timelike velocity at every t, and actual unit velocity norm −1 at every t. It concludes only the actual Ricci plateau integral property.

`C2NullHalfLinePlateauAverage` quantifies every actual complete future nonzero null γ, at all t, and concludes `TwoSidedHalfPlateauAverage (S.ricA γ)`. That is EVERY half-line start and BOTH directions, with the original ∀ε>0 ∃R₀≥1 ∀R≥R₀ quantifiers. It is not a single integral at a selected origin and does not assert global L1.

The scalar pair wrappers consume the ORIGINAL `C2HPCausalGenericAntisym` on ALL actual maximal G/D, instantiate it on the already complete γ/univ, convert the actual point tensor via its proved dictionary, and call existing C² focusing. The unit TL input implies negative speed and nonzero velocity; the null input explicitly supplies nonzero velocity. All actual frame/Jacobi construction remains inside existing theorems.

No scalar step assumes NCC. `P07PlusSpec.NewFixed` literally has ONLY `TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`; pointwise Ricci sign cannot be extracted from it.

## Same S: Old/New implication

`LorentzSpacetime.toC2_isSpacetimeGeodesic_iff` is applied to the SAME γ and univ. Actual metric/time velocity dictionaries (`toC2_timelikeVelocity_iff`, `toC2_causalVelocity_iff`) identify the point cones. `toC2_ricA` uses the SAME actual Γ/Riemann/Ricci and is definitionally equal pointwise. The bridge therefore consumes Old/New on smooth S and concludes the actual curvature-integral inputs on S.toC2, SAME X and atlas; it does not replace the carrier or normalize a curve by fiat.

NewFixed gives TL scalar input even without the unit restriction, so restricting it to unit γ needs no new argument. Its null half-average gives the C² null input directly. For candidate WholeLineMix, both enter scalar LEFT branches; null half→full uses the proved actual Ricci continuity. OldFixed→NewFixed is the existing `P07PlusSpec.p07Plus_old_to_new`; no converse or strictness is inferred.

## Concrete mixed candidate, still UNFROZEN

`timelikeScreenTwoTidal S γ e t` is `Matrix.of (fun i j => S.tidalA γ e t i.castSucc j.castSucc)`. Here e has THREE actual unit spacelike normal directions; the six selected tests use the FIRST TWO. `NegSixTimelike` requires actual full-frame geometry and negativity of the ORIGINAL integral-defined `tidalSixMatrix` on this actual block. `NegSixNull` uses an actual 2-screen full null frame. Neither defines curvature, Jacobi, conjugacy or an endpoint as an input field.

`WholeLineMix S χ ω` quantifies ALL actual complete unit future-TL tests and ALL actual complete future-null tests. The scalar OR matrix choice is independent on EACH γ. χ/ω are ONE fixed pair at the specification level, not picked using a Jacobi solution. To consume its matrix branches require χ∞ and χ(0)=χ(1)=0 globally. The intended preset remains L*=200π, χ*=tidalUnitRampCutoff L*, ω*=2(L*+2), chosen in the old N report; the candidate has parameters to permit this substitution without altering its line quantifiers.

The candidate code proves only `Old/New ⇒ WholeLineMix` via scalar branches, not `WholeLineMix ⇒ allConj` and not full branch-indexed N. In the compact-hypersurface branch only, the original design `BranchBudget=True` makes N reduce to this same whole-line condition. Trapped/cone budgets are deliberately absent here and are NOT claimed closed.

## Precise remaining implementation for WholeLineMix → compact branch

1. Add the short 2→3 normal-field embedding `ι(v)=(v0,v1,0)`. For each explicit six basis and actual derivative, prove the true derivative after ι and the zero endpoints, and the pointwise identity of the full 3-normal index with the actual principal-block index. Integrating establishes equality of the two ORIGINAL finite matrices; do not define either as a transported matrix. Then the existing full-3-frame TL finite-matrix criterion consumes `NegSixTimelike`. This is the only missing special six-test TL adapter; the full-3 actual finite-matrix→pair theorem is ALREADY proved.
2. Write the case-split public theorem `c2_allCausalGeodesicsConjugate_of_complete_mix`. Start with arbitrary actual maximal G/D and assume actual causal completeness ONLY inside the contradiction. Use it to derive D=univ, then split the constant actual velocity norm. Never preset D=ℝ in the theorem statement.
3. In the TL branch μ=sqrt(−g(G′,G′)(0))>0 and Γ(s)=G(μ⁻¹s). The actual geodesic, cone, unit norm follow from already proved affine/constant-speed dictionaries. Apply WholeLineMix DIRECTLY to Γ. Either the new scalar wrapper or the actual embedded finite-matrix consumer gives a pair on Γ. Pull it back to G using the EXISTING positive `conjugateScaleProps` with factor μ and the TRUE whole-curve equality Γ(μt)=G(t). β-general Jacobi compatibility is unnecessary. No need to extract an average on nonunit G from the scalar/matrix disjunction.
4. Global original HP genericity applies to Γ too: its actual complete geodesic is maximal; it is an actual future causal curve in same S. Do not transfer a chosen generic point by an unproved normalization assertion, and do not weaken H to selected scalar curves.
5. In the null branch use the N scalar or matrix alternative on the same G. Scalar wrapper uses actual genericity; matrix uses actual full frame/finite criterion. Obtain original `C2AllCausalGeodesicsConjugate` as a THEOREM RESULT.
6. For the actual same-S compact embedded DΣ, call `DΣ.contradiction_of_HP hdim hchr hconj`. Then `c2_exists_incomplete_end` outputs real maximal G/D and a finite unattained upper OR lower endpoint. This assembly is not in the delivered code and is NOT yet claimed checked.

There is no new analytic focusing theorem missing in the scalar route. Remaining work here is the explicit TL six-test embedding and the mixed normalization/case-split/compact assembly plus root consumers and verification. This notes artifact does not freeze N or claim those wrappers passed.

## Excluded obligations and status

* Full trapped-surface Robin/shape boundary focal budget, post-emission focusing and actual focal-after-timelike exit remain separate; a whole-line negative matrix can never replace them.
* Cone branch retains the ORIGINAL ALL-generators and original source anchor. An arbitrary pair away from the cone vertex is insufficient. Time-dual branch budgets and actual N.revC2 consumers are not supplied here.
* G2 still needs the same final connected/gated spacetime with genuine nonempty TL/null families and ALL complete-line N quantifiers. One actual canonical null line with fixed-direction positivity and negative rotating matrix is only its single-line contribution.
* NewFixed may be vacuous if complete test families are empty. Neither its implication nor the candidate definition supplies nonempty witnesses or connectedness.
* β Jacobi backup is excluded from the requested production path; negative-α pair migration needing nonzero terminal Jacobi derivative is not claimed.
* Original ABV COMPLETE remains separate; G1 mathematical coverage is pending its combined finalV. New G2/G3/finalV and total new goal remain OPEN.
