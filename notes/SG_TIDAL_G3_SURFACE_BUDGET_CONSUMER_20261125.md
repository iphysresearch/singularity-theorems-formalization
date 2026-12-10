# G3 future surface budget → actual post-focal exit → compact trap

2026-11-25. **NOT COMPILED / NOT A RECEIPT.** Notes-only worker. No Lean/lake/validator, production/root/audit/scripts/HEAD changes were performed. Original A∧B∧V and its numerical NCC results are preserved. New full N remains unfrozen. The companion `.lean.txt` contains seven local theorem candidates and imports only the already existing `C2IntrinsicPostFocal`; it does not depend on an uncompiled budget module.

## Exact obstruction in the old typed certificate

`LorentzSpacetimeC2.C2FocalTimeCertificate` (`C2TrappedFocalEvent.lean:33`) has `t₁_bound : t₁ ≤ d / -nullExpansion ...`. That estimate is supplied by pointwise Ricci convergence. The native average budget only gives `0 < t₁ ≤ 2R`, with R chosen from the actual half-average threshold. It does **not** imply the old numerical bound. Filling this field with the general-budget focal time would be false or unproved. Keep the old certificate unchanged.

The actual proof `C2FocalTimeCertificate.chron_after_specified_b` uses exactly `nullFrame`, `n`, `t₁_pos`, `c`, and `negative_index b hbD htb`. It never uses `t₁_bound`, `focalData`, `zero_index`, or a common focusing bound. Therefore the minimal repair is a bound-free theorem directly about the same actual surface Jacobi fields, followed by the old actual finite correction proof. No new record of desired global conclusions is needed.

## Seven local candidates in the companion draft

1. `c2_chron_of_negative_surfaceIndex`: verbatim finite-atlas correction proof from the old intrinsic theorem, with the actually used physical field data as explicit arguments. It takes an actual parallel full null frame, `t₁>0`, actual broken C¹ fields with negative original **surface** index, actual initial future normal, and the specified b in the original `normalDom`, `t₁<b`. It produces the actual original piecewise C¹ future timelike connection with moved start on the original surface. This is an intermediate geometry theorem; its negative-index input is **not** an input of N.
2. `c2_negative_surfaceIndex_of_focalComb`: the NCC-free part of `SG34Bridge.trappedFocalIndexPackage`, factored out. From the SAME actual surface, normal, tangent basis, actual surface Jacobi family J, `c≠0`, and `Σ cJ(t₁)=βγ′(t₁)`, it constructs the actual broken fields using `surfaceFocalIndex`, `screenFocal`, `conjCorrector`, and the proved `conjEps`. The true `χ=-II` boundary term remains inside `surfaceIndex`. No Ricci assumption is added.
3. `c2_surfaceFocal_chron_after_b`: constructs an actual adapted parallel null frame, calls candidate 2 and then candidate 1. Inputs are precisely the actual surface/J/focal-combination compatibility data which the native budget construction returns. It never asks for a focal-time bound, an invariant screen Riemann subspace, or a pre-existing timelike connector.
4. `c2_surfaceFocal_mem_ifut_after_b`: `C2EmbeddedCarrierChart` for the SAME carrier ensures the moved start is on that carrier, by `c2_ifut_of_embedded_varying_chron`.
5. `c2_surfaceFocal_not_mem_efut_after_b`: direct actual future-horismos exclusion.
6. `c2_surfaceFocal_not_mem_frontier_jfut_after_b`: true IFut openness and IFut⊆JFut give actual topological frontier exclusion.
7. `C2FocalTimeCertificate.chron_after_b_via_boundFree_consumer`: compatibility only. The old certificate supplies candidate 1 using only its existing fields. This preserves its original numerical bound and every old result.

All local candidates keep the original maximal affine `normalDom`; they do **not** assume it is ℝ. The future assumption is the actual initial normal orientation. The screen/boundary quantities come from the same actual C² geometry, and actual Jacobi/surface regularity is fully defined by existing predicates. These candidates are not a new HP theorem until root compiles them and completes the consumer below. Expected proof-engineering risks are ordinary implicit arguments, copied parameter spelling, and heartbeat differences from the identical original intrinsic proof; no new mathematical hypothesis is intended.

## Same-carrier complete-line budget → one actual exit for each direction

The next consumer should state, with `D : C2EmbeddedFutureTrappedSurface S`, dim4, `S.C2FutureNullPlateauBudget`, and the explicit reductio `S.C2IsCausallyComplete`:

`∀ q : S.c2NormalDirectionSet D.carrier, ∃ b>0, b∈D.fixedScaleNormalDom q ∧ D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier`.

Every displayed item can be derived from existing or root's staged native-budget wrappers:

- `D.fixedScale_normal_extension hdim q` returns the SAME actual selected trapped point P, an actual embedded chart CP of `D.carrier`, the actual C¹ normal ell with `ell(P.u₀)=D.fixedScaleNormalMap(q)`, its actual future orientation and negative expansion. It is a positive **constant** rescaling of one of the two actual local branches. No differentiability of the global continuous normalization is assumed.
- `normalGeo ... = D.fixedScaleNormalGeo q` and the corresponding domain equality follow from their identical initial base/vector and definitions. `D.fixedScaleNormalGeo_maximal_future_null hdim q` gives actual maximality, nonzero future null velocity and actual null norm on the original domain.
- Apply `hcomplete` to this actual maximal causal curve. Only now derive `D.fixedScaleNormalDom q=univ`, and then the same equality for `normalDom ...`. This proves, rather than preloads, the full-line test-family membership required by `C2FutureNullPlateauBudget`.
- Apply that transparent budget to THIS normalGeo, at a=0 and its actual negative expansion. `normal_focal_of_plateauBudget` constructs actual J by the C² Jacobi IVP, with initial tangent values and actual null-Weingarten derivatives, and returns the nonzero focal combination at `0<t₁≤2R` in the same original domain. Root's selected-point compatibility wrapper can also be used when its chosen branch is exactly this ell.
- Choose the specified endpoint `b=t₁+1`. Its actual domain membership follows from the just-proved completeness equality. Apply candidate 4 with CP, the SAME J/c/β, and the actual future value of ell. Transfer back by the actual whole-function/domain equalities.

The output is one actual Chron/IFut exit per direction. No uniform R or θ-continuity is needed at this step. No all-conjugacy or global-core assumption is used in this pointwise consumer.

## Pointwise exit → compact actual EFut: existing finite-subcover theorem

**Do not** reuse `uniform_fixedScale_exit_of_complete` or `isCompact_c2EFut_of_complete`: their signatures still require pointwise Ricci convergence. Instead call the already proved, curvature-free

`c2_isCompact_EFut_of_exits` (`C2HorismosCompactExits.lean:24`).

Use `ι=Unit`, parameter type `P=C2TangentVectorTotalSpace`, `N ()=range D.fixedScaleNormalMap`, and `Φ () z t=S.tangentMaxGeo z t`. This avoids any new topology on a chosen Jacobi family or any continuous choice of local ell, c, t₁ or R. The exact five consumers are already available:

1. **Compact data:** `D.compact` and `D.isCompact_fixedScaleNormalData` prove the actual source and actual normalized initial-data set compact. Both were built from the same intrinsic normal-direction total space.
2. **True joint flow continuity:** for `z=D.fixedScaleNormalMap q` and every t≥0, completeness gives `t∈D.fixedScaleNormalDom q`. `S.continuousAt_tangentMaxGeo ht` proves continuity at `(t,z)` of the actual evaluation. Compose with `(z,t)↦(t,z)` for the order used by `c2_isCompact_EFut_of_exits`. The theorem concerns only actual-domain points, never the arbitrary total chosen maxGeo outside its domain.
3. **Actual causal monotonicity:** `fixedScaleNormalGeo_maximal_future_null`, real domain equality from completeness, and `geod.ccPiece_of_initial` give `C2Caus (Φ z s) (Φ z t)` for `0≤s≤t`, using the reflexive alternative when s=t. The proof is exactly the one in `c2_isCompact_pointEFut_of_chron_exits`, with the datum z replacing the fixed-vertex k.
4. **Actual start and exits:** `maxGeo_spec` gives `Φ z 0∈D.carrier`; use the new pointwise consumer above for `hexit`.
5. **Actual all-horismos coverage:** `D.exists_fixedScaleNormalGeo_to_efut hy hyA` (`C2NormalRayCoverage.lean:54`) returns a constructed q, t>0, t in its original domain and equality to y for every `y∈EFut D.carrier` outside the carrier. Points in the carrier are the other coverage alternative. No normality/coverage provider is supplied.

Internally the already proved compact-exits theorem uses actual IFut openness, joint continuity and `IsCompact.elim_nhds_subcover` to get finitely many persistent exit times. It sums those finite times, proves later points stay in IFut by mixed causal push-up, constructs the true compact evaluation image, and identifies EFut with that compact envelope minus open IFut. This is the required missing passage from pointwise to uniform compactness; it is not inferred directly from pointwise focusing.

## Faithful trapped inner source and global causal contradiction

Once the pointwise and compact consumers compile, the future closed-surface branch can accept the following *mathematical* premises: actual embedded closed future trapped surface D, preset χ/ω with χ∞ and endpoint zeros, `WholeLineMix S χ ω`, `C2FutureNullPlateauBudget S`, original chronology, and original ALL-maximal HP-normalized antisymmetric genericity. There is no NCC, GH, noncompact Cauchy surface or external global core.

Inside the explicit completeness reductio:

1. `G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix` derives actual all-maximal conjugacy from the actual scalar OR six-matrix condition. General D becomes univ only inside this reductio.
2. `c2_stronglyCausal_of_HP hchr hconj` gives actual strong causality; `D.isLocallyAchronal_of_stronglyCausal` then proves the SAME embedded surface locally achronal.
3. `c2_isFutureTrapped_inner D.compact hloc D.nonempty hcompactEFut` produces the genuine closed/nonempty/achronal trapped set `D.carrier \ S.C2IFut D.carrier`. The original carrier need not be globally achronal.
4. `C2IsFutureTrapped.contradiction_of_HP hZ hchr hconj` invokes the already proved actual p.538 core, with no supplied global-core field.
5. `c2_exists_incomplete_end` produces a real maximal G/D, nonzero future causal velocity, and finite unattained upper **OR** lower affine endpoint. This is not a future-only endpoint assertion.

For original primary-curve chronology use the already proved `c2_hpIsChronological_iff`, as Stage36 does. Smooth OldFixed/NewFixed imply the whole-line scalar alternative and the future-null budget through the SAME `S.toC2` metric, actual curves and Ricci dictionary. NewFixed has no NCC field.

## Time direction and remaining obligations

The draft delivers only future-oriented local focal-to-chronological/IFut/EFut/frontier consumers. A past surface must be interpreted as a future trapped surface for actual `revC2 S`, using the SAME geometric carrier and actual time-reversed relations. Its budget must be `C2FutureNullPlateauBudget (revC2 S)`; one cannot infer that from the forward budget alone. Old/New's original **both directions and every start** half-average condition supplies both directions after the actual reversal dictionaries are proved. Any explicit time-dual API and past endpoint wrapper remain to be compiled.

No cone-vertex statement is supplied here. Its original all-related-generator quantifier, actual source Jacobi family, negative-expansion trigger, Wronskian/source anchoring, plateau budget after the trigger and reconstruction of conjugacy to the ORIGINAL vertex remain independent obligations. Compact hypersurface uses Stage36's separate branch with no boundary budget. Total N, final G2 connected all-line witness, combined final isolated build/fresh verification and literature status remain OPEN.

No Lean command was run by this worker. No candidate is imported by the production root. The only tested theorems quoted here are existing production API; the companion candidate needs root's new serial compile/receipt. This notes-only work must not be counted as a completed G3 branch.
