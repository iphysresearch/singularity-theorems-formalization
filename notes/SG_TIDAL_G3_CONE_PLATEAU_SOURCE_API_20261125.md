# G3 finite plateau budget focuses the ORIGINAL cone vertex

2026-11-25 +08. **NOTCOMPILED, notes-only proof candidate.**
No Lean/lake/leanchecker/validator was invoked. No production/root/audit/scripts/HEAD mutation.
Root remains sole serial compiler. Candidate module `C2ConePlateauSource`, source
`notes/SG_TIDAL_G3_CONE_PLATEAU_SOURCE_20261125.lean.txt`.

## Existing actual cone interfaces read

There is no file named `C2PointConeExpansion.lean` in the observed tree. The actual expansion
construction and vertex analysis are in `C2PointConeArea.lean`; the all-ray bridge is in
`C2PointConeTrigger.lean` and `C2PastConeAreaBridge.lean`.

`C2PointConeAreaReconvergingDir p k` is an actual geometric predicate: it supplies a physical null
frame at p and the actual angular initial-value cone family. Its area is `sqrt(det Gram)` and its
theta is the actual derivative of log area. The existing first-caustic/vertex theorem derives

`∃ t1 θ1, C2ReconvergingAt S 2 (S.maxGeo p k 0) (S.maxDom p k 0) t1 θ1`.

That object is NOT a curvature-budget field. Its Jacobi columns come from the actual angular
variation, vanish at the original parameter 0 and have initial covariant derivatives equal to the
parallel screen frame at 0. It also proves `0<t1`, `t1∈D`, `det A(t1)≠0`, and
`theta(A(t1),P(t1))=θ1<0`.

The all-original-generator predicate `C2PastConeAreaReconvergence p` retains **every** original
nonzero future causal vector v with null metric square; its tested past ray is the same actual
`S.maxGeo p (-v) 0` on the same actual `S.maxDom p (-v) 0`. The draft never replaces this
quantifier by a selected representative ray or a new `revC2.maxGeo` choice.

## Explicit regular-section normalization, without resetting the source

The draft constructs actual Jacobi columns

`Jhat_j(t)=Σ_i [A(t1)⁻¹]ij J_i(t)`.

Actual Jacobi linearity and actual covariant-derivative linearity prove their screen matrices are

`Ahat(t)=A(t)A(t1)⁻¹`, `Phat(t)=P(t)A(t1)⁻¹`.

In particular `Ahat(t1)=Id`, and

`theta(Ahat(t1),Phat(t1))=theta(A(t1),P(t1))<0`.

Every column still vanishes at the **original vertex 0**. The actual source is not t1.
The draft also gives the actual right-multiplication matrix ODE and Wronskian congruence

`W(AC,PC)=CᵀW(A,P)C`.

No inverse at the vertex is taken: `A(0)=0`, while only the proved regular `A(t1)` is inverted.
The final determinant/vertex proof uses the original A directly, which the existing finite
plateau theorem permits. This avoids needing to turn the normalized initial derivative at 0
into an orthonormal screen; it does not lose the explicit normalization theorem.

## Finite-budget theorem on arbitrary actual D

`c2_pointSource_conjugate_of_finite_plateau` has an arbitrary actual affine geodesic/domain G,D,
a full physical parallel null frame, actual point-source Jacobi fields with source a0∈D,
a0<t1, a finite window `[t1,t1+2R]⊆D`, R>0, the proved nonzero determinant at t1, and the explicit
curvature inequality

`indexCost 2 (S.ricA G) t1 R < -theta(A(t1),P(t1))`.

It derives

`∃b, t1<b ∧ b≤t1+2R ∧ b∈D ∧ S.IsConjugateAlong G D a0 b`.

The proof constructs the actual A'=P and P'=-KA system and proves the true `tr K=Ric` equality
on the tested closed interval. Actual point-source initial data give A(a0)=0,P(a0)=Id and zero
Wronskian, conserved to t1. `MatrixODE.exists_det_zero_of_indexCost` gives det A(b)=0.
`SG31Conj.conjugate_of_det_zero_null_along` then gives an actual Jacobi field vanishing at a0
and b, with nonzero initial derivative. Consequently this is actual **(a0,b) conjugacy**;
it is not a new `(t1,b)` point-source theorem or merely some conjugate pair somewhere on G.

## Future budget and completeness placement

`c2_reconverging_source_conjugate_of_plateau` consumes the compiled actual
`C2FutureNullPlateauBudget` and the actual C2ReconvergingAt source-0 object. The input includes
actual maximal G,D, 0∈D and a future nonzero causal initial velocity. Only inside the completeness
reduction does it prove D=univ and present G to the all-complete-null curvature budget.
The budget is evaluated at the same t1 and the actually proved θ1<0, then the finite-window
source theorem is applied on the original D. The conclusion retains G,D, the finite R and actual
(0,b) conjugacy. No global conjugacy, NCC, causal core, boundary exit or endpoint is assumed.

`c2_pointConeArea_conjugate_of_plateau` is the geometric future-ray consumer: actual area/vertex
reconvergence, actual future k, completeness only as the reduction hypothesis, and the actual
future-null budget imply actual conjugacy to the same cone vertex on its same maxGeo/maxDom.

## Past direction: exact original all-v consumer

`C2PastConeAreaReconvergence.source_conjugate_of_plateau` takes the actual original all-v area
predicate, actual completeness, and **`(revC2 S).C2FutureNullPlateauBudget`**. For each original
future null v it uses the same S-chosen -v G/D, transfers the metric-only actual frame/Jacobi/
theta data with the existing `revC2_reconvergingAt`, and uses `revC2_cone_neg` to make that same
past-directed curve future in revC2. The expansion keeps its sign: only physical time orientation
is reversed, not the positive parameter or source. Actual conjugacy is metric-only and returned
on the original S,G,D with source 0. There is no assumption that the chosen maximal geodesic
families of S and revC2 are definitionally equal.

## Exact remaining consumers and obligations

This candidate is NOTCOMPILED. Its proposed public types, imports and standard axioms need root
receipts; no proof passage here counts as a validation result. The next curvature-free consumer is
`c2Chron_of_conjugate_causal` on [0,b+1], obtaining actual chronological exit after the proved
source conjugate point under the same completeness reduction. Then the existing
`c2_isCompact_pointEFut_of_chron_exits` uses actual compact unit-null directions, actual finite-time
flow continuity and actual EFut coverage to prove compactness. Past compactness must transfer
S.maxGeo to the chosen revC2.maxGeo using the already proved actual-domain/EqOn uniqueness
`revC2_maxGeo_domain_eqOn`, exactly as the existing Ricci-convergence consumer does.

Those chronological-exit/compactness/public total-N wrappers are not supplied by this minimal
block. The future/past budget reversal implication and all three branches/duals/final total theorem
remain further work. No final G2/G3/V or finite-endpoint result is claimed.
