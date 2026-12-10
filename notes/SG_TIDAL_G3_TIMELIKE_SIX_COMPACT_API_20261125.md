# G3 TL six-test embedding and compact mixed branch — NOT COMPILED

2026-11-25. Read-only mathematical/API work; only new notes/logs were written. No Lean/lake/validator, production/root/audit/scripts/HEAD/old-receipt modification or subagent. These drafts are outside the current Stage35 verification scope. N remains UNFROZEN and the full three-branch G3/finalV goal remains OPEN.

## New minimum drafts

1. `SG_TIDAL_C2_TIMELIKE_SIX_EMBEDDING_20261125.lean.txt`: 95 lines, 8 public candidates. Intended production `Geometry/C2TimelikeSixCriterion.lean`; depends only on existing production `C2FiniteTimelikeTidalConjugate` and `MatrixODE.TidalHarmonicTests`.
2. `SG_TIDAL_C2_WHOLE_LINE_MIX_COMPACT_20261125.lean.txt`: 133 lines, 5 public candidates. Intended production `Geometry/C2WholeLineMixCompact.lean`; additionally depends on the earlier NOT COMPILED scalar and mixed-N candidate drafts under their suggested production names.

The earlier immutable dependencies are `SG_TIDAL_C2_WHOLE_LINE_SCALAR_20261125.lean.txt` (124 lines) and `SG_TIDAL_WHOLE_LINE_MIX_CANDIDATE_20261125.lean.txt` (68 lines). None is claimed to have passed Lean. The β-Jacobi backup is irrelevant to this proof path and is not imported.

## 1. Actual 2→3 finite-test adapter

`MatrixODE.twoIntoThree v = (v0,v1,0)` is an actual function, not a field of a test certificate. `principalTwo K = Matrix.of (fun i j => K i.castSucc j.castSucc)` is the actual first-two-coordinate block. No K symmetry or preservation of that two-plane by K is required.

The draft proves genuine componentwise `HasVDerivAt` for the embedding: the first two components use the original actual scalar derivatives; the third uses the derivative of the constant zero function. It proves actual continuity of the embedding and zero at the zero vector. These consume the existing true six-test derivative, true cutoff endpoint identities and true derivative continuity.

The exact bilinear identity is

`tidalPair K (ιv) (ιw) (ιp) (ιq) = tidalPair (principalTwo K) v w p q`.

This is proved by expanding the actual `Fin 3`/`Fin 2` dot products and matrix-vector products. The third component of Kιv may be nonzero; it is multiplied by the third component of ιw, which is zero. Thus the proof DOES NOT assume an invariant 2D Jacobi subsystem. The subsequent theorem integrates pointwise equality in each original entry to obtain

`finiteTidalMatrix K (ι∘φ) (ι∘φ′) a b = finiteTidalMatrix (principalTwo∘K) φ φ′ a b`.

Neither matrix is redefined as a transported matrix. This pure identity holds for the total integral operators; it does not by itself assert integrability. The actual C² consumer supplies a real full THREE-dimensional unit normal parallel frame and actual smooth tests, so the existing finite-matrix criterion independently proves the needed local continuity/integrability before interpreting the negative quadratic form as a true negative index.

`c2_timelike_pair_of_tidalSixMatrix_principal_neg` takes dimension4, a real full 3-normal timelike frame along actual γ/I, a<b, `[a,b]⊆I`, globally prescribed χ∞ with χ0=χ1=0, ω and genuine principal-block six-matrix negativity. It embeds those exact six tests and calls existing `c2_timelike_pair_of_finiteTidalMatrix_neg`. Its output is `∃t∈Ioc a b, S.IsConjugateAlong γ I a t`, with the SAME S, γ and ORIGINAL I. No J or Jacobi provider is input; existing `point_source.1` constructs the full 3D Jacobi system and the actual resulting nonzero field.

No claim of six-dimensional linear independence is added for arbitrary χ/ω. Independence is unnecessary for a sufficient negative finite-matrix criterion; the already proved fixed nondegenerate preset can be substituted separately.

## 2. Complete mixed line → original ALL maximal conjugacy

`negSixTimelike_pair` and `negSixNull_pair` consume the actual transparent negative-six predicates from the earlier candidate. The former unfolds `timelikeScreenTwoTidal` and the new `principalTwo`, identifies the SAME actual K block, and uses the new adapter; the latter directly calls existing `c2_null_pair_of_tidalSixMatrix_neg`.

`allCausalGeodesicsConjugate_of_complete_mix` takes only actual S, χ∞/endpoint identities, the candidate `WholeLineMix S χ ω`, actual causal completeness and the ORIGINAL all-maximal HP antisymmetrized genericity. It begins with arbitrary actual maximal G/D and original future nonzero causal velocity on D. It derives `D=univ` by applying the ACTUAL completeness hypothesis to THAT G/D; the theorem never presupposes the domain is ℝ.

The actual geodesic's velocity norm is constant. In the TL case q<0 and μ=sqrt(−q)>0; Γ(s)=G(μ⁻¹s) is an actual same-S geodesic on ℝ. The code computes its actual velocity, actual norm −1, and actual future cone from the proved positive-scaling cone dictionary. WholeLineMix is applied DIRECTLY to Γ. The scalar branch invokes the earlier actual C² scalar/HP wrapper, which constructs actual frames/Jacobi through SG31Focus. The matrix branch invokes the new full-3-normal adapter. Both branches output an actual conjugate pair on Γ.

The already proved `conjugateScaleProps` with POSITIVE μ then pulls the actual pair back along Γ(μt)=G(t), producing endpoints a/μ<b/μ and an actual same-G pair. The existing theorem preserves the real nonzero INITIAL covariant derivative. No β affine wrapper, negative-α terminal-derivative argument, arbitrary point-source provider or complete-domain assumption is introduced. Global HP genericity legitimately applies to Γ because an actual complete geodesic is maximal; the code does not silently choose a generic point that survives an unproved normalization.

In the null case the constant norm is zero. WholeLineMix acts on the SAME G; either the actual scalar HP wrapper or the actual finite-six criterion gives a pair. The resulting original `C2AllCausalGeodesicsConjugate` is a THEOREM OUTPUT, not an input field of N.

## 3. Only the compact geometric branch

`compact_notCausallyComplete_mix` takes the actual SAME-S `C2EmbeddedCompactSpacelikeHypersurface` DΣ, actual chronology, original all-maximal HP genericity and the actual mixed curvature condition/cutoff. Under a completeness reductio it derives original ALL-maximal conjugacy above and invokes the already proved `DΣ.contradiction_of_HP`. It does not impose any additional normal/cone budget on this branch.

`compact_finiteAffineEndpoint_mix` calls existing `c2_exists_incomplete_end`. It returns an actual maximal G with its actual maximal D, all original future nonzero causal velocity quantifiers, and a finite UNATTAINED upper OR lower endpoint (`IsLUB D T ∧∀t∈D,t<T`, or `IsGLB D T∧∀t∈D,T<t`). It does not turn this two-sided alternative into a future-only claim.

No GH, Cauchy surface, noncompact Cauchy hypothesis, extra global core, conjugacy provider or endpoint provider is added. Four-dimensionality, Hausdorff/second-countable smooth-atlas carrier and the actual LorentzSpacetimeC2 structure remain explicit ambient assumptions. The theorem does not construct a connected G2 model or test-family witnesses.

## Production order and remaining obligations

A potential validation order is the earlier scalar bridge; earlier WholeLineMix candidate; this independent TL embedding; this compact assembly. The second and fourth depend on the candidate names but are not production declarations yet. Actual compiler failures must be logged and repaired under new exclusive run tags by root; no receipt from Stage34/35 verifies these txt bytes.

If these drafts pass, they close the advertised small complete-line algebra/compact assembly gap; they DO NOT freeze full branch-indexed N, prove Old/New⇒all three branch budgets, or finish G3. The trapped-surface branch still needs actual Robin/shape boundary focal criteria and post-emission focusing; the cone branch still needs the original ALL generators and anchored source/post-emission budget. Actual time-dual N wrappers remain separate. A whole-line negative matrix or arbitrary point-pair does not replace these requirements.

Old/New⇒WholeLineMix remains the earlier scalar-left implication, with NO NCC extracted from NewFixed. G2 must still prove the selected complete-line universal alternatives on its SAME final connected/gated model with actual nonempty TL/null families. Single-line fixed-direction positivity and negative rotating six matrix do not suffice. New combined finalV and the total goal remain OPEN.
