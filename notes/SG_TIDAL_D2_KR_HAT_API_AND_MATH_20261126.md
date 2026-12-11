# D2 KR3.3 original shifted hats: mathematical/API handoff

2026-11-26. **NOTCOMPILED / mathematical proof draft only**. Author is the independent Stage46 reviewer, but is the AUTHOR of these new KR drafts; their eventual production result requires a separate review. No Lean/lake/validator/scanner, no production/audit/root/scripts/HEAD modification occurred in this task. The original frozen 23-row D2 scope is retained; this draft does not close all D2 or provide the new final V.

The current active proposed import order is KRHatFTC → KRHatSelection → RadialWarpKRFailure → RadialWarpKRPhysicalIndex. The first two files retain their original names; actual R3 and physical R2 supersede earlier notes-only revisions without changing/deleting them. Proposed imports naming these new modules will not resolve until root installs the corresponding sources. Hashes below are notes-byte seals, not kernel acceptance.

| Active notes file | Lines | SHA-256 |
|---|---:|---|
| `notes/SG_TIDAL_D2_KR_HAT_FTC_DRAFT_20261126.lean.txt` | 277 | `9ba5b29471f5cd2cdf6502fde4196b7658c90b4801c215452d8296bda3f54004` |
| `notes/SG_TIDAL_D2_KR_HAT_SELECTION_DRAFT_20261126.lean.txt` | 206 | `025bf61cb516173067c729e871d323b6ffeb5fc79313f7aa7e6021fa3b966b34` |
| `notes/SG_TIDAL_D2_KR_ACTUAL_PARALLEL_R3_DRAFT_20261126.lean.txt` | 313 | `72e35c8049112602d1bfa50461b32c407087e7fce4a0d3d886d8850ea6690eb8` |
| `notes/SG_TIDAL_D2_KR_PHYSICAL_INDEX_R2_DRAFT_20261126.lean.txt` | 99 | `ff4f0837610816c03c2cc53ac9ec8cf8b8f16c923337fa750eb549104d8d4ad9` |

The full active bundle is 895 lines. Every mathematical lemma has a proof body attempt. Unknown Lean elaboration, tactics, aliases and instance details are expected to be resolved by root's unique compiler. There is no claim that these notes already have actual types, standard-three-axiom receipts or a successful build.

## Original predicate and object

Primary: `sources/KannarRacz1992_tidal_20261124.pdf`, SHA `c109e613fbbd9977992746373ea785f99fda9cde13c10573352414bddd7ac1c2`. Original PDF3=printed2843 and PDF4=printed2844 were visually read; PDF4 was re-viewed for this handoff. Lemma3.1 fixes shifted endpoints, and Proposition3.3 allows `0<δ≤(t2−t1)/2` and `∫[t1,t2] k≥2/δ`, including equality. The sign neighborhoods are the CLOSED `[t1−δ,t1+δ]` and `[t2−δ,t2+δ]`, separately. The expanded segment must be contained in the original finite `[a,b]`.

The comparison is fixed to the already specified SAME `G2Strict.spacetime`, SAME original initial carrier, and its actual complete `negativeNullLine`. It addresses the null local criterion Prop3.3 along this actual line. It does not assert that no other geodesic in the spacetime satisfies Prop3.3, that this line has no conjugate points, or that the local proposition itself is a global singularity theorem. The existing actual conjugate pair on the same line comes from a changing matrix direction; strict positivity in every ONE fixed parallel direction is consistent with it.

The final segment wrapper quantifies over arbitrary fields `V` parallel on the actual ORIGINAL `[a,b]`, with actual `g(k,V)=0` and actual `g(V,V)=1` only there. No premise that the field was already parallel on all ℝ, and no extension provider, is required. The auxiliary whole-line wrapper remains available. The vector may have a null-tangent component; it is not required to lie in a selected invariant two-plane. The unit condition is Lorentzian, unrelated to the ambient Pi norm.

## Why the original endpoints matter

For the left ramp set

`Γ(A)=∫[A,A+δ] ((t−A)/δ)² k(t)dt − ∫[t1,A+δ] k(t)dt`.

If `k≥0` on the original left sign neighborhood, `Γ(t1−δ)≥0` and `Γ(t1)≤0`; the nonpositive case is obtained by applying this to `−k`. Continuity is proved using the primitives `F_n(x)=∫[0,x]t^n k(t)dt`, n=0,1,2, so only continuity of k is needed. IVT gives `A∈[t1−δ,t1]` with Γ(A)=0. Reflection of the argument gives `D∈[t2,t2+δ]` with

`∫[D−δ,D] ((D−t)/δ)² k(t)dt = ∫[D−δ,t2] k(t)dt`.

The actual chosen hat has branches `(t−A)/δ`, `1`, `(D−t)/δ` on `[A,A+δ]`, `[A+δ,D−δ]`, `[D−δ,D]`; outside it is zero. Its global clamp formula is continuous and agrees with these branches. The boundary values match, but the derivatives at knots need not exist. Since `A+δ≤D−δ`, the middle interval may have zero length, which is precisely the δ equality case.

The selected identities telescope the full weighted curvature to `∫[t1,t2]k`. Linear-ramp derivative energy is exactly `2/δ`. Thus ORIGINAL KR data imply `Q_hat=2/δ−∫[t1,t2]k≤0`, with the hat support still contained in `[a,b]`. Fixing the outer endpoints A=t1−δ and D=t2+δ would not establish this identity when either sign neighborhood has negative curvature; the draft never makes that replacement.

## Finite FTC/Picone and strict actual positivity

The existing `ScalarPicone` identity is used separately on each smooth extension. The primitive flux is `(u′/u)f²`; there are no endpoint-zero assumptions on an individual cell. Summing the three actual finite FTC inequalities cancels the TWO interface fluxes because function VALUES agree. This argument neither differentiates a kink nor assumes matching branch derivatives. It also handles a zero-length middle cell.

The explicit rotating supersolution gives residual ratio at least `2/161>0` for the fixed scalar rotating potential. Only its nonnegativity is needed in the three-cell comparison. With the actual preset pulse partition a²+b²=1 and aa′+bb′=0, the algebraic IMS identity is

`v²−[a² k−(a′²+b′²)] f² = [(a′f+av)²−k(af)²] +(b′f+bv)²`.

Picone for `af` and the nonnegative flat term for `bf` yield pulse-index nonnegativity. The same actual curvature is `K_actual=K_pulse−R_actual Id`, with `R_actual(s)>0` already proved from the actual controlled metric (collar and exterior included). Subtracting R adds `Σ_cells ∫R_actual f²`. The LEFT ramp has positive length δ and is strictly positive in its interior, so this added integral is strictly positive. No global constant lower bound on R or annular acceleration hypothesis is supplied. Continuity of R is derived from the continuous actual K and pulse trace; it is exported in actual R3 for the physical companion.

Consequently `Q_actual_hat>0` for every legal shifted hat, including zero middle length; this contradicts the exact original selected-hat `Q≤0` at the non-strict KR threshold. This is a genuine strict comparison at the equality case, not an argument that only excludes `∫k>2/δ`.

## Arbitrary actual E and physical index dictionary

Use the existing actual parallel null frame `(k,n,e0,e1)` on this same complete line. For a field parallel only on `[a,b]`, the actual coordinate derivatives satisfy

`d/ds g(e_i,V)=g(e_i,D_sV)=0`.

At the endpoints the genuine HasDerivAt hypotheses give continuity. `constant_of_has_deriv_right_zero` therefore gives constant coordinates on the entire CLOSED interval, so no global field extension is smuggled in. The genuine quotient form `NullScreenQuotient.pairing_eq_coordinates` yields `c·c=g(V,V)=1`. Pointwise null decomposition and actual Riemann tangent annihilation give

`g(V,R(V,k)k)=c·K_actual c`.

This includes any allowed k-component of V. The existing unit-circle exhaustion chooses a single φ, so the actual potential equals the explicit shifted pulse scalar with the same positive actual R on all of `[a,b]`. A dedicated `KR33Trigger_transfer` moves the original closed sign guards and actual finite integral under this interval equality. It never assumes equality of unrelated whole-line functions.

The physical companion exposes genuine `S.indexDensity` and `S.indexForm` on each branch. Actual `covDA_fsmul` gives `D(f_i V)=f_i′ V`; actual unit norm and bilinearity give derivative energy `(f_i′)²`, and actual Riem linearity gives curvature `(f_i)² k_V`. Thus the sum of the THREE actual covariant index integrals equals `hatIndex`. `actual_segment_hat_physical_positive` proves the requested strict physical Q on the finite original segment. Because the hat is continuous and piecewise C1, this sum is the original piecewise-smooth index form. No claim of C∞ or global C1 smoothness is made at its knots. If a consumer insists on a single integral using the global `deriv hat`, an additional a.e.-away-from-four-knots rewriting is required; the draft does not conceal this optional representation step.

## Existing source APIs bound by snapshot

- `MatrixODE/ScalarPicone.lean`: actual flux derivative, algebraic identity and finite interval coercivity.
- `MatrixODE/RotatingFixedIndex.lean`: explicit positive rotating supersolution residual and exhaustive fixed unit direction φ.
- `MatrixODE/RotatingFinitePulse.lean`: preset smooth pulse partition and its derivative identities; no new partition provider.
- `Geometry/C2NullScreenDerivative.lean`, `C2NullScreenParallel.lean`: actual coordinate derivative and quotient parallelism; existing interval mean-value pattern is reused.
- `Geometry/NullScreenQuotient.lean`: genuine Submodule quotient pairing, not a frame-compression definition alone.
- `Geometry/C2AlongFrame.lean`, `C2AlongLocal.lean`: actual null expansion and Riem tangent annihilation.
- `Geometry/RadialWarpCanonicalGlobalTidal.lean`: actual computed K and `canonicalEffectiveR_pos`.
- `Geometry/RadialWarpCanonicalFixedIndex.lean`: actual whole-line K continuity and prior smooth-test fixed-direction comparison; the new proof does not apply its smooth-test theorem directly to a kinked hat.
- `Geometry/RadialWarpRestrictedNullFrame.lean` and `RadialWarpG2StrictInstance.lean`: actual same-carrier frame/tidal restriction and fixed complete line.
- `Geometry/C2ConjIndex.lean`, `C2RadialDefs.lean`: actual covariant scalar product rule and original index form.

Only cached Mathlib sources/oleans were consulted: IntermediateValue, Calculus/MeanValue and IntervalIntegral/{Basic,FundThmCalculus}. All four corresponding oleans existed at the read; no new Mathlib build/import execution was done.

## Promotion boundary and still-open work

Root should promote/compile the active four files in order, preserve real first-failure receipts and repair ordinary API/elaboration issues without weakening the original finite-segment field or closed-endpoint guards. In particular actual R3 removes two unused implicit curve binders from the earlier author draft, adds the finite closed-segment wrapper, and makes actualR_continuous public for the physical companion; these are all explicitly recorded notes revisions. Physical R2 removes an earlier nonworking private-API reference and uses the exported theorem directly. Earlier drafts are retained as NOTCOMPILED author history, not failures from a compiler.

This fixes one meaningful comparison row's planned mathematics. It is not an independent acceptance of the author's code, not an externally reviewed manuscript, not a proof of all other D2 rows, and not the new final V. General affine reparameterizations of this same line can be transported by the standard scale formula `k_new(t)=α²k(αt+β)` and the transformed ramp length; no new ALL-affine wrapper is claimed in this bundle. No result is transferred to Bounce or G1.

FG51-R retains the separately sealed M-versus-D(S) clarification `notes/SG_TIDAL_D2_FG51_R_DOMAIN_CLARIFICATION_20261126.md` (SHA738a25…). A complete M-ray that may leave D(S) is not silently used as a complete D(S)-ray. Normal/II, global Cauchy, quantum-input and remaining paper-by-paper tasks are not closed by this KR work.
