# G3 native scalar Robin trace budget — NOT COMPILED

2026-11-25. Notes-only: no Lean/lake/validator/source/root/audit/scripts/HEAD/old-receipt writes, no subagents. The old N-quantifier design is unchanged; FULL N remains UNFROZEN. These three new drafts are excluded from Stage35/36 verification until root compiles copied production modules under fresh tags.

## Existing exact mathematical interface — reuse, do not re-prove

`MatrixODE.ForwardHalfPlateauAverage.plateauFocusingBudget` (`PlateauBudget.lean:287`) already proves, for EVERY start a and EVERY θ<0,

`∃R>0, indexCost d ρ a R < −θ`.

It requires the original forward-half ε/R₀/ALL-large-R condition at a, not NCC and not L1. `TwoSidedHalfPlateauAverage ρ` supplies it by its FIRST projection; the second projection supplies the reversed direction separately. The existing proof chooses c=−θ>0, ε=c/4 and the half-average threshold R₀, an already proved bound M on the UNIVERSAL plateau derivative, then explicitly

`R=max R₀ (8*d*M²/c+1)`; for d=2 this is `max R₀ (16*M²/c+1)`.

Thus the cutoff FAMILY `f(t)=plateau((t−a)/R)` is prescribed independently of any Jacobi field. R may depend on the original existential average threshold and θ; this is not a uniform bound over directions and not a computed numerical focusing time.

The exact cost is `indexCost d ρ a R = d*∫_a^(a+2R) bumpAt′² − halfQ ρ a R`. `sum_indexForm_half_eq_indexCost` gives the ORIGINAL finite-integral trace identity. `neg_theta_le_indexCost`, `exists_det_zero_of_indexCost` and `exists_det_zero_of_plateauBudget` already preserve the initial Robin boundary via actual Picone, without a pointwise Ricci lower bound.

## Draft 1: explicit smooth f, actual derivative, genuine finite integration

`SG_TIDAL_SMOOTH_ROBIN_TRACE_BUDGET_20261125.lean.txt`: 86 lines, 4 public candidates. Suggested production `MatrixODE/SmoothRobinTraceBudget.lean`.

It reuses the already proved `AverageControls.contDiff_plateau_smooth` (actual C∞ plateau built from smoothTransition), `TidalVanish.hasDerivAt_bumpAt`, and actual continuity of `bumpAt′`. It proves finite `IntervalIntegrable` of the density FIRST, using continuous ρ and continuous actual f/f′, then equality of the requested integral and the existing `indexCost 2`.

The main conclusion is: for every a and θ₀<0 there exists R>0, b=a+2R>a, with actual globally C∞ f=bumpAt a R, actual f(a)=1, f(b)=0, genuine finite-interval integrability, and

`∫_a^b [2*(deriv f)² − ρ*f²] + θ₀ < 0`.

No integral over the whole line is evaluated and no nonintegrable total integral is treated as zero. The existing `bumpAt_eq_zero` additionally proves f vanishes outside `[a−2R,a+2R]`; the draft needs only its actual right endpoint. The existence uses ONLY the original native budget theorem, not a new asymptotic argument.

The final algebraic wrapper uses actual K:ℝ→Matrix(Fin2)(Fin2) and actual B₀. The exact trace identity plus tr B₀<0 and the half average for tr K yields one of the TWO coordinate trial fields with `I(f e_i)+B₀ii<0`. No 2D invariant Jacobi subspace or symmetry of B₀ is needed for this trace algebra. Geometric Robin data DOES need actual symmetry, supplied separately by B₀=χ.

## Draft 2: pure future-null curvature budget, not full N

`SG_TIDAL_C2_FUTURE_NULL_PLATEAU_BUDGET_20261125.lean.txt`: 41 lines, 4 public candidates. Suggested production `Geometry/C2FutureNullPlateauBudget.lean`; depends on the earlier scalar bridge draft under its proposed module name.

`C2FutureNullPlateauBudget S` explicitly quantifies every ACTUAL complete future nonzero null γ, every a and every θ₀<0, concluding exactly `PlateauFocusingBudget 2 (S.ricA γ) a θ₀`. It contains only ACTUAL finite curvature integrals, no frame/Jacobi/focal/allConj/exit/core/incomplete/endpoint field. Actual complete C² null Ricci is continuous by the earlier actual-frame/trace theorem; finite-interval integrability is therefore a theorem about the actual metric, not an undefined regularity field.

The implication from actual C² null half averages is a direct call to `.1.plateauFocusingBudget`. Smooth NewFixed lowers to the SAME X/atlas/metric/curve/Ricci C² scalar inputs via the earlier actual dictionary, then gives this budget. OldFixed uses the already proved Old→New. NewFixed still has NO NCC field.

For compact embedded hypersurface data, boundary budget remains True. Future trapped-surface and future-cone directions use S's budget; past data use revC2 S's budget. The delivered type does NOT silently infer the latter from the former: actual time-dual budget/OldNew bridges are still pending, with old two-sided-half and actual reversal dictionaries available. It does NOT strengthen N to test every merely future-complete normal: the complete-line condition is triggered only after the actual maximal domain is proved univ under the completeness reductio.

## Draft 3: same actual surface-normal Jacobi fields → focal combination

`SG_TIDAL_C2_NORMAL_PLATEAU_FOCAL_20261125.lean.txt`: 109 lines, 2 public candidates. Suggested production `Geometry/C2NormalPlateauFocal.lean`. It depends only on existing `SG32Bridge` and `PlateauBudget`, not on the unfrozen new N.

The first compatibility theorem accepts actual `IsNullNormalSurfaceAt`, actual orthonormal tangent basis and actual `IsSurfaceJacobi` family J for that SAME surface/normal/initial point, the actual-domain condition `Ici 0⊆normalDom`, and a native budget for the SAME actual Ricci and actual expansion. This hJ is a legitimate compatibility input, not a field of the curvature condition. It uses the proved actual adapted-frame existence and `b0EqChi` to obtain A(0)=Id, P(0)=χ, χ symmetric, θ(A,P)(0)=actual expansion, and actual whole-domain perpendicularity. The TRUE `A′=P`, `P′=−K A` equations come from actual C² Jacobi fields; K is actual tidalA and trK=actualRic on the tested window.

`indexCost_congr` is applied only on the actual closed window inside the original normalDom. Actual K continuity follows from actual C² curvature and the actual parallel frame. Existing native `exists_det_zero_of_indexCost` then gives det A(b)=0 for 0<b≤2R in the ORIGINAL domain. A genuine nonzero matrix kernel coefficient c, actual `screen_components_zero`, and actual Lorentz `null_expand` prove

`Σ_j c_j J_j(b) = β * normalGeo′(b)`.

These are the SAME actual surface-normal Jacobi fields, including any longitudinal initial derivative; the proof does not replace them by point-source data or assume the screen is an invariant Riemannian subsystem. Consequently the output has exactly the actual focal-combination input used by `SG34Bridge.surfaceFocalScreen`/`surfaceFocalIndex`.

The second theorem ELIMINATES external J: it constructs J by the already proved actual C² global IVP with initial values `surfTan σ u₀ (u_j)` and initial covariant derivatives `nullWeingarten S σ ℓ u₀ (u_j)`, proves `IsSurfaceJacobi`, and invokes the first theorem. `SG32Bridge.nullNormalVariation` already identifies these same actual initial-data Jacobi fields with the genuine normal variation on every compact tested segment; no provider is added to N.

Compilation risk, not a mathematical claim: aliases A/P/K/γ/I and the final explicit β coefficient may need explicit `change`/`dsimp` or the same `set β := ...` step used in the already compiled SG31Budget null_expand proof. Drafts are NOT COMPILED; root must record and repair actual failures in new production runs rather than changing these historical txt bytes.

## Exact remaining geometry and global obligations

The matrix Robin trace→detzero interface is ALREADY proved. The new actual C² normal wrapper is supplied as a concrete candidate, still unverified. A general negative Robin SIX-matrix→detzero consumer would require the actual boundary quadratic identity and frame/representative compatibility; it is not needed for the scalar-left implication and is not claimed by these drafts.

After compilation, the normal combination must be packaged into the existing actual focal-time certificate, then passed to the already proved post-focal timelike connector/IFut-exit consumers. Pointwise R/b existence is not a uniform bound: compact propagation still uses actual exit openness, true finite-time geodesic flow and the compact actual normalized normal-direction total space. No regularity/compactness/core field may replace that work.

The cone consumer needs its ORIGINAL source Jacobi fields at the cone vertex, actual nondegenerate screen tensor and negative expansion at the trigger start a. Apply the same native budget at a to that ORIGINAL A/P, use zero Wronskian propagated from the source, then detzero must be converted to conjugacy with the ORIGINAL cone vertex. An arbitrary point-pair or surface focal combination is not that anchored conclusion. Its C² exact-plateau wrapper and time dual remain OPEN; old SG31Budget/SG31Conj reconstruction APIs can be reused after replacing only the matrix focusing call.

All uses of complete future-null test budgets must derive the actual maximal D=univ from the completeness reductio and actual maximal/future-null facts. The normal compatibility theorem's `Ici 0⊆normalDom` is an explicit geometric-domain assumption, not a claim that all future-complete normals belong to the full-line test family. No GH or noncompact Cauchy premise is added. Full N, G2 ALL-line estimates/witness, all geometry branches/duals and final V remain OPEN.
