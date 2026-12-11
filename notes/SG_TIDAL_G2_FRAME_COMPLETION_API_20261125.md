# Prescribed two-screen completion and positive affine NegSix — NOT COMPILED

2026-11-25. Notes-only mathematical candidate: **265 lines / 14 public syntactic candidates**. [Source](SG_TIDAL_G2_FRAME_COMPLETION_20261125.lean.txt). Suggested production `Geometry/G2FrameCompletion.lean`. Every import is an existing production source; this candidate itself has not been compiled. No Lean/lake/build/compiler/validator, production/root/audit/scripts/HEAD/git/goal operation, or external message was performed. Byte records are not proof receipts.

Exact APIs read: actual `C2AlongFrame.transport_nullFrame` / `transport_timelikeFrame`, actual `C2Along.IsParallelAlong.eqOn`, actual `LorentzFrameAlg.exists_orthonormal_perp_timelike` / `timelike_expand`, actual C2 preferred-chart time field / future cone definitions, actual `C2AffineNullFrame.IsParallelAlong.comp_affine'` / `tidalA_comp_affine`, actual `C2SixAffineInvariant.tidalSixMatrix_comp_affine_pos`, pure `TidalSixAffinePositive`, literal G3 `NegSixNull` / `NegSixTimelike`, and Mathlib `CrossProduct.dot_self_cross`, `dot_cross_self`, `cross_dot_cross`.

## Null partner keeps the already chosen actual screens

For the actual pointwise bilinear metric b, the given actual orthonormal pair E0/E1 is retained. Define

`u=T−b(T,E0)E0−b(T,E1)E1`, `κ=−b(T,k)`,

`l=u/κ+(b(u,u)/(2κ²)) k`.

`nullPartner_spec` derives κ>0, b(l,l)=0, b(k,l)=−1 and b(l,Ei)=0. It uses the actual null tangent, given actual screen pairings, symmetry and negative future pairing. The formula's algebra does not need an additional timelikeness assumption on T; in the actual geometric consumer T is literally the already constructed `S.timeVecC2` field, which is timelike by the spacetime structure, and κ>0 is supplied by the actual future cone condition at that point.

`complete_null_preserving_two` invokes actual `transport_nullFrame` with this constructed l and the same prescribed initial screens. Actual global parallel-IVP uniqueness identifies its transported screens with the two already chosen actual global parallel fields, everywhere on the original complete curve. It outputs a true full null frame with exactly those two fields. No newly chosen unrelated screen is substituted.

## Original unit timelike completion uses finite scalar coordinates

`extend_two_unit_timelike` constructs an actual orthonormal three-normal basis n from the metric's actual Lorentz signature and original unit tangent. It writes the given E0/E1 in that actual normal basis using `timelike_expand`. Their scalar coordinates u,v are literal functions `Fin 3→ℝ` with

`u·u=v·v=1, u·v=0`.

The third coordinate vector is `u cross v`; actual finite-coordinate cross identities give unit norm and perpendicularity. `synth_pair` transfers these scalar dot products back through the actual b-orthonormal normal basis. The result is an actual three-normal basis beginning with the prescribed E0/E1. The ambient E is never assigned an Euclidean inner product, and its Pi norm is never identified with edot.

`complete_unit_timelike_preserving_two` transports this initial full frame on the ORIGINAL unit timelike curve. Actual parallel-IVP uniqueness retains the first two prescribed actual global fields. No continuity of the third normal as timelike data approach null data is needed.

## Normalize only the parallel pair and actual curvature

`two_parallel_normalized` pulls back only the actual parallel pair under `γhat(s)=γorig(λs+t₀)`, using the existing actual covariant derivative affine theorem. `original_unit_normalized_norm` records the exact norm `−λ²`. There is no `IsTimelikeFrameAlong` construction on γhat.

`six_matrix_normalized` combines the actual curvature identity

`Khat(s)=λ² Korig(λs+t₀)`

with the already proved pure finite-six integral substitution, obtaining

`Mhat[χ,A,B,ω]=λ Morig[χ,λA+t₀,λB+t₀,ω]`.

The cutoff, dimensionless frequency and coefficient vector are unchanged. `same_coefficients_negative_original` transfers negativity of the SAME c through λ>0. No reflection or coefficient congruence is introduced.

The last two intermediate consumers construct literal `G3WholeLine.NegSixNull` or `NegSixTimelike` on the ORIGINAL curve. The null consumer retains the given two parallel fields. The timelike consumer constructs the full3 frame and identifies its first actual 2×2 principal tidal block with the given two-field tidal matrix. It requires no Riemann-invariant two-plane. This is exactly the existing two-test/full-three branch used by `NegSixTimelike`; no Jacobi or conjugate data are supplied.

## Inputs that still must be discharged in the final ALL-line construction

The normalized negative-matrix hypothesis of these last two intermediate lemmas is an actual analytic intermediate result. It must be discharged by the produced reference flow, the actual initial-screen lift, true cap separation, and actual common-window uniqueness. It is not permitted as a field of N or a final spacetime witness.

For each prescribed original complete line, the final assembly must still:

1. establish the gated-to-parent raw curve, actual velocity, Γ and Riem dictionaries and its true normalized initial x,w;
2. use the constructed initial lift/open neighborhood and the actual endpoint-cap separation;
3. obtain the actual original parallel fields from the global IVP and pull them back;
4. identify their normalized pack with the augmented family on the legitimate tested interval, then transfer the actual metric contraction and original-six integrals by interval congruence;
5. apply one of these original-curve NegSix consumers with the original preset χ/ω/c.

Root must compile this candidate, especially finite-coordinate bilinear sum simplification, Fin3 cases and actual b aliases in transport calls. No ALL-N or strict-G2 instance, smooth HFixed bridge, final assembly, or final validation receipt is claimed.

Adjacent `.sha256` and `...READBACK_20261125.json` record exact bytes and actual notes-only readback only.
