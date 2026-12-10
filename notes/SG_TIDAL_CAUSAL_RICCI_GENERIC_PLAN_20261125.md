# Next actual genericity block — plan only, NOT COMPILED

This is independent of the completed Stage26 single-line matrix/conjugacy block. It does not assert ALL H/N or a final restricted instance.

Target: in an actual four-dimensional C² Lorentz metric, any nonzero causal v with actual Ric(v,v)≠0 is generic in the original HP normalized antisymmetric tensor. In the actual negative-causal-Ricci region this applies at every point, so subsequent carrier restrictions can prove the ALL-maximal-geodesic genericity premise instead of assuming a genericity field.

Actual source APIs read:

- `SG31Generic`: `tidalFormC2`, `genTensorC2`, `IsGenericVecC2`; actual tangent-slot vanishing `tidalFormC2_self_left`, `_self_right`, actual symmetry and scaling; `isGenericVecC2_iff` (nonzero transverse form); `isGenericVecC2_iff_null`; actual `ricci_smul_smul`.
- `LorentzFrameAlg`: `FormAlg.exists_null_frame` from actual IsLorentzian, v≠0/null and dimension4, and the actual C² pointwise `ricci_null` trace. No external screen existence assumption is required.
- `C2HPGenericAntisym`: `hpIsGenericVecAntisym_iff hx v` identifies the original normalized antisymmetric tensor with `IsGenericVecC2`; use this actual dictionary, preserving all time directions.

A short non-null route avoids introducing a normalization scale. If b(v,v)≠0, evaluate the real genTensor at (v,a,b,v): tangent-slot tidal terms vanish, leaving b(v,v)²·tidalForm(a,b). Thus non-genericity forces the entire tidal form zero. Nondegeneracy of actual g makes `riemOp x v v` the zero linear map; its actual trace Ric(v,v) is zero, contradicting the premise. Inspect the exact genTensor slot order/sign before coding; only nonvanishing is needed.

For the null case construct an actual null companion/screen via FormAlg.exists_null_frame with two screen directions. If no generic screen entry is nonzero then each diagonal tidal entry is zero; the actual `ricci_null` trace is zero, contradiction. Combine by b(v,v)=0 or b(v,v)<0 for causal v. The non-null argument may in fact work for any non-null vector, but final public causal statement should retain a clear actual-causal scope.

Subsequent global use must preserve actual domains: restrict the same actual metric to an explicitly open subset of Good, construct the new own carrier/time field, use actual restriction tensor equalities to prove the pointwise negative Ricci property, then choose a real t in each maximal geodesic's actual nonempty D and apply the pointwise theorem to its actual nonzero causal velocity. No D=R or completeness is needed for this genericity step. Completeness/gate quantifiers and N remain separate open obligations.

Chronology after domain restriction also needs a real finite-curve dictionary/consumer. The raw inclusion sends every new-carrier point to the original Tube carrier with the same E4 coordinates; whole coordinate functions, their derivatives and actual cones agree. Transfer the actual finite PW/PWC2 curve constructors and use the already proved prototype chronology. Do not infer chronology merely from the word restriction, or transfer maximality on proper D without the existing same-I/image proofs.
