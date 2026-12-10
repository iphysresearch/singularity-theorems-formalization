# Same-S smooth HFixed bridge — precise remaining obligation

2026-11-25 +08. Read-only source comparison; no new Lean receipt or proved wrapper.
Stage39 proves original C² primary chronology, normalized ALL-maximal HP genericity and a SAME-carrier compact embedded hypersurface. It does not yet export `P07PlusSpec.HFixed (Gate.gateSpacetime ε)`.

The existing smooth fixed predicate remains unchanged:

`HFixed S = S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition`.

1. Chronology already has the exact SAME-S dictionary `LorentzSpacetime.toC2_isChronological_iff` (`C2CausalSmoothBridge.lean:98`); original primary C² chronology enters through the proved `c2_hpIsChronological_iff`.
2. Maximal G/D is preserved by `toC2_isMaximal_iff` (`C2SpacetimeBridge.lean:40`), and causal velocities by the actual smooth↔C² dictionaries. Original genericity uses the same quadruple HP tensor: compare `ClassicalFocusing.lean:63` (tidalForm/genTensor/IsGenericVec) with `SG31Spec.lean:79` (tidalFormC2/genTensorC2/IsGenericVecC2/IsGenericAtC2). Prove the explicit point-tensor and ALL-maximal generic equivalences on the SAME metric/G/D, then consume `c2_hpCausalGenericAntisym_iff`. No focusing or Ricci provider is required.
3. A general C² embedded hypersurface does **not** by itself supply the old smooth patch. `SpacelikePatch.lean:88` requires `ContDiffOn ℝ ⊤ φ V`, whereas `C2EmbeddedCompactSpacelikeHypersurface` (`C2HP1970Statement.lean:56`) stores C² local graphs. Do not declare a false generic C²⇒C∞ bridge or add an undefined smoothness field.
4. For the concrete SAME S³ there is enough proved regularity: `SphereRawGraph.rawGraph_contDiffAt` and `rawGraph_contDiffOn` (`SphereRawGraph.lean:94,110`) are C∞ on the true graph domain. `RadialWarpRestrictedEmbeddedSlice.embeddedUnitSlice` already supplies the SAME carrier, hemisphere graph, inverse projection, compactness/nonemptiness and actual spacelike derivative. Build the old `SpacelikePatch` from those actual graphs and actual ambient open-subtype charts; transport its parameter space from Pi `Fin 3 → ℝ` to the required `EuclideanSpace ℝ (Fin 3)` using the actual continuous-linear equivalence. Prove image, target membership and actual derivative/metric compatibility; no new hypothesis remains in the concrete wrapper.
5. The proposed final concrete export is `∀ ε : ℝ, P07PlusSpec.HFixed (Gate.gateSpacetime ε)`. Positive ε is additionally required for the two complete families, not silently used to infer the ALL-line curvature N.

All steps above that are not already named production dictionaries remain OPEN until compiled, rooted and audited. The frozen C² five-branch N and its conditional theorem are unchanged. Even after this smooth H wrapper is proved, ALL N and the global strict counterexample remain separate obligations.
