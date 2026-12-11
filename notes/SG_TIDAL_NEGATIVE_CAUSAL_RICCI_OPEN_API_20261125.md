# Actual negative-causal-Ricci region openness — minimal draft/API

2026-11-25 +08. **NOT COMPILED; explicitly outside Stage24 receipts.** No Lean/lake/validator/source scan or agent was run. Only new notes/logs were written; production/root/audit/scripts/HEAD/old files unchanged. HEAD read `0d2c2b81c570739711524a104d3003dda1a96cab`. Root must validate the proposed production module before using its declarations.

Draft `notes/SG_TIDAL_NEGATIVE_CAUSAL_RICCI_OPEN_20261125.lean.txt`: 108 lines, SHA `362a6c08fcfe7e70cbc6733d481f0a221553d8a5e49b27823c399c0830526173`. It supplies actual definitions/proposed proofs, not a printed type/axiom receipt. Reference SHA values are in the paired snapshot.

## Exact mathematical and type assumptions

Take actual `M : LorentzMetricC2 E` and only the existing `NormedAddCommGroup E`, `NormedSpace ℝ E`, `FiniteDimensional ℝ E` context. Define explicitly

`M.strictNegativeCausalRicciRegion = {x | x∈M.U ∧ ∀v:E, v≠0 → M.g x v v≤0 → M.ricci x v v<0}`.

This is an actual geometric region predicate, not a field asserting H/N, conjugacy or an endpoint. It includes actual domain membership. There is no extra actual-Ricci, joint-continuity or compactness provider hypothesis. The chosen unit sphere is for the **existing norm on E** (for E4, its existing Pi norm), not an invented Euclidean norm or an affine normalization. Finite dimension gives its genuine compactness. No nonempty unit-sphere or nonempty Good assumption is introduced; trivial/empty cases are handled by the same quantifiers.

For v≠0 set c=‖v‖⁻¹>0. `norm_smul_inv_norm (𝕜:=ℝ)` gives ‖c•v‖=1. The script explicitly proves actual bilinear metric homogeneity g(c•v,c•v)=c²g(v,v) using actual CLM maps. The existing **actual** `LorentzMetricC2.ricci_smul_smul` (`SG31Generic.lean:206`) gives Ric(c•v,c•v)=c²Ric(v,v); it is proved from the constructed curvature operator and trace. Because c²>0, both the causal inequality and strict Ricci sign pass in the correct direction. This proves the entire nonzero-vector predicate is equivalent to its restriction to the existing unit sphere. Zero vectors are not accidentally included.

## Actual joint continuity

`LorentzMetricC2.contDiffAt_g hx` (`C2Metric.lean:33`) comes from M's real C² metric field on the actual open U. Composing with fst and applying the actual bilinear form twice through `ContinuousAt.clm_apply` proves `(x,v)↦M.g x v v` ContinuousAt at every legal point. No continuity outside U is claimed.

The existing `M.continuousOn_ricci` (`C2Curvature.lean:93`) has **joint** type

`ContinuousOn (fun p:E×E×E => M.ricci p.1 p.2.1 p.2.2) (M.U ×ˢ univ)`.

At legal (x,v,v), actual openness of M.U×univ turns it into ContinuousAt. The explicit continuous diagonal map `(x,v)↦(x,v,v)` then proves joint diagonal Ricci continuity. This is stronger than continuity for a single fixed x or a chosen test curve, and exactly what the varying-cone argument requires.

## Compact varying-cone openness

The key actual mathlib API is `Topology/Compactness/Compact.lean:464`:

```lean
IsCompact.eventually_forall_of_forall_eventually
  (hK : IsCompact K)
  (hP : ∀y∈K, ∀ᶠz:X×Y in 𝓝(x₀,y), P z.1 z.2) :
  ∀ᶠx in 𝓝x₀, ∀y∈K, P x y
```

Here K is the actual compact `sphere (0:E) 1`, obtained by `isCompact_sphere` (`Topology/MetricSpace/ProperSpace.lean:47`) using the actual finite-dimensional proper-space instance. The draft uses the open point predicate

`0<M.g x v v ∨ M.ricci x v v<0`.

At a Good x and each unit v, either the actual g norm is strictly positive (the direction is not causal), or it is nonpositive and actual Good supplies strict negative Ricci. Joint actual g/Ric continuity and `ContinuousAt.eventually_lt` make that disjunction true near (x,v). Compactness uniformly gives an x-neighborhood where it holds for **every unit direction**. Intersecting with the genuine U-neighborhood preserves domain membership. Any new causal direction then cannot take the positive-g branch, so has strict negative actual Ricci. Unit normalization recovers all nonzero directions. Thus the cone is allowed to vary with x; no fixed-cone assumption or unproved stability of its generators is used.

An alternative exact API, not used in the script, is `isClosedMap_fst_of_compactSpace` in `Topology/Maps/Proper/Basic.lean:332`, with unit sphere as the compact second factor and the bad normalized set closed in U×sphere. The compact-uniform-neighborhood proof avoids constructing that closed projection explicitly and needs fewer subtype wrappers.

The actual smooth-metric consumer uses the already-proved `M.toC2_U`, `M.toC2_g`, `M.toC2_ricci` from `C2Bridge.lean`; these keep actual fields and actual constructed Ricci. It does not supply a new tensor or turn a general C² metric into a smooth metric.

## Integration boundary

Once actually compiled, this generic theorem can be applied to the fixed ControlledTube.metric. Stage24 actual all-axis and full same-carrier radius-one negative-causal-Ricci results are then genuine point-membership inputs; the present script does not silently assume them or construct a connected component. Good's nonempty/same-component/full compact-carrier retention, gates, complete-test inheritance and all prescribed Generic/N quantifiers remain separate proofs. This draft is not part of Stage24's verified 949 files, and it proves no L¹/negative-matrix/final G2 witness or finite affine endpoint.

Root still must validate namespace/implicit inference, the finite-dimensional ProperSpace instance, the compact-neighborhood API elaboration, and the actual function-pair composition wrappers. Those are script-validation risks, not proposed new geometric assumptions. There is no axiom or sorry placeholder in the draft.
