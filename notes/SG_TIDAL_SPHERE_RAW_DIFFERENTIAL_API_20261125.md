# Stage21 pure graph differential consumers

2026-11-25 +08. **NOT COMPILED.** This is a notes-only proposed script, read against the current production WIP source, without running Lean/lake/validator. No source/root/audit/scripts/HEAD/old receipt changed. No carrier map or embedded chart is constructed here. HEAD read `e8927e6f3f37b88db6d4fd691e602e97615a1423`; exact reference SHA hashes are in `logs/tidal_g2_stage21_raw_differential_snapshot_20261125.json`.

Draft: `notes/SG_TIDAL_SPHERE_RAW_DIFFERENTIAL_20261125.lean.txt`, 64 lines, SHA `1057df13542d193cf9fe1912ccba4c913592ff41d8826d91198fc07e3a8b5b35`. Actual domain D and the real rawGraph are imported, not independently redefined. The draft imports both `SphereRawGraph` and `SphereGraphCalculus`; the latter's three actual declarations live directly in `RadialWarp.SphereChart`, with no `Calculus` subnamespace.

The actual free projection is packaged as

`freeProjectionLinear j = ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj (j.succAbove i)) : E4 →L[ℝ] E3`.

`Topology/Algebra/Module/ContinuousLinearMap/PiProd.lean:209` defines pi; `:220` gives actual `pi_apply f c i = f i c`; `:235` defines proj by coordinate evaluation. Thus the coercion of this CLM is the exact already-defined freeProjection, and its composite with rawGraph is the identity as a whole function. The proposed script uses definitional `rfl` for that equality, without inventing a new projection law.

Read source types of the calculus consumers (these are source signatures, not this author's kernel type check):

```lean
fderiv_injective_of_linear_retraction
  {f : (Fin 3 → ℝ) → E4} {u : Fin 3 → ℝ}
  (hf : DifferentiableAt ℝ f u)
  (p : E4 →L[ℝ] (Fin 3 → ℝ))
  (hret : (fun v => p (f v)) = id) :
  Function.Injective (fderiv ℝ f u)

radialU_fderiv_eq_zero_of_time_germ
  {f : (Fin 3 → ℝ) → E4} {u : Fin 3 → ℝ}
  (hf : DifferentiableAt ℝ f u) (hU : f u ∈ domain) {c : ℝ}
  (hclock : (fun v => cosmicTime (f v)) =ᶠ[𝓝 u] fun _ => c) :
  ∀ w, radialU (f u) (fderiv ℝ f u w) = 0
```

The third existing calculus declaration is `isEmbedding_restrict_of_continuous_retraction`, with `hf : ContinuousOn f D`, `hp : Continuous p`, `hret : ∀u∈D, p(fu)=u`, concluding `IsEmbedding (fun u : D => f u)`. It is deliberately not consumed in this pure-coordinate draft; parent handles the actual new Tube carrier and embedding.

The derivative injectivity theorem in the draft has only inputs `j`, arbitrary real q, and `u∈D`. Actual C∞At from rawGraph supplies DifferentiableAt; the whole-function linear retraction identity is differentiated by the existing calculus theorem. In particular hq is not needed for derivative injectivity. `rawGraph_contDiffAt_two` lowers actual C∞At to actual C² with `ContDiffAt.of_le` (`ContDiff/Defs.lean:971`).

For radial orthogonality, inputs are exactly `j`, `q^2=1`, `u∈D`. The already-defined actual graph has radius 1 on D; `cosmicTime = log(radiusSquare)/2` is therefore zero at every point of D. Because D is open, `D_isOpen.mem_nhds hu` promotes this pointwise equality on D to a true whole-neighborhood germ at u. The existing time-germ consumer then differentiates the actual composite; actual membership `rawGraph j q u ∈ domain` comes from the global radius lower bound, not from a provider field. The output quantifies every actual w and applies `radialU` to `fderiv ℝ (rawGraph j q) u w` itself. No independent tangent map, regularity field, radial-orthogonality field or point-value differentiation shortcut appears.

All script proofs await the unique root validator. Possible remaining issues are elaboration/normalization of coercions and definitional wrappers, not an asserted Lean PASS. G1/G2/G3/new final V remain OPEN. This deliverable does not claim same-carrier C² hypersurface, actual embedding/image, or G2 H/N/endpoint closure.
