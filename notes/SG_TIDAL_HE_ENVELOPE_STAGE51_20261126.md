# Stage51 — fixed-endpoint continuous-curve length comparison

2026-11-26. **Scoped mathematical/root/type/value/axiom/lexical checks PASS; final D2 matrix and new final V pending.** Baseline HEAD is `1ec443bbea912631d2c7af0d798ce6ed90893202`, branch `singularity-lab`. The five new production sources contain 846 lines and 59 explicit public declarations. Complete actual types, all assumptions, declaration locations, allowed axiom subsets and eight source/root/audit hashes are in `logs/tidal_he_envelope_stage51_actual_inventory_20261126.json`, SHA `4a7030dd7e9f553e7580ec436d8f1b0b4bb00303fd3e0015788b3b4e0e850ea9`.

## Original definition and representation

The official Hawking–Ellis Chapter 6 primary-source map is `notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md`. Printed pp.213–215 extend actual C1 timelike proper time using **fixed endpoints** and the infimum, over ambient open neighborhoods of the entire target image, of the supremum of approximating timelike lengths. The completion outside the closure of that class has length zero. This is not a moving-endpoint-neighborhood definition. The official chapter PDF SHA is `f556a3ce6ca100e2436714911502a7034defaf8a8a285607ff4049e5d841a638`; the read-only temporary PDF is not a tracked source artifact.

H&E §2.1 p.11 defines a C-r map on a subset through restriction of an open-domain extension. Thus the book's endpoint convention is not unspecified. An arbitrary stored total representative need not coincide with that extension outside its closed segment. `HEWithinC1TimelikePiece` deliberately covers a larger, storage-invariant class: raw `ContDiffOn ℝ 1` on the actual Icc, actual future TCone on its Ioo, and a<b. Its codomain is the actual Gate. It does not assume endpoint two-sided derivatives, a desired length bound, approximation density or S-ray maximality.

Within-C1 gives genuine AC through the locked Mathlib theorem. Removing exactly the two volume-null endpoint singletons gives the actual a.e. causal cone statement. `HEWithinC1TimelikePiece.properTime_le_clock` then calls the existing actual Gate AC length theorem. Interior open germs and `properTime_congr` prove storage invariance. Existing two-sided `IsPiece` approximants are a proved subclass; original H&E C1 restrictions also belong to the larger class by the source convention. No arbitrary continuous target is declared AC or differentiated.

## Actual envelope and the same normal

`RadialWarpHEEnvelopeLength` defines the original project C1 approximation sets, actual open-image neighborhood index and ENNReal inf-sup envelope, with an explicit zero inserted. `HEWithinC1Approximants` supplies the analogous larger intrinsic-C1 sets and envelope. The whole carrier is an actual nonempty neighborhood index. Every approximant has actual proper time bounded by the fixed-endpoint cosmic-clock difference. Therefore each envelope has that upper bound; one empty approximation set gives envelope zero.

The actual smooth future unit normal supplies the same lower-bound approximant in every neighborhood of its own segment. Its proved proper time is s. Consequently both envelopes equal s on this normal for every s≥0; s=0 is handled by the zero convention, without calling a constant pause timelike. Positive affine reparameterization supplies the same lower member if the source segment is fixed to [0,1]. Trace/endpoints invariance of each envelope is explicit. Equality of the two envelopes on arbitrary traces is not claimed.

`RadialWarpHEContinuousSRay` and `HEWithinC1SRay` quantify over **all continuous ambient traces**, a superclass of H&E's literal local-order causal curves. They prove the upper bound for all such traces starting anywhere on the same whole embedded S3; the actual smooth timelike normal belongs to the original causal class and attains s. Thus the original causal subclass is squeezed to the same S-distance s. No arbitrary open neighborhood is declared convex normal, no C0-to-Lipschitz theorem is presumed, and no restriction to D(S) replaces the ambient competitors.

`positiveNormalHalf_same_extension_heWithinC1_SRay` consumes the caller's actual maximal G/D, the actual normal-domain inclusion and EqOn. It retains maximality, proves no future carrier endpoint and proves actual properTime=s, the envelope equalities, all-competitor bounds and distance=s on that **same** G/D. D is not replaced by ℝ. Its past remains the actual maximal domain.

`HEActualNormalComparison.same_actual_maximal_normal_all_comparisons_he_withinC1` (under namespace `RadialWarp.G2Strict.LiteratureNormal`) makes one existential choice of G,D and retains every Stage50 field: actual future unit normal, actual ON3/mean zero/Ricci, GS improper/FG every-c/FK31 failures, FK initial failure and every actual legal-past FK44 trigger failure, nonempty legal past, PW/AC/locLip distances, no future endpoint, and both new envelope packets. The actual metric, whole initial carrier, normal, affine scale and Ricci density are unchanged.

## Actual scoped commands and limits

All four complete wrapper runs have real rc=0, stable pre/post source manifests and external integrity PASS:

- `tidal_he_root_r2`: `lake build SingularityLab` (9526 jobs).
- `tidal_he_consumer_r1`: `lake env lean -DautoImplicit=false audit/HEEnvelopeCheck.lean`; 59 actual types/axiom queries and ten actual terms, including two single-G/D consumers.
- `tidal_he_dependencies_r1`: `lake env lean -DautoImplicit=false audit/HEEnvelopeDependencies.lean`; 12 actual Gate TYPE+VALUE targets and 17 direct proof VALUE edges, with no substituted wave or forbidden old core/provider.
- `tidal_he_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/HEEnvelopeCheck.lean audit/HEEnvelopeDependencies.lean audit/TidalExtendedRootDependencies.lean`; 823 files, zero findings.

The only queried axioms are subsets of `{propext, Classical.choice, Quot.sound}`. The production root imports `HEActualNormalComparison`, transitively importing all five modules. No new axiom, placeholder, regularity provider, Cauchy condition, noncompactness or D=ℝ assumption was introduced.

The independent within-C1 review `notes/SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md` records eighteen counterexample attempts and resolutions, including the endpoint dictionary. It is project AI review by a different author, not external peer review. The explicit missing `mem_insert_of_mem 0` argument was repaired; the failed `tidal_he_within_r1` remains preserved. Other failed base development runs `tidal_he_envelope_r1/r2` also remain unchanged; only r3 and later complete PASS runs are accepted.

The additional root-only `tidal_extended_dag_r1` audit passed on actual loaded metadata: 11833 modules and 57394 edges, including Mathlib/Std/Lean/Init, plus two Borde TYPE+VALUE targets and five direct VALUE guards. This is a bounded audit, not the new isolated final V.

FG51-R.C0HE's ray-length qualification is now supported by the source-class sandwich. Original acausality/global hypotheses and the exact frozen 23-row scope remain separate; this result does not make compact spacelike I automatically acausal/Cauchy. It supplies no strict-generalization, physical Einstein-solution, SCC or WCCC claim. The next gates are the completed/reviewed comparison matrix and one new committed isolated cold build plus full-root `leanchecker --fresh` and audits.
