# D1/D2/D3 unified final V: minimal independent extension plan

2026-11-26. **Design only; NOT IMPLEMENTED or validated. Do not invoke final V from this plan.** Root is the only script/production editor and compiler. This worker read the three old final-V scripts and relevant source/receipts, wrote only new notes/logs, ran no Lean/Lake/scanner/validator and modified none of the old files. At assignment HE Stage51 and the final 23-row comparison had not been accepted. A finished-looking candidate is not mathematical readiness.

## 1. Decision and immutable base

Create three NEW files, copied once from the old counterparts, then edit only the new copies:

- `scripts/sg_tidal_extended_final_verify.sh`
- `scripts/sg_tidal_extended_final_support.py`
- `scripts/sg_tidal_extended_final_integrity.py`

Retain the old scripts byte-for-byte. Their inspected hashes are:

| Old file | SHA-256 |
|---|---|
| `scripts/sg_tidal_final_verify.sh` | `3709ee41138f6345ac62f172927207d9596b84d99393b0e93621828d0a2f6a5b` |
| `scripts/sg_tidal_final_support.py` | `bc1b037f147e5fdf44e7a3e04d73832259e2782634f47a45095477d3acf8c057` |
| `scripts/sg_tidal_final_integrity.py` | `66e6ada8678837ee93a416acde8fe25d6e85072dfef31380d006c07a54ba3fcd` |

The extension is **44 fixed steps**: all old 31 in their original relative order, eleven new accepted/planned stage consumer/dependency audits, one actual all-transitive root import-DAG audit, and one read-only facts comparison. Insert the thirteen new steps immediately before the old `iso_global_audit`, after `iso_tidal_dependencies`. Keep the actual full-root `lake env leanchecker --fresh SingularityLab` and every negative fixture step unchanged.

No old module/public/source count is reused. New counts come from the new committed root, new source manifest, actual build log, actual audit output and actual loaded import graph. Forty-four is the fixed step protocol count, not a theorem/module count.

## 2. Shared contract constants: exact edits that MUST agree

| Location | Replace / add |
|---|---|
| New Bash SUPPORT / INTEGRITY | Point to the two new extended Python files. The old files stay tracked and source-bound. |
| Bash ISO, support.clone path guard, integrity isolated path check | Use `tidal-extended-final-isolated-` consistently, keeping the same physical project-local `.lake` parent and exclusive creation. |
| Bash RUN_INFO mathematical_gate; support MATHEMATICAL_GATE; BOTH integrity comparisons (the current early literal and the later contract constant) | `invoking_root_has_accepted_G1_G2_G3_D1_D2_D3_math_and_independent_review` |
| support bind_pre schema; integrity expected schema | `SG_TIDAL_EXTENDED_FINAL_V_44_STEPS_V1` |
| Both Python READINESS_REPORT constants | `notes/SG_TIDAL_EXTENDED_FINAL_READINESS_20261126.md` |
| Both READINESS_ARTIFACTS lists | Preserve the old sixteen entries, then append the concrete required groups below after deduplication preserving order. Do not substitute the old 74-row audit for current readiness. |
| support source_paths mandatory validator paths | Replace the old mandatory three paths by the NEW three paths; separately keep and hash-check the old three under LEGACY_VALIDATORS_SHA256. All tracked scripts remain selected by the existing prefix rule. |
| support POSITIVE_AUDITS | Old eight plus eleven stage audits and new root-DAG audit = twenty paths. |
| Both FINAL_CONSUMERS | Old two final consumers plus eleven stage audits plus root-DAG audit = fourteen paths. Only these are required to import exactly SingularityLab. |
| RUN_CONTRACT.json and integrity | Add exact `positive_audits`, `steps`, `root_dependency_audit`, `legacy_validator_sha256` fields and compare them to fixed expected values; retain frozen N source/hash unchanged. |
| Integrity STEPS and all command-presence checks | Use the exact 44-step order below and require every new audit's real command, not only a PASS string. Preserve eight-field/timestamp/serial/PID checks. |
| Final facts scope text, shell comments and usage | State original G123 + D1/D2/D3, new isolated/fresh formal evidence, manual accepted mathematical readiness, no inferred literature closure. |

The current support has `source_paths`' exact-readiness equality and mandatory validator list; changing only the top READINESS_REPORT constant will leave misleading errors/old paths. The current integrity has a separate literal mathematical-gate comparison near the beginning in addition to MATHEMATICAL_GATE later. Update both.

**Important existing exception:** POSITIVE_AUDITS cannot simply be used as FINAL_CONSUMERS. The old `P07PlusGoalWitnessCheck.lean` directly imports its legacy module; `C2A3RepairCheck.lean` deliberately has four direct legacy/regression imports. Keep these old regression commands and scan them, but do not falsely require that they are root-only. Every newly added stage audit and the new DAG audit must be root-only. Existing primary/bounce/global audits may remain outside FINAL_CONSUMERS as in the old protocol; they still run.

## 3. Exact step protocol

Copy old run lines unchanged except the three new script paths are selected by SUPPORT/INTEGRITY. Insert the following thirteen lines:

```bash
run iso_borde_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/Borde1987Check.lean
run iso_homothety_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HomothetyFamilyCheck.lean
run iso_homothety_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HomothetyDependencies.lean
run iso_normal_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalRayCheck.lean
run iso_normal_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalRayDependencies.lean
run iso_kr_cauchy_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/KRCauchyCheck.lean
run iso_kr_cauchy_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/KRCauchyDependencies.lean
run iso_normal_literature_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalLiteratureCheck.lean
run iso_normal_literature_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalLiteratureDependencies.lean
run iso_he_envelope_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HEEnvelopeCheck.lean
run iso_he_envelope_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HEEnvelopeDependencies.lean
run iso_extended_root_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/TidalExtendedRootDependencies.lean
run iso_extended_root_dependencies_facts python3 -I "$SUPPORT" root_dependencies_facts "$ISO" "$L"
```

The complete integrity `STEPS` order is:

```python
STEPS = ['source_binding_pre', 'toolchain_pre', 'lexical_scan', 'iso_clone', 'iso_packages', 'iso_binding_pre', 'iso_nobuild_mathlib', 'iso_cold_state', 'iso_lake_build', 'iso_build_facts', 'iso_primary_check', 'iso_primary_dependencies', 'iso_a3_repair', 'iso_goal_witness', 'iso_bounce_goal', 'iso_tidal_consumer', 'iso_tidal_dependencies', 'iso_borde_consumer', 'iso_homothety_consumer', 'iso_homothety_dependencies', 'iso_normal_consumer', 'iso_normal_dependencies', 'iso_kr_cauchy_consumer', 'iso_kr_cauchy_dependencies', 'iso_normal_literature_consumer', 'iso_normal_literature_dependencies', 'iso_he_envelope_consumer', 'iso_he_envelope_dependencies', 'iso_extended_root_dependencies', 'iso_extended_root_dependencies_facts', 'iso_global_audit', 'iso_global_audit_facts', 'neg_null_chord', 'neg_weighted', 'neg_false_dep', 'neg_sorry_axiom', 'neg_kernel_build', 'neg_kernel_check', 'iso_leanchecker_fresh', 'iso_tree_clean', 'source_binding_end', 'iso_binding_end', 'dependencies_end', 'toolchain_end']
```

| Ordinal | Step |
|---:|---|
| 1 | `source_binding_pre` |
| 2 | `toolchain_pre` |
| 3 | `lexical_scan` |
| 4 | `iso_clone` |
| 5 | `iso_packages` |
| 6 | `iso_binding_pre` |
| 7 | `iso_nobuild_mathlib` |
| 8 | `iso_cold_state` |
| 9 | `iso_lake_build` |
| 10 | `iso_build_facts` |
| 11 | `iso_primary_check` |
| 12 | `iso_primary_dependencies` |
| 13 | `iso_a3_repair` |
| 14 | `iso_goal_witness` |
| 15 | `iso_bounce_goal` |
| 16 | `iso_tidal_consumer` |
| 17 | `iso_tidal_dependencies` |
| 18 | `iso_borde_consumer` |
| 19 | `iso_homothety_consumer` |
| 20 | `iso_homothety_dependencies` |
| 21 | `iso_normal_consumer` |
| 22 | `iso_normal_dependencies` |
| 23 | `iso_kr_cauchy_consumer` |
| 24 | `iso_kr_cauchy_dependencies` |
| 25 | `iso_normal_literature_consumer` |
| 26 | `iso_normal_literature_dependencies` |
| 27 | `iso_he_envelope_consumer` |
| 28 | `iso_he_envelope_dependencies` |
| 29 | `iso_extended_root_dependencies` |
| 30 | `iso_extended_root_dependencies_facts` |
| 31 | `iso_global_audit` |
| 32 | `iso_global_audit_facts` |
| 33 | `neg_null_chord` |
| 34 | `neg_weighted` |
| 35 | `neg_false_dep` |
| 36 | `neg_sorry_axiom` |
| 37 | `neg_kernel_build` |
| 38 | `neg_kernel_check` |
| 39 | `iso_leanchecker_fresh` |
| 40 | `iso_tree_clean` |
| 41 | `source_binding_end` |
| 42 | `iso_binding_end` |
| 43 | `dependencies_end` |
| 44 | `toolchain_end` |

This places the single actual full-root fresh check at step 39. All five expected-failure kinds plus the separate kernel-build step remain before it; closing source/iso/dependency/toolchain checks remain afterward. Do not run fresh per selected new module or call a cached checker as a substitute.

## 4. Exact audit path lists

The support and integrity copies should hold these exact frozen names; HE and the root-DAG audit are planned until their bounded checks pass.

```python
POSITIVE_AUDITS = ['audit/C2HP1970PrimaryCheck.lean', 'audit/C2HP1970PrimaryDependencyCheck.lean', 'audit/C2A3RepairCheck.lean', 'audit/P07PlusGoalWitnessCheck.lean', 'audit/BounceWindowGoalCheck.lean', 'audit/SingularityLabAudit.lean', 'audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']
FINAL_CONSUMERS = ['audit/TidalFinalGoalCheck.lean', 'audit/TidalFinalDependencies.lean', 'audit/Borde1987Check.lean', 'audit/HomothetyFamilyCheck.lean', 'audit/HomothetyDependencies.lean', 'audit/NormalRayCheck.lean', 'audit/NormalRayDependencies.lean', 'audit/KRCauchyCheck.lean', 'audit/KRCauchyDependencies.lean', 'audit/NormalLiteratureCheck.lean', 'audit/NormalLiteratureDependencies.lean', 'audit/HEEnvelopeCheck.lean', 'audit/HEEnvelopeDependencies.lean', 'audit/TidalExtendedRootDependencies.lean']
```


The existing lexical helper appends `C2HP1970GeometricCheck.lean` and `C2HP1970CausalCoreCheck.lean`; retain that behavior. It scans all production `.lean` sources and every explicitly listed positive audit, while historical negative fixtures stay excluded. Never replace the explicit positive list with `audit/*.lean`: other historical audit files may intentionally fail. The global actual audit still checks every imported project constant, including private declarations; its printed-row count is not a unique-name count.

## 5. New all-root dependency comparison: actual import DAG, not project-only names

The old support `root_closure` intentionally follows only `SingularityLab` source imports. It is correct for proving every project module was cold-built, but alone is **not** a full Mathlib/Lean/Std dependency inventory. Keep that old cold-build test and add an independent actual import-graph dump.

Proposed new root-only file: `audit/TidalExtendedRootDependencies.lean`. In the locked Lean source, `EnvironmentHeader.moduleNames` is the complete direct/transitive module list; `moduleData[i].imports` contains the actual direct imports of that loaded `.olean`. This was checked read-only in Lean 4.33.1 `Lean/Environment.lean`, structures ModuleData and EnvironmentHeader and `finalizeImport`. `Lean.findOLean : Name -> IO FilePath` is present in `Lean/Util/Path.lean`.

The new audit must emit one line-delimited JSON record per ACTUAL loaded module, with an unambiguous marker such as `TIDAL-EXT-ROOT-MODULE `, containing:

```text
name, ordinal, direct_import_module_names, actual_findOLean_path, hasData
```

Use `getEnv`, its actual module arrays and `findOLean`, not filesystem discovery or an expected number of modules. Emit a separate summary with the actual count and direct imports of the audit. Source import checking ensures the audit imports only SingularityLab; the compiler's implicit Init import is legitimate. The audit itself must not import a helper audit or Lean/Mathlib module beyond the production root. No production declaration or conclusion field is needed.

Minimal API skeleton (NOT COMPILED; root must elaborate it before the final run):

```lean
import SingularityLab
open Lean Elab Command
elab "#tidal_extended_root_imports" : command => do
  let env <- getEnv
  for i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    let data := env.header.moduleData[i]!
    let path <- liftIO <| Lean.findOLean name
    -- Json.mkObj with name, i, data.imports.map (fun imp => imp.module),
    -- path.toString, and env.header.modules[i]!.hasData.
    -- logInfo using Json.compress after the fixed marker.
  -- Emit an actual-count summary, then run the explicit guards below.
#tidal_extended_root_imports
```

Borde has a type/term consumer but no standalone dependency audit. Put its missing new proof-body guards in this same root-DAG audit (or if root instead creates a separate Borde audit, add a 45th step and update EVERY schema/list consistently). Reuse the already accepted actual-declaring-module/private TYPE+VALUE traversal and forbidden classifier; do not claim its separate old regression fixtures were rerun. Check the generic Borde rejection target without a spurious Gate-presence requirement and check the actual `negativeNullLine_Borde_failure_and_actual_focusing` target with actual Gate/no wave/no old core guards. At least these actual direct VALUE edges must be present:

1. `IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total` -> `IndependentEndRicci.independentIntegral_uniform_negative_gap` (both under SingularityLab.Analysis).
2. `G2Strict.LiteratureFailure.negativeNullLine_not_Borde1987RepeatedIntervals` -> that generic rejection.
3. `...negativeNullLine_Borde_failure_and_actual_focusing` -> `...negativeNullLine_not_Borde1987RepeatedIntervals`.
4. the same package -> `G2Strict.negativeNullLine_sixMatrix_negative`.
5. the same package -> `G2Strict.negativeNullLine_actual_conjugate_pair`.

The exact current Borde source uses those proof calls. Root must compile these actual guards; the full DAG output does not by itself establish them. Existing stage-specific Homothety/Normal/KR/NormalLiterature/HE dependency audits remain separate real steps.

### Support `root_dependencies_facts(isolated, run)`

Add a support subcommand and dispatch entry. It must read only the new audit log and committed/isolated files and write exclusively created new evidence, without running Lean itself:

1. Parse precisely one record per loaded module and one actual summary; reject malformed/duplicate names or ordinals, missing SingularityLab, paths, or imports.
2. Build the ACTUAL graph from each `moduleData.imports` list. DFS from SingularityLab and require the reached names equal the emitted loaded module set. Reject dangling dependencies. This is an exact set comparison, not just equality of counts.
3. Require the SingularityLab subset of that runtime graph to equal `root_closure(isolated/tree)` and `BUILD_FACTS.json.root_source_closure`. Thus project source imports, actual loaded objects and cold-built project modules agree independently.
4. Resolve every emitted object path against the actual isolated cwd. Require project objects inside the isolated `.lake/build/lib/lean`; dependency objects inside the copied isolated `.lake/packages`; core/toolchain objects only inside the fixed toolchain's actual lib/lean. Reject an original-project cache path, foreign path, outside symlink or missing/nonregular object. Keep the already accepted physical-package inode comparison.
5. Hash every actual module's `.olean` plus present `.olean.private`/`.olean.server` companion, recording canonical paths and owner class. For project objects bind the committed `.lean` path/hash too. Package object hashes must agree with the copied immutable-package manifest. Core object hashes should also be captured and compared at closing; the old binary-only toolchain check is retained, not substituted for object identity.
6. Write `ROOT_DEPENDENCIES_PRE.json` and a deterministic name/import/object table (e.g. `root_dependencies.tsv`) with V, source-manifest hash, actual names/edges/paths/hashes, real cardinalities and the root-DAG log SHA. Print one positive marker. No absent file may be assigned a successful placeholder hash.

Extend the existing `dependencies_end` implementation after its current checks to re-read and re-hash every recorded runtime object/companion and project source, write `ROOT_DEPENDENCIES_POST.json`, and require equality of all bindings. This adds no extra step; it strengthens existing step 43. Never mutate a dependency cache or rebuild anything in this facts function.

### Independent integrity checks

The new integrity file must independently parse the retained root-DAG log and reconstruct the root-reachable set; compare the exact name/import/object tables with the PRE/POST records, actual files and BUILD_FACTS source closure. Do not merely trust a JSON boolean called pass. Check the actual command at step 29, positive facts marker/log hash at 30, V/source-manifest binding, all allowed owner roots and all object hashes. Preserve current checks for packages/no shared source inodes/immutable Mathlib/project objects and add core object checks. Use runtime counts, never old source/module counts.

## 6. Mandatory tracked readiness evidence

The new readiness report should say **mathematics accepted, new final V pending**, bind the complete original contract plus D1/D2/D3, point to all 23 final judgments and actual public consumers, and record independent-review dispositions. It cannot claim the future final V has already passed. Passing preflight proves tracked byte identity; it does not read mathematical readiness from prose.

Keep the old sixteen READINESS_ARTIFACTS entries verbatim as historical G123 source evidence. Add these groups (concrete names below; PROPOSED names must be resolved once by root and synchronized in BOTH new Python files). Require each item to be a tracked regular file at V, current bytes equal the V blob, source-bound and bound in RUN_CONTRACT. Missing/planned documents must stop preflight rather than be silently omitted.

### authority_and_original_closeout

- `notes/SG_TIDAL_ACTIVE_GOAL_CONTRACT_20261125.md`
- `notes/SG_TIDAL_HP_GOAL_20261124.txt`
- `notes/SG_ABV_FINAL_CLOSEOUT_20261124.md`
- `notes/SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md`
- `notes/SG_TIDAL_FINAL_V_REPORT_20261125.md`
- `notes/SG_TIDAL_FULL_GOAL_COMPLETION_AUDIT_20261125.md`

### D1

- `notes/SG_HP_C2_MATHEMATICAL_MANUSCRIPT_D1_20261125.md`
- `notes/SG_HP_C2_D1_LEAN_MAP_20261125.md`
- `logs/hp_c2_d1_source_type_map_20261125.json`
- `notes/SG_HP_C2_D1_CLOSEOUT_20261126.md`
- `logs/hp_c2_d1_acceptance_20261126.json`
- `logs/hp_c2_d1_independent_review_20261126.md`
- `logs/hp_c2_d1_independent_review_20261126_snapshot.json`
- `logs/hp_c2_d1_independent_review_20261126_readback.json`

### D2_frozen_and_final

- `notes/SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md`
- `notes/SG_TIDAL_D2_INDEPENDENT_BORDE_PRIMARY_20261125.md`
- `notes/SG_TIDAL_D2_FINAL_COMPARISON_MATRIX_20261126.md`
- `notes/SG_TIDAL_D2_FINAL_COMPARISON_SOURCE_MAP_20261126.json`
- `logs/tidal_d2_final_comparison_independent_review_20261126.md`

### Stage46

- `notes/SG_TIDAL_BORDE_STAGE46_20261126.md`
- `logs/tidal_borde_stage46_actual_inventory_20261126.json`
- `logs/tidal_borde_stage46_independent_review_20261126.md`
- `logs/tidal_borde_stage46_independent_review_20261126_snapshot.json`
- `logs/tidal_borde_stage46_independent_review_20261126_readback.json`

### Stage47_D3

- `notes/SG_TIDAL_HOMOTHETY_STAGE47_20261126.md`
- `logs/tidal_homothety_stage47_actual_inventory_20261126.json`
- `logs/tidal_homothety_stage47_acceptance_20261126.json`
- `logs/tidal_homothety_stage47_independent_review_20261126.md`
- `logs/tidal_homothety_stage47_independent_review_20261126_snapshot.json`
- `logs/tidal_homothety_stage47_independent_review_20261126_readback.json`

### Stage48

- `notes/SG_TIDAL_NORMAL_STAGE48_20261126.md`
- `logs/tidal_normal_stage48_actual_inventory_20261126.json`
- `logs/tidal_normal_stage48_acceptance_20261126.json`
- `notes/SG_TIDAL_D2_NORMAL_SRAY_INDEPENDENT_REVIEW_20261126.md`
- `logs/tidal_d2_ac_length_independent_review_20261126.md`
- `logs/tidal_d2_ac_length_independent_review_20261126_snapshot.json`
- `logs/tidal_d2_ac_length_independent_review_20261126_readback.json`
- `logs/tidal_normal_stage48_independent_acceptance_review_20261126.md`
- `logs/tidal_normal_stage48_independent_acceptance_review_20261126_snapshot.json`
- `logs/tidal_normal_stage48_independent_acceptance_review_20261126_readback.json`

### Stage49

- `notes/SG_TIDAL_KR_CAUCHY_STAGE49_20261126.md`
- `logs/tidal_kr_cauchy_stage49_actual_inventory_20261126.json`
- `logs/tidal_kr_cauchy_stage49_acceptance_20261126.json`
- `notes/SG_TIDAL_D2_KR4_INDEPENDENT_REVIEW_20261126.md`
- `logs/tidal_d2_kr4_independent_review_20261126.json`
- `logs/tidal_d2_kr4_independent_review_readback_20261126.json`
- `logs/tidal_d2_cauchy_compact_independent_review_20261126.md`
- `logs/tidal_d2_cauchy_compact_independent_review_20261126_snapshot.json`
- `logs/tidal_d2_cauchy_compact_independent_review_20261126_readback.json`

### Stage50

- `notes/SG_TIDAL_NORMAL_LITERATURE_STAGE50_20261126.md`
- `logs/tidal_normal_literature_stage50_actual_inventory_20261126.json`
- `logs/tidal_normal_literature_stage50_acceptance_20261126.json`
- `logs/tidal_d2_fk44_fk21_independent_review_20261126.md`
- `logs/tidal_d2_fk44_fk21_independent_review_20261126_snapshot.json`
- `logs/tidal_d2_fk44_fk21_independent_review_20261126_readback.json`
- `notes/SG_TIDAL_D2_FK_SMOOTH_QEI_INDEPENDENT_REVIEW_20261126.md`
- `logs/tidal_d2_fk_smooth_qei_independent_review_20261126.json`
- `logs/tidal_d2_fk_smooth_qei_independent_review_readback_20261126.json`
- `notes/SG_TIDAL_D2_NORMAL_LITERATURE_INDEPENDENT_REVIEW_20261126.md`
- `logs/tidal_d2_normal_literature_independent_review_20261126.json`
- `logs/tidal_d2_normal_literature_independent_review_readback_20261126.json`

### Stage51_and_HE_primary_PROPOSED

- `notes/SG_TIDAL_HE_ENVELOPE_STAGE51_20261126.md`
- `logs/tidal_he_envelope_stage51_actual_inventory_20261126.json`
- `logs/tidal_he_envelope_stage51_acceptance_20261126.json`
- `logs/tidal_he_envelope_stage51_independent_review_20261126.md`
- `notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md`
- `notes/SG_TIDAL_D2_HE_ENVELOPE_BRIDGE_REPORT_20261126.md`

### local_primary_PDFs

- `sources/HawkingPenrose1970.pdf`
- `sources/Borde1987_Geodesic_focusing_energy_conditions_and_singularities.pdf`
- `sources/KannarRacz1992_tidal_20261124.pdf`
- `sources/GallowaySenovilla2010_tidal_20261124.pdf`
- `sources/FewsterGalloway2011_tidal_20261124.pdf`
- `sources/FewsterKontou2020_tidal_20261124.pdf`
- `sources/FewsterKontou2022_arxiv2021_tidal_20261124.pdf`

### extended_harness_design_and_review_PROPOSED

- `notes/SG_TIDAL_EXTENDED_FINAL_V_PATCH_PLAN_20261126.md`
- `logs/tidal_extended_final_script_independent_review_20261126.md`


Notes about those groups:

- The finalized D2 matrix is intentionally a NEW non-DRAFT name; do not quietly use the currently OPEN author draft as its replacement. The independent final matrix review must address the HE/R3 cell and frozen twenty-three-row scope.
- Stage51 report/inventory/acceptance/review names are proposed because that acceptance is pending at this plan's snapshot. If root chooses other names, substitute the actual names in both scripts and the readiness report; no change in required content follows from renaming.
- Historical stage reports properly contain then-current OPEN statements (for example D3 in Stage46, HE in Stage50). Bind them unchanged. New readiness must explain the later closure. Do NOT grep those files or the old 74-row completion audit for BLOCKED/PRIMARY_ACCESS_OPEN as a present blocker. Conversely, do not overwrite their history.
- Bind all seven actually available local primary PDFs directly. Source selection currently excludes `sources/` unless explicitly added; merely citing a digest in a note does not bind those PDF bytes. Missing Tipler/CE original PDF bytes must not be invented; retain their real first-primary-access provenance.
- The H&E primary map to bind is `notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md`, with the exact fixed-endpoint/whole-image-neighborhood p214 distinction and its recorded official URL/PDF SHA. That chapter is currently deliberately outside the repository. Do not add a required `/tmp` path, redownload, call an API or falsely claim the PDF itself is part of SOURCE_PATHS. The mandatory tracked map is the artifact requested here; any decision to bind a local chapter copy is a separate root choice before freezing V.
- Bind the new actual-script independent review after the new copies are implemented; this design note is not such a review. Reviews remain project AI evidence unless external human review actually occurs.
- Keep the actual contracts' original hashes and the frozen N source/hash unchanged. Do not rewrite a control/witness hypothesis or an old proved theorem to make a readiness flag pass.

The exact source set remains: all tracked SingularityLab/, audit/, scripts/, old negative fixtures, root/environment/rules files, the new readiness report and explicit READINESS_ARTIFACTS. The preflight still rejects untracked production/audit/validator `.lean`/`.py`/`.sh` source. Unknown unrelated notes/logs/caches remain untouched. Do not bind mutable global HANDOFF as a required final artifact unless root intends to freeze it for the entire run.

## 7. Integrity changes beyond the constants

1. Enforce exactly the 44 named steps, one row each, genuine rc=0, one argv/start/end marker, eight manifest fields, correct run/wrapper/command PID, serial contained timestamps. Keep failed-prefix finalization and truthful failure recording unchanged.
2. Check each new stage audit command literally, not just the two old TidalFinal commands. A small fixed STEP_AUDIT_MAP shared by specification but independently frozen in both files avoids omitted-HE mistakes; support writes it into RUN_CONTRACT and integrity compares the expected map and every retained command.
3. Check contract schema/gate/readiness path/artifact list/positive list/final-consumer list/step list/root-DAG audit/legacy hashes, all current and isolated artifact bytes, every source manifest against V, and no untracked semantic source. Preserve closing trap snapshots.
4. Keep all old precise expected-failure predicates, raw nonzero exits, retained raw-output digests and infrastructure-failure rejection unchanged. Negative wrappers must still return 0 only after the real negative reason; do not alter the fixture or count its nonzero raw exit as a positive failure.
5. Keep original no-build Mathlib guard BEFORE cold root build and stop on failure. Keep source/isolated package revision checks and no alternates; cp -a --reflink=never and pairwise inode checks remain. No lake update, fetch, network, shared mutable cache or Mathlib rebuild is introduced.
6. Keep `BUILD_FACTS`' dynamic project source-closure subset-of-Built and actual-object existence requirements. Do not hardcode 771/any later module count. New whole-root fresh remains the original exact command and locked checker's empty success body requirement.
7. Keep the global full axiom audit and table-row count checks. If a new report gives a unique-name count, compute it separately; do not reinterpret duplicated printed module rows as distinct declarations.
8. New all-root object bindings supplement package/project manifests and pinned binary/toolchain checks; they do not permit rewriting or filtering an immutable old run. Any failure is preserved and the next attempt uses a new exclusive tag/path.

## 8. Root implementation and launch order

First finish HE mathematics and its real root/type/value/axiom acceptance, close/review all frozen D2 judgments, preserve D1/D3 evidence, and implement/bounded-check the new audit and three new scripts. Independently review the ACTUAL new file bytes; source-bind that review and the completed readiness report. Commit all intended semantic sources, audits, scripts, required notes/log/PDF artifacts in one final source commit V. Resolve every required planned filename before that commit.

Only then use a brand-new tag with the new wrapper, exactly three arguments:

```text
bash scripts/sg_tidal_extended_final_verify.sh NEW_EXCLUSIVE_TAG EXPLICIT_40_HEX_V notes/SG_TIDAL_EXTENDED_FINAL_READINESS_20261126.md
```

That line is a future invocation specification, **not an instruction to run now**. During the final run freeze HEAD and all selected source/artifact bytes, keep one project verifier, and do not let other workers edit bound files. Do not clear caches or reuse the old isolated tree. Only after all 44 actual steps, external integrity, actual new final report and complete conjunctive evidence exist may root mark the SG total goal complete. This plan creates no such receipt.
