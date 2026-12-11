# Complete ImportDAG / Python facts candidates for root

2026-11-26. **NOT COMPILED / NOT EXECUTED.** These are full notes-only implementation candidates, supplementary to `SG_TIDAL_EXTENDED_FINAL_V_PATCH_PLAN_20261126.md`; they do not replace its immutable seal. Root remains sole production/audit/script editor and compiler. No new final V is authorized by their existence. At this snapshot Stage51 additionally awaits the intrinsic-C1 endpoint adapter and full mathematical acceptance.

The two exact files are:

- `notes/SG_TIDAL_EXTENDED_IMPORT_DAG_AUDIT_CANDIDATE_20261126.lean.txt`, intended as `audit/TidalExtendedRootDependencies.lean`;
- `notes/SG_TIDAL_EXTENDED_IMPORT_DAG_FACTS_CANDIDATE_20261126.py.txt`, to splice into the two NEW extended support/integrity scripts as specified below.

The 44-step plan, names and schema remain unchanged. The new audit occupies step 29 and its Python facts function step 30. The 11 added stage audits still include the planned HEEnvelopeCheck/Dependencies, which must cover the final Stage51 actual source rather than only an earlier three-module draft.

## Lean candidate: actual graph and real proof-body guards

This is a complete proof-independent meta audit, with exactly `import SingularityLab`. It reads the actual environment's `moduleNames`, `moduleData[i].imports`, effective modules, and `findOLean`. It performs its own DFS from the actual root, rejects dangling edges and extra loaded modules, and checks that its only direct imports are the root and implicit Init. Every loaded module is included regardless of namespace: Mathlib, Std, Lean, Init and package modules are not filtered away.

Canonical module rows sort full module names lexicographically; import arrays and edge rows deduplicate/sort the actual imports. The raw direct-import count and original header index remain recorded to distinguish canonical graph edges from raw metadata. Records contain JSON with actual paths and no result/provider fields. Its Borde supplement independently checks two actual TYPE+VALUE closures and five actual direct proof VALUE edges using the accepted private/actual-declaring-module classifier; the generic density target correctly has no actual-Gate-presence requirement.

Locked API source readback used, without invoking Lean:

- `Lean/Environment.lean`: ModuleData has `imports : Array Import`; header `modules` is the complete direct/transitive effective module list; moduleNames maps it to names; `Environment.getModuleIdx?` returns the actual module index.
- `finalizeImport` maps every loaded module to its actual `mainModule?` data, so traversal is not a namespace-only discovery heuristic.
- `Lean/Util/Path.lean`: `findOLean` resolves the actual compiled object through the active isolated Lake search path.
- Existing Lean source uses `Array.qsort (fun x y => x.toString < y.toString)`, matching the candidate's canonical order.

This read-only API inspection is not elaboration acceptance. Root may need syntax/instance fixes, but must preserve those exact data sources and guards rather than replacing them with an expected file list.

## Python candidate: complete metadata facts, not another Lean process

The candidate is self-contained except for standard-library imports and the already source-bound comment/string tokenizer. It does not invoke Lean or Lake, import the support validator from the integrity validator, modify proof objects, or infer a count from old receipts.

It provides:

- `_dag_parse`: strict marker/JSON parsing; canonical unique module/header ordinal records; exactly matching edge and per-module adjacency tables; the actual Borde target/VALUE markers; independent Python DFS giving the entire actual root closure.
- `_dag_project_source_closure`: an independent source-import comparison ONLY for the project subset. It is explicitly not used to fake the external closure.
- `_dag_record`: comparison of that project subset with actual source closure and BUILD_FACTS; actual object resolution; owner-root confinement; immutable copied-package-hash checks; committed project-source hash checks; core/toolchain object bindings.
- `root_dependencies_facts`: exclusive PRE JSON and deterministic TSV creation, one positive marker.
- `root_dependencies_post`: recomputation and exact equality, exclusive POST JSON creation, one closing marker.
- `inspect_root_dependencies`: wholly read-only recomputation against PRE, POST, retained graph log and TSV, returning count/log-hash facts or raising a real error.

Object presence and absence are both re-evaluated. Bound parts are the actual `.olean`, any `.olean.private`/`.olean.server`, and present `.ilean`/`.ir` siblings. These suffixes are already recognized by the old immutable-cache selector. The candidate deliberately does not add `.ir.sig` because the old selector does not freeze that extension; an optional expansion would require a separate explicit synchronized change, not a silent missing-manifest exception.

Core toolchain objects may reside in the fixed toolchain `lib/lean`, as in the original isolation model; they are now additionally hashed before and after. Package and project objects must resolve inside the isolated tree. Objects in the original project's mutable cache or any foreign location are rejected. Existing full physical-package inode checks and original binary/toolchain checks remain mandatory and independent.

## Exact splice points

### New support script

1. Add the self-contained `_DAG_*` constants and read-only helper functions before `main`.
2. Add the `root_dependencies_facts` and `root_dependencies_post` writer functions from the candidate. Their files use mode `x` and are never overwritten.
3. In `main`, add:

```python
elif command == 'root_dependencies_facts':
    root_dependencies_facts(Path(arguments[0]), Path(arguments[1]))
```

4. At the end of the original `dependencies_end`, after all original immutable-package/project-object equality checks, add:

```python
root_dependencies_post(isolated, run)
```

Keep the original `DEPENDENCIES UNCHANGED PASS` marker as well. All old dependency checks still run. This strengthens existing step 43 and does not create another step.

### New integrity script

Copy the fixed `_DAG_*` constants and read-only helper functions through `_dag_record`, plus `inspect_root_dependencies`, into the new integrity file. **Do not copy/call either writer** or `_dag_write_json_x`. Do not dynamically import the new support script to get a precomputed pass.

Inside `inspect`, after the existing physical cache/project object checks, independently collect facts:

```python
try:
    facts.update(inspect_root_dependencies(isolated, run))
except Exception as exc:
    failures.append('extended all-root comparison failed: ' + type(exc).__name__ + ': ' + str(exc))
```

Add exact retained-log checks in the same style as the old TidalFinal checks:

```python
need('lake env lean -DautoImplicit=false audit/TidalExtendedRootDependencies.lean ' in
     logs.get('iso_extended_root_dependencies', ''), 'actual all-root DAG command missing')
need('EXTENDED ROOT DEPENDENCY FACTS PASS ' in
     logs.get('iso_extended_root_dependencies_facts', ''), 'all-root facts marker missing')
need('EXTENDED ROOT DEPENDENCIES UNCHANGED PASS ' in
     logs.get('dependencies_end', ''), 'all-root closing marker missing')
```

The parser verifies the real marker payloads and object bindings; these marker checks alone cannot pass the audit. Its PRE/POST/current equality reads actual file digests again. Existing independent source-manifest/V/HEAD, package revision, physical inode, full fresh, global axiom and real negative-exit checks must remain unchanged.

## Required bounded acceptance before freezing final V

Root should promote and serially elaborate the actual candidate audit, inspect the exact emitted graph/PRE/POST bindings and all required new consumer files, and independently review the actual extended script bytes. This is implementation validation, not final V and not completion of the pending mathematics. Any errors require new scoped tags and truthful failed receipts. No compiler or script result is claimed for these candidates.

The final source commit must include the actual new audit and three new extended scripts, the fixed readiness and current accepted D1/D2/D3 evidence. New script source selection/contract/integrity must include the root-DAG audit under both POSITIVE_AUDITS and root-only FINAL_CONSUMERS; the old P07/A3 direct-module regressions remain POSITIVE only. All original negative fixtures and old 31-step relative order remain.

No old script, sealed report or source was modified by this work. Only these new notes and their snapshot/readback were written.
