#!/usr/bin/env python3
"""Skeleton-subtract definition-side extensions for the frozen C2 proof transfer.

This is an offline generator.  It never invokes Lean, contacts the platform,
modifies original sources, or rewrites an existing public context bundle.  All
declaration and reference positions come from the official Stage 2 oracle.
The semantic plan determines material; whole source commands determine what is
actually retained.  New definition bundles may contain genuine proved helpers
needed to construct definitions, but never a headline theorem or a Theorems
stub import.

The output is deliberately marked unverified.  The root verifier must compare
all supplied source types and definition values by kernel definitional equality
and inspect actual axiom closure before publication.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any
import namespace_registry_r5


ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parents[1]
BASE = ROOT / "release/c2_confirm_context_20261211"
INVENTORY = ROOT / "notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl"
IMPORTS = ROOT / "notes/SG_RELEASE_DRAFT_20261210/MODULE_IMPORTS.jsonl"
SOURCE_MANIFEST = ROOT / "notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json"


def load(path: Path) -> Any:
    return json.loads(path.read_text())


def jsonl(path: Path) -> list[dict[str, Any]]:
    return [json.loads(line) for line in path.read_text().splitlines() if line]


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def relative(path: Path) -> str:
    return str(path.resolve().relative_to(ROOT))


def resolve(path: str, *, anchor: Path = ROOT) -> Path:
    result = Path(path)
    return result if result.is_absolute() else anchor / result


def exclusive_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as handle:
        json.dump(value, handle, ensure_ascii=False, indent=2)
        handle.write("\n")


def exclusive_bytes(path: Path, value: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(value)


def span(fact: dict[str, Any]) -> tuple[int, int]:
    return fact["declStart"]["offset"], fact["declEnd"]["offset"]


def contains_line(fact: dict[str, Any], line: int) -> bool:
    return fact["declStart"]["line"] <= line <= fact["declEnd"]["line"]


def position_span(fact: dict[str, Any]) -> tuple[int, int]:
    return fact["start"]["offset"], fact["end"]["offset"]


def covered(start: int, end: int, intervals: list[tuple[int, int]]) -> bool:
    return any(a <= start and end <= b for a, b in intervals)


def apply_edits(raw: bytes, edits: list[dict[str, Any]]) -> bytes:
    """Apply only nonoverlapping AST-certified byte edits, from right to left."""
    previous = len(raw)
    for change in sorted(edits, key=lambda e: (e["start"], e["end"]), reverse=True):
        start, end = change["start"], change["end"]
        assert 0 <= start <= end <= previous, (start, end, previous, change)
        assert sha_bytes(raw[start:end]) == change["old_sha256"]
        raw = raw[:start] + change["replacement"].encode() + raw[end:]
        previous = start
    return raw


def extension_name(module: str) -> str:
    assert module.startswith("SingularityLab."), module
    return "SingularityLab_C2ProofContext_" + module[len("SingularityLab."):].replace(".", "_")


def direct_project_imports(module: str, imports: dict[str, list[str]]) -> set[str]:
    return {m for m in imports[module] if m.startswith("SingularityLab.")}


def module_ancestors(module: str, imports: dict[str, list[str]],
                     memo: dict[str, set[str]]) -> set[str]:
    if module not in memo:
        result: set[str] = set()
        for parent in direct_project_imports(module, imports):
            result.add(parent)
            result |= module_ancestors(parent, imports, memo)
        memo[module] = result
    return memo[module]


def topological(items: set[str], parents: dict[str, set[str]]) -> list[str]:
    todo, result = set(items), []
    while todo:
        wave = sorted(x for x in todo if not (parents[x] & todo))
        assert wave, {x: sorted(parents[x] & todo) for x in sorted(todo)}
        result.extend(wave)
        todo -= set(wave)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", default="release/c2_fullproof_20261211/ACTIVE_FULLPROOF_PLAN.json")
    parser.add_argument("--oracle-dir", action="append", default=[])
    parser.add_argument("--output-dir", default="release/c2_fullproof_20261211/platform")
    parser.add_argument("--manifest", default="release/c2_fullproof_20261211/GENERATED_DEFINITION_MANIFEST.json")
    parser.add_argument("--closure-report", default="release/c2_fullproof_20261211/DEFINITION_REFERENCE_OBLIGATIONS.json")
    parser.add_argument("--scoping-adjustments", help="Exact, separately audited whole AST variable/open commands to omit")
    parser.add_argument("--namespace-registrations", help="AST-bound original namespace registrations, adding no constant")
    parser.add_argument("--namespace-registry", help="Full source-bound namespace registry, filtered by original ancestors")
    parser.add_argument("--allow-reference-obligations", action="store_true",
                        help="Emit an explicitly incomplete preview; never a publishable definition context")
    args = parser.parse_args()

    plan_path = resolve(args.plan)
    manifest_path = resolve(args.manifest)
    report_path = resolve(args.closure_report)
    output_dir = resolve(args.output_dir)
    assert output_dir.is_relative_to(OUT), "New generated files must stay in this release directory"
    assert not manifest_path.exists(), f"Refusing to overwrite manifest: {manifest_path}"
    assert not report_path.exists(), f"Refusing to overwrite closure report: {report_path}"
    plan = load(plan_path)
    graph = {row["name"]: row for row in jsonl(INVENTORY)}
    imports = {row["module"]: row["imports"] for row in jsonl(IMPORTS)}
    sources = {row["module"]: row for row in load(SOURCE_MANIFEST)["files"]}
    context = load(BASE / "PLATFORM_CONTEXT.json")
    provided = load(BASE / "SOURCE_PROVIDED_CONSTANTS.json")
    provided_names = {row["name"] for row in provided["declarations"]}
    assert len(provided_names) == 416, "Published boundary drift"
    targets = {row["source_declaration"] for row in context["targets"]}
    desired = set(plan["defEmbeddedClosureDeclarations"])
    assert not (targets & desired), "Headline proof inside definition-side material"
    assert all(name in graph for name in desired)
    old_bundles = {row["module"]: row for row in context["bundles"]}
    assert len(old_bundles) == 45, "Published context boundary drift"
    old_constant_modules = {row["name"]: "Definitions.Def_" + old_bundles[row["module"]]["definition_name"]
                            for row in provided["declarations"]}
    old_commands: dict[str, dict[tuple[int, int], dict[str, Any]]] = defaultdict(dict)
    for command in provided["retainedCommands"]:
        old_commands[command["module"]][command["start"], command["end"]] = command["oracleDeclarationFact"]

    # Reuse old official source oracles until a newer bound oracle is supplied.
    oracle_paths = {row["module"]: ROOT / row["oracle_path"]
                    for row in load(BASE / "ORACLE_MANIFEST.json")["modules"]}
    for directory in args.oracle_dir or [str(OUT / "oracles")]:
        directory_path = resolve(directory)
        for module in plan["moduleOrderIncludingImportOnly"]:
            candidate = directory_path / (module.replace(".", "_") + ".jsonl")
            if candidate.exists():
                oracle_paths[module] = candidate

    adjustments = load(resolve(args.scoping_adjustments)) if args.scoping_adjustments else []
    if isinstance(adjustments, dict):
        adjustments = adjustments["adjustments"]
    adjustment_modules = {row["module"] for row in adjustments}
    registrations = []
    registry_document = None
    assert not (args.namespace_registrations and args.namespace_registry)
    if args.namespace_registry:
        registry_document = namespace_registry_r5.validate_registry(resolve(args.namespace_registry))
    if args.namespace_registrations:
        registration_document = load(resolve(args.namespace_registrations))
        registrations = registration_document["registrations"]
        assert registration_document["expectedNewMathematicalConstants"] == 0
        for registration in registrations:
            source_path = ROOT / registration["sourcePath"]
            oracle_path = ROOT / registration["oraclePath"]
            assert sha(source_path) == registration["sourceSha256"]
            assert sha(oracle_path) == registration["oracleSha256"]
            fact = registration["oracleCommandFact"]
            assert fact in jsonl(oracle_path)
            assert fact["kind"] == "command" and fact["syntaxKind"] == "Lean.Parser.Command.namespace"
            token = registration["identifierToken"]
            assert token in fact["identTokens"]
            a, z = token["range"]["start"]["offset"], token["range"]["end"]["offset"]
            assert source_path.read_bytes()[a:z].decode() == token["text"] == registration["namespace"]
            assert registration["headerCode"] == "namespace " + token["text"] + "\nend " + token["text"] + "\n"
    desired_modules = {graph[name]["module"] for name in desired if graph[name]["startLine"] > 0}
    missing_oracles = sorted(desired_modules - set(oracle_paths))
    assert not missing_oracles, f"Authoritative Stage 2 oracles missing: {missing_oracles}"
    assert adjustment_modules <= desired_modules, sorted(adjustment_modules - desired_modules)

    rows_by_module: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in graph.values():
        if row["startLine"] > 0:
            rows_by_module[row["module"]].append(row)

    def canonical_name(name: str, module: str) -> str:
        if name in graph:
            return name
        if name.startswith("_private."):
            choices = [row["name"] for row in rows_by_module[module]
                       if row["isPrivate"] and name.endswith("." + row["userName"])]
            assert len(choices) <= 1, (module, name, choices)
            if choices:
                return choices[0]
        return name

    parsed: dict[str, dict[str, Any]] = {}
    constant_to_module = dict(old_constant_modules)
    old_command_additional_members: dict[str, list[str]] = defaultdict(list)
    # The immutable boundary is entire original commands, not merely seed rows.
    for module, commands in old_commands.items():
        for row in rows_by_module[module]:
            owners = [fact for fact in commands.values() if contains_line(fact, row["startLine"])]
            if owners:
                assert len(owners) == 1, (module, row["name"])
                provider = "Definitions.Def_" + old_bundles[module]["definition_name"]
                assert row["name"] not in constant_to_module or constant_to_module[row["name"]] == provider
                constant_to_module[row["name"]] = provider
                if row["name"] not in provided_names:
                    old_command_additional_members[module].append(row["name"])

    for module in sorted(desired_modules):
        source = sources[module]
        raw = (ROOT / source["path"]).read_bytes()
        assert sha_bytes(raw) == source["sha256"], f"Frozen source drift: {module}"
        facts = jsonl(oracle_paths[module])
        declarations = [fact for fact in facts if fact["kind"] == "decl"]
        decl_by_span = {span(fact): fact for fact in declarations}
        assert len(decl_by_span) == len(declarations), module
        selected_commands: dict[tuple[int, int], set[str]] = defaultdict(set)
        selected_in_old: list[str] = []
        selected_scaffolding: set[str] = set()
        for name in sorted(desired):
            row = graph[name]
            if row["module"] != module or row["startLine"] == 0:
                continue
            choices = [fact for fact in declarations if contains_line(fact, row["startLine"])]
            if not choices:
                # A notation-generated constant belongs to a scaffolding
                # command rather than to an independently subtractable decl.
                command_choices = [fact for fact in facts if fact["kind"] == "command"
                                   and fact["start"]["line"] <= row["startLine"] <= fact["end"]["line"]]
                assert len(command_choices) == 1, (name, "No authoritative source command", command_choices)
                selected_scaffolding.add(name)
                continue
            assert len(choices) == 1, (name, "Stage 1 / Stage 2 containment", len(choices))
            command_span = span(choices[0])
            if command_span in old_commands[module]:
                assert name in constant_to_module, name
                selected_in_old.append(name)
            else:
                selected_commands[command_span].add(name)
        if not selected_commands and not selected_scaffolding:
            continue
        provider = "Definitions.Def_" + extension_name(module)
        supplied = set()
        command_all_names: dict[tuple[int, int], set[str]] = defaultdict(set)
        for row in rows_by_module[module]:
            owners = [key for key in selected_commands if contains_line(decl_by_span[key], row["startLine"])]
            if owners:
                assert len(owners) == 1, (row["name"], owners)
                assert row["name"] not in constant_to_module, ("Redeclaration", row["name"])
                command_all_names[owners[0]].add(row["name"])
                constant_to_module[row["name"]] = provider
                supplied.add(row["name"])
        for name in selected_scaffolding:
            assert name not in constant_to_module, ("Repeated scaffolding-generated constant", name)
            constant_to_module[name] = provider
            supplied.add(name)
        assert not targets & supplied, ("Headline supplied by a retained whole command", targets & supplied)
        assert not (provided_names & supplied), provided_names & supplied
        parsed[module] = {"raw": raw, "facts": facts, "declarations": declarations,
                          "selected_commands": selected_commands, "all_command_names": command_all_names,
                          "provided_constants": supplied, "selected_in_old": selected_in_old,
                          "scaffolding_constants": selected_scaffolding}

    # Source-less compiler companions are regenerated by their retained parent
    # command.  Lean Name components, not source spelling, identify that parent;
    # the final staged constant audit must confirm these provisional mappings.
    # This also handles the inventory's on-demand mk.congr_simp companion whose
    # recorded owner module is unrelated to the original structure's command.
    regenerated_mappings = {}
    for name, row in sorted(graph.items()):
        if row["startLine"] != 0 or name in constant_to_module:
            continue
        parent = name
        while "." in parent:
            parent = parent.rsplit(".", 1)[0]
            if parent in constant_to_module:
                constant_to_module[name] = constant_to_module[parent]
                regenerated_mappings[name] = {"parent": parent, "provider": constant_to_module[parent]}
                break
            if parent in graph:
                # A more distant data namespace must not claim companions of
                # an omitted proof merely because it is itself a declaration.
                break

    extension_modules = set(parsed)
    ancestors: dict[str, set[str]] = {}
    for module in extension_modules:
        module_ancestors(module, imports, ancestors)
    source_parents = {module: ancestors[module] & extension_modules for module in extension_modules}
    order = topological(extension_modules, source_parents)
    # Model actual published imports, rather than assuming a base bundle imports
    # newly added extensions of its ancestors (it cannot).
    base_provider_deps = {
        "Definitions.Def_" + row["definition_name"]:
        {name for name in row["imports"] if name.startswith("Definitions.")}
        for row in context["bundles"]}
    provider_ancestors: dict[str, set[str]] = {}

    def base_ancestors(provider: str) -> set[str]:
        if provider not in provider_ancestors:
            result = set(base_provider_deps[provider])
            for parent in list(result):
                result |= base_ancestors(parent)
            provider_ancestors[provider] = result
        return provider_ancestors[provider]

    for provider in base_provider_deps:
        base_ancestors(provider)
    provider_imports: dict[str, list[str]] = {}
    for module in order:
        provider = "Definitions.Def_" + extension_name(module)
        original_scope = ancestors[module] | {module}
        candidates = {"Definitions.Def_" + old_bundles[m]["definition_name"]
                      for m in original_scope & set(old_bundles)}
        candidates |= {"Definitions.Def_" + extension_name(m) for m in ancestors[module] & extension_modules}
        inherited = set().union(*(provider_ancestors[p] for p in candidates)) if candidates else set()
        covers = candidates - inherited
        # Keep original import order for side effects.  BASE precedes EXTENSION
        # for the same owner, so an extension always sees its immutable base.
        owner_position = {m: i for i, m in enumerate(plan["moduleOrderIncludingImportOnly"])}
        provider_owner = {"Definitions.Def_" + r["definition_name"]: r["module"] for r in context["bundles"]}
        provider_owner.update({"Definitions.Def_" + extension_name(m): m for m in order})
        provider_imports[provider] = sorted(covers, key=lambda p: (owner_position[provider_owner[p]], p))
        provider_ancestors[provider] = candidates | inherited
        if module in old_bundles:
            assert "Definitions.Def_" + old_bundles[module]["definition_name"] in provider_ancestors[provider]

    bundles, obligations = [], []
    for module in order:
        data = parsed[module]
        raw, facts = data["raw"], data["facts"]
        provider = "Definitions.Def_" + extension_name(module)
        selected_spans = set(data["selected_commands"])
        header, = [fact for fact in facts if fact["kind"] == "header"]
        external = set()
        for owner in ancestors[module] | {module}:
            external.update(name for name in imports[owner] if not name.startswith("SingularityLab"))
        # Mathlib is the existing public context's external environment.  Keep
        # every additional non-project import from the original closure.
        external.add("Mathlib")
        external -= {"Init"}
        import_list = sorted(external) + provider_imports[provider]
        assert not any(name.startswith("Theorems.") for name in import_list)
        hstart, hend = position_span(header)
        module_registrations = (namespace_registry_r5.registration_rows_for_modules(registry_document, [module])
                                if registry_document else
                                [registration for registration in registrations
                                 if module in registration["appliesToModules"]])
        registration_code = "".join(registration["headerCode"] for registration in module_registrations)
        edits = [{"kind": "rewrite-authoritative-header", "start": hstart, "end": hend,
                  "old_sha256": sha_bytes(raw[hstart:hend]),
                  "replacement": "".join("import " + name + "\n" for name in import_list) +
                      ("\n" + registration_code if registration_code else "")}]
        retained, removed = [], []
        for fact in data["declarations"]:
            start, end = span(fact)
            if (start, end) in selected_spans:
                retained.append({"start": start, "end": end,
                                 "startLine": fact["declStart"]["line"], "endLine": fact["declEnd"]["line"],
                                 "seed_constants": sorted(data["selected_commands"][start, end]),
                                 "provided_constants": sorted(data["all_command_names"][start, end]),
                                 "sha256": sha_bytes(raw[start:end]), "oracleDeclarationFact": fact})
            else:
                removed.append((start, end))
                edits.append({"kind": "subtract-unselected-whole-declaration", "start": start, "end": end,
                              "old_sha256": sha_bytes(raw[start:end]), "replacement": ""})
        for fact in facts:
            if fact["kind"] == "command" and fact["syntaxKind"] == "Lean.Parser.Command.moduleDoc":
                start, end = position_span(fact)
                assert not covered(start, end, removed), (module, fact)
                removed.append((start, end))
                edits.append({"kind": "subtract-source-module-history", "start": start, "end": end,
                              "old_sha256": sha_bytes(raw[start:end]), "replacement": ""})
        for adjustment in (r for r in adjustments if r["module"] == module):
            start, end = adjustment["start"], adjustment["end"]
            choices = [fact for fact in facts if fact["kind"] == "command" and position_span(fact) == (start, end)]
            assert len(choices) == 1, (module, adjustment)
            assert choices[0]["syntaxKind"] in ("Lean.Parser.Command.open", "Lean.Parser.Command.variable"), choices[0]
            assert not any(a < end and start < b for a, b in selected_spans), adjustment
            assert not covered(start, end, removed), adjustment
            if "sha256" in adjustment:
                assert sha_bytes(raw[start:end]) == adjustment["sha256"], adjustment
            removed.append((start, end))
            edits.append({"kind": "explicit-audited-scaffolding-subtraction", "start": start, "end": end,
                          "old_sha256": sha_bytes(raw[start:end]), "replacement": "",
                          "reason": adjustment.get("reason", "See separate scoping-adjustment audit")})
        deleted_intervals = removed + [(hstart, hend)]
        available_providers = provider_ancestors[provider] | {provider}
        actual_retained_refs = set()
        for fact in facts:
            if fact["kind"] != "ref":
                continue
            start, end = position_span(fact)
            if covered(start, end, deleted_intervals):
                continue
            name = canonical_name(fact["const"], module)
            actual_retained_refs.add(name)
            if name not in graph:
                continue
            supply = constant_to_module.get(name)
            if supply not in available_providers:
                obligations.append({"module": module, "constant": name, "reference": fact,
                                    "insideRetainedDeclaration": covered(start, end, list(selected_spans)),
                                    "sourceOwner": graph[name]["module"], "kind": graph[name]["kind"],
                                    "mappedProvider": supply,
                                    "reason": "surviving-source-reference-not-provided-by-definition-import-context"})
        code = apply_edits(raw, edits)
        assert b"import SingularityLab" not in code
        path = output_dir / "Definitions" / ("Def_" + extension_name(module) + ".lean")
        source = sources[module]
        theorem_helpers = sorted(name for name in data["provided_constants"]
                                 if graph[name]["kind"] == "theorem")
        source_rows = [graph[name] for name in data["provided_constants"]]
        first_line = min(r["startLine"] for r in source_rows)
        last_line = max(r["endLine"] for r in source_rows)
        catalogue = ", ".join("`" + name + "`" for name in sorted(data["provided_constants"]))
        metadata = {
            "definition_name": extension_name(module),
            "definition_title": "Singularity Theorems II: " + module.rsplit(".", 1)[1] + " construction context",
            "natural_language_statement": (
                "This supplementary bundle retains the actual source definitions and the genuinely proved "
                "construction helpers from `" + module + "`. It extends the already published definition "
                "context of Singularity Theorems II, preserving every source hypothesis, binder scope, "
                "domain and normalization in the accompanying Lean declarations. Construction helpers "
                "have their real proofs here; no theorem stub or global causal-core assumption is used. "
                "The nine mission headline proofs remain separate theorem nodes.\n\n"
                "The retained source declaration catalogue is: " + catalogue + "."),
            "source": (
                "He Wang, Singularity Theorems Formalization, frozen source commit " + plan["sourceCommit"] +
                "; " + source["path"] + ", retained whole commands within lines " + str(first_line) +
                "–" + str(last_line) + ". Intended publication-snapshot source link: "
                "https://github.com/iphysresearch/singularity-theorems-formalization/blob/"
                "71bfd054da07a745863f0e1afdb08415dc7d9966/" + source["path"] +
                "#L" + str(first_line) + "-L" + str(last_line) +
                ". The GitHub mirror push is a separate publication operation."),
            "tags": ["singularity-theorems-formalization", "c2-causal-geometry", "definition-context", "full-proof-transfer"],
            "env": plan["mathlibRev"], "private": False}
        bundles.append({"module": module, "definition_name": extension_name(module), "platform_module": provider,
                        "path": relative(path), "imports": import_list,
                        "metadata": metadata,
                        "bundle_dependencies": provider_imports[provider],
                        "namespace_registrations": module_registrations if not registry_document else [],
                        "namespace_registration_names": [registration["namespace"] for registration in module_registrations],
                        "namespace_registry_path": relative(resolve(args.namespace_registry)) if registry_document else None,
                        "namespace_registry_sha256": sha(resolve(args.namespace_registry)) if registry_document else None,
                        "source_path": source["path"], "source_sha256": source["sha256"],
                        "oracle_path": relative(oracle_paths[module]), "oracle_sha256": sha(oracle_paths[module]),
                        "source_declarations": sorted(name for name in desired if graph[name]["module"] == module),
                        "provided_constants": sorted(data["provided_constants"]),
                        "scaffolding_generated_constants": sorted(data["scaffolding_constants"]),
                        "definition_embedded_theorem_kind_constants": theorem_helpers,
                        "retained_commands": retained,
                        "removed_commands": [{"start": a, "end": b} for a, b in sorted(removed)],
                        "edits": edits, "actual_retained_project_references": sorted(actual_retained_refs & graph.keys()),
                        "code_sha256": sha_bytes(code), "bytes": len(code), "lines": code.count(b"\n"),
                        "_code": code})

    report = {"status": "offline-reference-closure-report-not-Lean-validation",
              "plan": relative(plan_path), "plan_sha256": sha(plan_path),
              "obligation_count": len(obligations), "obligations": obligations,
              "new_bundles": len(bundles), "new_whole_command_source_constants": sum(len(b["provided_constants"]) for b in bundles),
              "already_published_extra_whole_command_members": dict(old_command_additional_members),
              "no_Lean_invocation": True, "no_platform_request": True}
    exclusive_json(report_path, report)
    if obligations and not args.allow_reference_obligations:
        raise SystemExit(f"No code emitted: {len(obligations)} retained-reference obligations. See {report_path}")
    # Publish no partial tree on failure above.  Refuse every existing file, even
    # if its current bytes happen to agree, to preserve iteration history.
    for bundle in bundles:
        assert not (ROOT / bundle["path"]).exists(), bundle["path"]
    for bundle in bundles:
        exclusive_bytes(ROOT / bundle["path"], bundle.pop("_code"))
    result = {"status": "generated-offline-unverified" if not obligations else "incomplete-preview-reference-obligations-open",
              "generatedAtUtc": datetime.now(timezone.utc).isoformat(),
              "sourceCommit": plan["sourceCommit"], "mathlibRev": plan["mathlibRev"],
              "plan": relative(plan_path), "plan_sha256": sha(plan_path),
              "input_sha256": {relative(p): sha(p) for p in [INVENTORY, IMPORTS, SOURCE_MANIFEST,
                  BASE / "PLATFORM_CONTEXT.json", BASE / "SOURCE_PROVIDED_CONSTANTS.json"] +
                  ([resolve(args.namespace_registrations)] if args.namespace_registrations else []) +
                  ([resolve(args.namespace_registry), Path(namespace_registry_r5.__file__)] if registry_document else [])},
              "moduleOrder": order, "bundles": bundles,
              "constant_to_module": dict(sorted(constant_to_module.items())),
              "provisional_regenerated_constant_mappings": regenerated_mappings,
              "spanless_semantic_constants_to_regenerate": sorted(name for name in desired if graph[name]["startLine"] == 0),
              "headline_theorems_in_definition_material": [],
              "existing_public_bundles_modified": False,
              "original_source_modules_imported": False,
              "theorem_stub_modules_imported": False,
              "source_declaration_bodies_edited": False,
              "closure_report": relative(report_path), "closure_report_sha256": sha(report_path),
              "reference_obligations": len(obligations),
              "required_gates": ["isolated exact-code Lean build", "original/staged actual type and definition value defeq",
                                 "all generated constants actual standard-three-axiom closure", "forbidden-token audit",
                                 "all public definitions PUBLISHED and byte-for-byte server readback"]}
    exclusive_json(manifest_path, result)
    print(json.dumps({"status": result["status"], "bundles": len(bundles),
                      "provided_new_source_constants": sum(len(b["provided_constants"]) for b in bundles),
                      "reference_obligations": len(obligations), "manifest": relative(manifest_path)}))


if __name__ == "__main__":
    main()
