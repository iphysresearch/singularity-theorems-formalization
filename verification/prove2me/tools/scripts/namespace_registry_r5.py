#!/usr/bin/env python3
"""Recover the original source namespace registry without declaring constants.

All namespace names come from official source AST scope commands or proper
Lean Name prefixes of public source-spanned ConstantInfo inventory rows.  An
empty namespace/end pair merely preserves the original name-resolution
environment; it is not an importable mathematical provider or a new premise.
This module is pure offline Python and never invokes Lean or the platform.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "release/c2_fullproof_20261211"
INVENTORY = ROOT / "notes/SG_RELEASE_DRAFT_20261210/DECLARATIONS.jsonl"
SOURCES = ROOT / "notes/SG_RELEASE_DRAFT_20261210/PRODUCTION_SOURCES.json"
IMPORTS = ROOT / "notes/SG_RELEASE_DRAFT_20261210/MODULE_IMPORTS.jsonl"


def load(path: Path) -> Any:
    return json.loads(path.read_text())


def jsonl(path: Path) -> list[dict[str, Any]]:
    return [json.loads(line) for line in path.read_text().splitlines() if line]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def relative(path: Path) -> str:
    return str(path.resolve().relative_to(ROOT))


def prefix_names(name: str) -> list[str]:
    """Proper component prefixes of authoritative Lean Name data, never text code."""
    result = []
    while "." in name:
        name = name.rsplit(".", 1)[0]
        result.append(name)
    return result


def build_registry(plan_path: Path, oracle_dir: Path) -> dict[str, Any]:
    plan = load(plan_path)
    modules = list(plan["moduleOrderIncludingImportOnly"])
    source_rows = {row["module"]: row for row in load(SOURCES)["files"]}
    declarations = jsonl(INVENTORY)
    inventory_sha256 = sha(INVENTORY)
    imports = {row["module"]: row["imports"] for row in jsonl(IMPORTS)}
    ancestors: dict[str, set[str]] = {}
    for module in modules:
        ancestors[module] = set()
        for parent in imports[module]:
            if parent in modules:
                assert parent in ancestors, (module, parent, "original import order drift")
                ancestors[module].add(parent)
                ancestors[module] |= ancestors[parent]
    for module, expected in plan["moduleAncestors"].items():
        assert ancestors[module] == set(expected), module
    registrations: dict[str, dict[str, Any]] = {}
    bindings = {}
    counts = {"namespaceCommands": 0, "sectionCommands": 0, "endCommands": 0}
    scope_validation = []
    for module in modules:
        row = source_rows[module]
        source_path = ROOT / row["path"]
        oracle_path = oracle_dir / (module.replace(".", "_") + ".jsonl")
        assert sha(source_path) == row["sha256"], (module, "frozen source drift")
        assert oracle_path.is_file(), (module, "missing official source oracle")
        facts = jsonl(oracle_path)
        raw = source_path.read_bytes()
        bindings[module] = {"sourcePath": row["path"], "sourceSha256": row["sha256"],
                            "oraclePath": relative(oracle_path), "oracleSha256": sha(oracle_path)}
        decls = [f for f in facts if f["kind"] == "decl"]
        stack = [{"kind": "root", "namespace": "", "evidence": []}]
        local_counts = {"namespaceCommands": 0, "sectionCommands": 0, "endCommands": 0}
        for fact in sorted((f for f in facts if f["kind"] == "command"),
                           key=lambda f: f["start"]["offset"]):
            start, end = fact["start"]["offset"], fact["end"]["offset"]
            if any(d["declStart"]["offset"] <= start and end <= d["declEnd"]["offset"] for d in decls):
                continue
            kind = fact["syntaxKind"]
            if kind == "Lean.Parser.Command.namespace":
                tokens = fact["identTokens"]
                assert len(tokens) == 1, (module, fact)
                token = tokens[0]
                a, z = token["range"]["start"]["offset"], token["range"]["end"]["offset"]
                identifier = raw[a:z].decode()
                assert identifier == token["text"], (module, token)
                parent = stack[-1]["namespace"]
                full = (identifier[len("_root_."):] if identifier.startswith("_root_.")
                        else parent + "." + identifier if parent else identifier)
                context = stack[-1]["evidence"] + [{"command": fact, "identifierToken": token,
                                                   "parentNamespace": parent, "fullNamespace": full}]
                stack.append({"kind": "namespace", "namespace": full, "evidence": context})
                registration = registrations.setdefault(full, {"namespace": full,
                    "headerCode": "namespace " + full + "\nend " + full + "\n", "owners": {}})
                registration["owners"].setdefault(module,
                    {"kind": "actual-source-AST-namespace-scope", "sourceModule": module,
                     **bindings[module], "scopeNamespaceCommands": context})
                local_counts["namespaceCommands"] += 1
            elif kind == "Lean.Parser.Command.section":
                stack.append({"kind": "section", "namespace": stack[-1]["namespace"],
                              "evidence": stack[-1]["evidence"]})
                local_counts["sectionCommands"] += 1
            elif kind == "Lean.Parser.Command.end":
                assert len(stack) > 1, (module, fact, "namespace/section scope underflow")
                stack.pop()
                local_counts["endCommands"] += 1
        assert len(stack) == 1, (module, "unclosed original AST scope", stack)
        scope_validation.append({"module": module, "balanced": True, **local_counts})
        for key, value in local_counts.items():
            counts[key] += value

    ast_count = len(registrations)
    # A public source declaration written with a dotted binding also creates
    # its proper namespace prefixes without an explicit namespace command.
    # Use only proper prefixes; the constant itself never qualifies merely
    # because it exists.  Exclude source-less compiler helpers and privates.
    for row in sorted(declarations, key=lambda r: r["name"]):
        if row["module"] not in bindings or row["isPrivate"] or row["startLine"] == 0:
            continue
        for prefix in prefix_names(row["userName"]):
            if not prefix.startswith("SingularityLab"):
                continue
            assert row["userName"].startswith(prefix + ".") and prefix != row["userName"]
            registration = registrations.setdefault(prefix, {"namespace": prefix,
                "headerCode": "namespace " + prefix + "\nend " + prefix + "\n", "owners": {}})
            registration["owners"].setdefault(row["module"],
                {"kind": "proper-prefix-of-actual-public-source-ConstantInfo-userName",
                    "inventoryPath": relative(INVENTORY), "inventorySha256": inventory_sha256,
                    "sourceModule": row["module"], **bindings[row["module"]],
                    "constantName": row["name"], "constantUserName": row["userName"],
                    "constantKind": row["kind"], "constantStartLine": row["startLine"],
                    "constantEndLine": row["endLine"], "isPrivate": False,
                    "properPrefixComponentCount": len(prefix.split("."))})
    ordered = [registrations[name] for name in sorted(registrations, key=lambda n: (len(n.split(".")), n))]
    for registration in ordered:
        registration["ownerModules"] = sorted(registration["owners"])
    header = "".join(row["headerCode"] for row in ordered)
    return {"status": "source-bound-global-namespace-context-not-mathematical-content",
            "sourceCommit": plan["sourceCommit"], "planPath": relative(plan_path), "planSha256": sha(plan_path),
            "inventoryPath": relative(INVENTORY), "inventorySha256": inventory_sha256,
            "productionSourcesPath": relative(SOURCES), "productionSourcesSha256": sha(SOURCES),
            "moduleImportsPath": relative(IMPORTS), "moduleImportsSha256": sha(IMPORTS),
            "oracleDirectory": relative(oracle_dir), "moduleBindings": bindings,
            "scope": "only-original-strict-ancestor-namespace-union-of-each-generated-unit-source-modules",
            "appliesToModules": modules, "registrations": ordered, "headerCode": header,
            "moduleAncestors": {module: sorted(ancestors[module]) for module in modules},
            "headerCodeSha256": hashlib.sha256(header.encode()).hexdigest(),
            "counts": {"participatingSourceModules": len(modules), **counts,
                       "distinctExplicitASTNamespaces": ast_count,
                       "additionalProperConstantInfoPrefixes": len(ordered) - ast_count,
                       "registeredNamespaces": len(ordered)},
            "scopeValidation": scope_validation, "expectedNewMathematicalConstants": 0,
            "requiredGates": ["actual isolated elaboration", "original/staged kernel type and definition-value equality",
                              "actual generated-constant footprint and standard-three-axiom audit"],
            "noLeanInvocation": True, "noPlatformRequest": True}


def registration_rows_for_modules(document: dict[str, Any], source_modules: list[str] | set[str]) -> list[dict[str, Any]]:
    """Restore namespaces visible through actual original imports only.

    Explicit namespace commands of each current source module remain in its
    skeleton.  They are not prematurely hoisted unless another source module
    genuinely imported them in the original project.
    """
    visible_owners = set()
    for module in source_modules:
        assert module in document["moduleAncestors"], module
        visible_owners.update(document["moduleAncestors"][module])
    return [row for row in document["registrations"] if visible_owners.intersection(row["ownerModules"])]


def registration_code_for_modules(document: dict[str, Any], source_modules: list[str] | set[str]) -> str:
    return "".join(row["headerCode"] for row in registration_rows_for_modules(document, source_modules))


def validate_registry(path: Path) -> dict[str, Any]:
    document = load(path)
    rebuilt = build_registry(ROOT / document["planPath"], ROOT / document["oracleDirectory"])
    compare = {key: value for key, value in document.items() if key != "generatedAtUtc"}
    assert compare == rebuilt, "Namespace registry differs from source AST / actual source ConstantInfo reconstruction"
    return document


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN_r2.json")
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--output", type=Path, default=OUT / "NAMESPACE_REGISTRY_r5.json")
    args = parser.parse_args()
    for key in ("plan", "oracles", "output"):
        if not getattr(args, key).is_absolute():
            setattr(args, key, ROOT / getattr(args, key))
    result = build_registry(args.plan, args.oracles)
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    with args.output.open("x") as handle:
        json.dump(result, handle, ensure_ascii=False, indent=2)
        handle.write("\n")
    print(json.dumps({"output": relative(args.output), **result["counts"]}))


if __name__ == "__main__":
    main()
