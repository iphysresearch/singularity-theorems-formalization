#!/usr/bin/env python3
"""Fresh r9 problem preambles restoring original namespace ancestor lookup.

Only new supporting problem preambles change. Actual source AST namespace
commands supply the names; their proper Lean Name prefixes recreate the parent
lookup available in the original nested namespaces. Existing nine public
payloads and every already checked mirror / solution remain byte-for-byte.
"""
from copy import deepcopy
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

import proof_generator as base
import proof_generator_r6 as previous
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class ParentLookupGenerator(previous.WrapperHoistingGenerator):
    def active_context_with_original_namespace_creation(self, module, before):
        scopes = [{"namespace": "", "commands": [], "kind": "root"}]
        declarations = [(d["declStart"]["offset"], d["declEnd"]["offset"])
                        for d in self.s.decls[module]]
        for command in sorted(self.s.commands[module], key=lambda c: c["start"]["offset"]):
            start, end = base.position_range(command)
            if start >= before:
                break
            if any(base.covers(d, start, end) for d in declarations):
                continue
            kind = command["syntaxKind"]
            if kind == "Lean.Parser.Command.namespace":
                identifiers = base.token_texts(command, "identTokens")
                assert len(identifiers) == 1, (module, command)
                name, parent = identifiers[0]["text"], scopes[-1]["namespace"]
                full = (name.removeprefix("_root_.") if name.startswith("_root_.")
                        else parent + "." + name if parent else name)
                # Namespace Name components are parser-produced semantic data;
                # no source text matching determines the ancestor names.
                components = full.split(".")
                prefixes = [".".join(components[:i]) for i in range(1, len(components) + 1)]
                text = "namespace " + full + "\nend " + full + "\n"
                text += "".join("open " + prefix + "\n" for prefix in prefixes)
                scopes.append({"namespace": full, "kind": "namespace", "commands": [(start, text)]})
            elif kind == "Lean.Parser.Command.section":
                scopes.append({"namespace": scopes[-1]["namespace"], "commands": [], "kind": "section"})
            elif kind == "Lean.Parser.Command.end":
                assert len(scopes) > 1, (module, command, "scope underflow")
                scopes.pop()
            elif kind not in ("Lean.Parser.Command.moduleDoc", "Lean.Parser.Command.eoi"):
                scopes[-1]["commands"].append((start, self.s.raw[module][start:end].decode() + "\n"))
        active = sorted((entry for scope in scopes for entry in scope["commands"]), key=lambda e: e[0])
        return "".join(text for _, text in active)


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def main():
    parent = OUT / "GENERATED_PROOF_MANIFEST_r8.json"
    original = load(parent)
    plan_path = ROOT / original["plan_path"]
    definitions_path = ROOT / original["definition_manifest_path"]
    registry_path = ROOT / original["namespace_registry_path"]
    assert sha(plan_path) == original["plan_sha256"]
    assert sha(definitions_path) == original["definition_manifest_sha256"]
    assert sha(registry_path) == original["namespace_registry_sha256"]
    sources, plan, definitions = Sources(), load(plan_path), load(definitions_path)
    output, manifest_path = OUT / "generation_r9", OUT / "GENERATED_PROOF_MANIFEST_r9.json"
    assert not manifest_path.exists(), manifest_path
    generator = ParentLookupGenerator(sources, plan, definitions, output, registry_path)
    result = deepcopy(original)
    rewrites, changed, file_changes = {}, [], {}
    for row in result["nodes"]:
        old = next(n for n in original["nodes"] if n["source_declaration"] == row["source_declaration"])
        payload = generator.statement(row["source_declaration"], row["definition_imports"])
        assert payload["formal_statement"] == old["problem"]["formal_statement"], row["source_declaration"]
        assert {k: v for k, v in payload.items() if k != "preamble"} == {
            k: v for k, v in old["problem"].items() if k != "preamble"}, row["source_declaration"]
        if row["is_existing_target"]:
            assert payload == old["problem"], row["source_declaration"]
        if payload != old["problem"]:
            changed.append(row["source_declaration"])
        row["problem"] = payload
        slug = row["theorem_name"].replace(".", "_")
        destinations = {"stub_path": output / "platform/Theorems" / ("Thm_" + slug + ".lean"),
                        "mirror_path": output / "verified/Theorems" / ("Thm_" + slug + ".lean"),
                        "solution_path": output / "solutions/Solutions" / ("Sol_" + slug + ".lean")}
        fields = {"stub_path": "statement_sha256", "mirror_path": "mirror_sha256", "solution_path": "solution_sha256"}
        for key, destination in destinations.items():
            previous_path = ROOT / old[key]
            assert sha(previous_path) == old[fields[key]], previous_path
            data = (payload["preamble"] + "\n" + payload["formal_statement"] + "\n").encode() if key == "stub_path" else previous_path.read_bytes()
            write(destination, data)
            file_changes[old[key]] = {"path": str(destination.relative_to(ROOT)), "sha256": sha(destination)}
            row[key], row[fields[key]] = str(destination.relative_to(ROOT)), sha(destination)
            if key != "stub_path":
                assert row[fields[key]] == old[fields[key]], (key, row["source_declaration"])
        row["problem_path"] = row["stub_path"]
    for code in result["code_files"]:
        code.update(file_changes[code["path"]])
    result["status"] = "generated-new-problem-lexical-scope-repair-awaiting-statement-type-validation"
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    result["parent_proof_manifest_path"], result["parent_proof_manifest_sha256"] = str(parent.relative_to(ROOT)), sha(parent)
    result["generator_version"] = "r9-original-parent-namespace-lookup-in-new-problem-preambles"
    result["problem_scope_repair"] = {"changed_new_node_preambles": changed,
                                      "changed_new_node_preamble_count": len(changed),
                                      "changed_formal_statements": 0,
                                      "changed_existing_public_payloads": 0,
                                      "changed_mirrors": 0, "changed_solutions": 0,
                                      "namespace_sources": "official original AST namespace identifiers and their proper Lean Name prefixes"}
    result["generator_sources"][str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__).resolve())
    write_json(manifest_path, result)
    print(json.dumps(result["problem_scope_repair"], ensure_ascii=False))
    print(str(manifest_path), sha(manifest_path))


if __name__ == "__main__":
    main()
