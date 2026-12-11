#!/usr/bin/env python3
"""r11: from r9, qualify only six source selective-open namespace tokens.

No ordinary project term references are rewritten. The source commands and
resolved selected constants bind each namespace qualification. All formal
statements, completed proof files, and nine existing public payloads are copied
unchanged from r9. The failed broader r10 repair remains historical.
"""
from copy import deepcopy
from datetime import datetime, timezone
import json
from pathlib import Path

import proof_generator as base
import problem_scope_r9 as previous
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class SelectiveOpenGenerator(previous.ParentLookupGenerator):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.selective_open_edits = {}

    def selective_open_text(self, module, command):
        start, end = base.position_range(command)
        refs = [r for r in self.s.refs[module] if r["const"] in self.s.graph
                and start <= r["start"]["offset"] < r["end"]["offset"] <= end]
        if command["syntaxKind"] != "Lean.Parser.Command.open" or not refs:
            return self.s.raw[module][start:end].decode() + "\n"
        assert [t["text"] for t in command["atomTokens"]] == ["open", "(", ")"], (module, command)
        tokens = command["identTokens"]
        selector_ranges = {base.position_range(r) for r in refs}
        namespace_token, = [t for t in tokens if base.position_range(t["range"]) not in selector_ranges]
        parents = set()
        for reference in refs:
            selector, = [t for t in tokens if base.position_range(t["range"]) == base.position_range(reference)]
            suffix = "." + selector["text"]
            assert reference["const"].endswith(suffix)
            parents.add(reference["const"][:-len(suffix)])
        namespace, = parents
        assert namespace_token["text"] == "Minkowski" and namespace == "SingularityLab.Geometry.Minkowski"
        assert {r["const"] for r in refs} == {namespace + ".E4", namespace + ".ev"}
        a, z = base.position_range(namespace_token["range"])
        self.selective_open_edits[module + ":" + str(start)] = {
            "source_module": module, "source_sha256": self.s.manifest[module]["sha256"],
            "oracle_path": str(self.s.oracles[module].relative_to(ROOT)),
            "oracle_sha256": sha(self.s.oracles[module]), "command_fact": command,
            "namespace_identifier_token": namespace_token, "resolved_project_selector_facts": refs,
            "replacement_namespace": namespace}
        return base.edits(self.s.raw[module][start:end], [(a-start, z-start, namespace.encode(),
                         "qualify-only-source-selective-open-namespace")]).decode() + "\n"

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
                identifier, = command["identTokens"]
                name, parent = identifier["text"], scopes[-1]["namespace"]
                full = (name.removeprefix("_root_.") if name.startswith("_root_.")
                        else parent + "." + name if parent else name)
                components = full.split(".")
                prefixes = [".".join(components[:i]) for i in range(1, len(components) + 1)]
                text = "namespace " + full + "\nend " + full + "\n"
                text += "".join("open " + prefix + "\n" for prefix in prefixes)
                scopes.append({"namespace": full, "kind": "namespace", "commands": [(start, text)]})
            elif kind == "Lean.Parser.Command.section":
                scopes.append({"namespace": scopes[-1]["namespace"], "commands": [], "kind": "section"})
            elif kind == "Lean.Parser.Command.end":
                assert len(scopes) > 1
                scopes.pop()
            elif kind not in ("Lean.Parser.Command.moduleDoc", "Lean.Parser.Command.eoi"):
                scopes[-1]["commands"].append((start, self.selective_open_text(module, command)))
        return "".join(text for _, text in sorted((e for scope in scopes for e in scope["commands"]), key=lambda e: e[0]))


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def main():
    parent = OUT / "GENERATED_PROOF_MANIFEST_r9.json"
    original = load(parent)
    plan_path, defs_path = ROOT / original["plan_path"], ROOT / original["definition_manifest_path"]
    registry_path = ROOT / original["namespace_registry_path"]
    for path, key in [(plan_path, "plan_sha256"), (defs_path, "definition_manifest_sha256"),
                      (registry_path, "namespace_registry_sha256")]:
        assert sha(path) == original[key]
    output, manifest_path = OUT / "generation_r11b", OUT / "GENERATED_PROOF_MANIFEST_r11.json"
    assert not manifest_path.exists()
    generator = SelectiveOpenGenerator(Sources(), load(plan_path), load(defs_path), output, registry_path)
    result, changed, file_changes = deepcopy(original), [], {}
    for row in result["nodes"]:
        old = row["problem"]
        payload = generator.statement(row["source_declaration"], row["definition_imports"])
        assert {k: v for k, v in payload.items() if k != "preamble"} == {k: v for k, v in old.items() if k != "preamble"}
        if row["is_existing_target"]:
            assert payload == old
        # Exact generated predecessor line is certified above by source AST;
        # verify there is no broader text delta, including ordinary term refs.
        assert payload["preamble"] == old["preamble"].replace(
            "open Minkowski (E4 ev)\n", "open SingularityLab.Geometry.Minkowski (E4 ev)\n")
        if payload != old:
            changed.append(row["source_declaration"])
        row["problem"] = payload
        slug = row["theorem_name"].replace(".", "_")
        destinations = {"stub_path": output / "platform/Theorems" / ("Thm_" + slug + ".lean"),
                        "mirror_path": output / "verified/Theorems" / ("Thm_" + slug + ".lean"),
                        "solution_path": output / "solutions/Solutions" / ("Sol_" + slug + ".lean")}
        fields = {"stub_path": "statement_sha256", "mirror_path": "mirror_sha256", "solution_path": "solution_sha256"}
        for key, destination in destinations.items():
            old_path = ROOT / row[key]
            assert sha(old_path) == row[fields[key]]
            data = (payload["preamble"] + "\n" + payload["formal_statement"] + "\n").encode() if key == "stub_path" else old_path.read_bytes()
            write(destination, data)
            file_changes[row[key]] = {"path": str(destination.relative_to(ROOT)), "sha256": sha(destination)}
            if key != "stub_path":
                assert sha(destination) == row[fields[key]]
            row[key], row[fields[key]] = str(destination.relative_to(ROOT)), sha(destination)
        row["problem_path"] = row["stub_path"]
    for code in result["code_files"]:
        code.update(file_changes[code["path"]])
    # Six such commands occur in the source-owner universe, but only SG36Main's
    # command survives in any new node preamble. The other five belong to source
    # definition modules and must not create invented problem-side changes.
    assert set(generator.selective_open_edits) == {"SingularityLab.Geometry.SG36Main:997"}
    assert changed == ["SingularityLab.Geometry.SG36Spec.futureSignPersists"]
    result["status"] = "generated-minimal-selective-open-repair-awaiting-statement-type-validation"
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    result["parent_proof_manifest_path"], result["parent_proof_manifest_sha256"] = str(parent.relative_to(ROOT)), sha(parent)
    result["generator_version"] = "r11-only-the-consumed-certified-source-selective-open-namespace-token"
    result["selective_open_repair"] = {"changed_new_node_preambles": changed,
                                      "changed_new_node_preamble_count": len(changed),
                                      "source_command_count": len(generator.selective_open_edits),
                                      "source_command_edits": generator.selective_open_edits,
                                      "changed_formal_statements": 0, "changed_existing_public_payloads": 0,
                                      "changed_mirrors": 0, "changed_solutions": 0,
                                      "ordinary_term_reference_rewrites": 0}
    result["generator_sources"][str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__).resolve())
    write_json(manifest_path, result)
    print(json.dumps({"changed_new_node_preambles": len(changed), "source_selective_open_commands": len(generator.selective_open_edits),
                      "ordinary_term_reference_rewrites": 0, "changed_formal_statements": 0,
                      "changed_mirrors": 0, "changed_solutions": 0}))
    print(str(manifest_path), sha(manifest_path))


if __name__ == "__main__":
    main()
