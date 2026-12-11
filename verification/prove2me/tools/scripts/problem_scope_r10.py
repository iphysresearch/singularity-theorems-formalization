#!/usr/bin/env python3
"""Fresh r10: disambiguate retained scaffold project refs from original AST.

Ordinary project-constant occurrences become exact original fully qualified
names. In selective open commands, the namespace (rather than its relative
selectors) is qualified using the selectors' actual ConstantInfo parent; Lean
concatenates namespace and selector internally. No regular expressions are
used. Existing nine payloads, formal statements, mirrors and solutions stay
byte-for-byte.
"""
from copy import deepcopy
from datetime import datetime, timezone
import json
from pathlib import Path

import proof_generator as base
import problem_scope_r9 as previous
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class QualifiedScaffoldingGenerator(previous.ParentLookupGenerator):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.scaffold_qualification_facts = {}

    def scaffold_text(self, module, command):
        start, end = base.position_range(command)
        refs = [r for r in self.s.refs[module]
                if start <= r["start"]["offset"] < r["end"]["offset"] <= end
                and r["const"] in self.s.graph]
        changes = []
        evidence = []
        if command["syntaxKind"] == "Lean.Parser.Command.open" and refs:
            # Source selective opens are parser-certified; qualification of
            # selectors themselves would incorrectly duplicate the namespace.
            tokens = command["identTokens"]
            referenced_ranges = {base.position_range(r) for r in refs}
            namespace_tokens = [t for t in tokens if base.position_range(t["range"]) not in referenced_ranges]
            assert len(namespace_tokens) == 1, (module, command, "unsupported multi-namespace selective open")
            parents = set()
            for r in refs:
                selector, = [t for t in tokens if base.position_range(t["range"]) == base.position_range(r)]
                name = r["const"]
                assert name not in self.rename, (name, "Selective-open rename needs a separate alias interface")
                suffix = "." + selector["text"]
                assert name.endswith(suffix), (module, name, selector)
                parents.add(name[:-len(suffix)])
            assert len(parents) == 1, (module, parents)
            target = parents.pop()
            token = namespace_tokens[0]
            a, z = base.position_range(token["range"])
            changes.append((a-start, z-start, target.encode(), "qualify-selective-open-namespace"))
            evidence.append({"kind": "selective-open-namespace-from-resolved-selector-parents",
                             "namespace_identifier_token": token, "replacement": target,
                             "original_project_reference_facts": refs})
        else:
            for r in refs:
                assert not self.s.graph[r["const"]]["isPrivate"], (module, r, "private scaffold reference")
                target = self.rename.get(r["const"], r["const"])
                a, z = base.position_range(r)
                changes.append((a-start, z-start, target.encode(), "qualify-original-project-reference"))
                evidence.append({"kind": "actual-project-constant-reference-FQN",
                                 "original_project_reference_fact": r, "replacement": target})
        if changes:
            key = module + ":" + str(start)
            self.scaffold_qualification_facts[key] = {
                "source_module": module, "source_sha256": self.s.manifest[module]["sha256"],
                "oracle_path": str(self.s.oracles[module].relative_to(ROOT)),
                "oracle_sha256": sha(self.s.oracles[module]), "command_fact": command,
                "edits": evidence}
        return base.edits(self.s.raw[module][start:end], changes).decode() + "\n"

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
                scopes[-1]["commands"].append((start, self.scaffold_text(module, command)))
        active = sorted((entry for scope in scopes for entry in scope["commands"]), key=lambda e: e[0])
        return "".join(text for _, text in active)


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
        assert sha(path) == original[key], path
    output, manifest_path = OUT / "generation_r10", OUT / "GENERATED_PROOF_MANIFEST_r10.json"
    assert not manifest_path.exists(), manifest_path
    generator = QualifiedScaffoldingGenerator(Sources(), load(plan_path), load(defs_path), output, registry_path)
    result = deepcopy(original)
    changed, file_changes = [], {}
    for row in result["nodes"]:
        old_problem = row["problem"]
        payload = generator.statement(row["source_declaration"], row["definition_imports"])
        assert {k: v for k, v in payload.items() if k != "preamble"} == {
            k: v for k, v in old_problem.items() if k != "preamble"}, row["source_declaration"]
        if row["is_existing_target"]:
            assert payload == old_problem, row["source_declaration"]
        if payload != old_problem:
            changed.append(row["source_declaration"])
        row["problem"] = payload
        slug = row["theorem_name"].replace(".", "_")
        destinations = {"stub_path": output / "platform/Theorems" / ("Thm_" + slug + ".lean"),
                        "mirror_path": output / "verified/Theorems" / ("Thm_" + slug + ".lean"),
                        "solution_path": output / "solutions/Solutions" / ("Sol_" + slug + ".lean")}
        fields = {"stub_path": "statement_sha256", "mirror_path": "mirror_sha256", "solution_path": "solution_sha256"}
        for key, destination in destinations.items():
            old_path = ROOT / row[key]
            assert sha(old_path) == row[fields[key]], old_path
            data = (payload["preamble"] + "\n" + payload["formal_statement"] + "\n").encode() if key == "stub_path" else old_path.read_bytes()
            write(destination, data)
            file_changes[row[key]] = {"path": str(destination.relative_to(ROOT)), "sha256": sha(destination)}
            if key != "stub_path":
                assert sha(destination) == row[fields[key]], (key, row["source_declaration"])
            row[key], row[fields[key]] = str(destination.relative_to(ROOT)), sha(destination)
        row["problem_path"] = row["stub_path"]
    for code in result["code_files"]:
        code.update(file_changes[code["path"]])
    result["status"] = "generated-project-scaffold-reference-disambiguation-awaiting-statement-type-validation"
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    result["parent_proof_manifest_path"], result["parent_proof_manifest_sha256"] = str(parent.relative_to(ROOT)), sha(parent)
    result["generator_version"] = "r10-authoritative-project-scaffolding-reference-disambiguation"
    result["scaffold_reference_repair"] = {"changed_new_node_preambles": changed,
                                           "changed_new_node_preamble_count": len(changed),
                                           "changed_formal_statements": 0, "changed_existing_public_payloads": 0,
                                           "changed_mirrors": 0, "changed_solutions": 0,
                                           "authoritative_edit_commands": generator.scaffold_qualification_facts}
    result["generator_sources"][str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__).resolve())
    write_json(manifest_path, result)
    print(json.dumps({"changed_new_node_preambles": len(changed),
                      "authoritative_scaffold_commands": len(generator.scaffold_qualification_facts),
                      "changed_formal_statements": 0, "changed_mirrors": 0, "changed_solutions": 0}))
    print(str(manifest_path), sha(manifest_path))


if __name__ == "__main__":
    main()
