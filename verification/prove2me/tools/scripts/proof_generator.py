#!/usr/bin/env python3
"""Generate exact-source proof nodes, inline helpers and standalone solutions.

No Lean/API execution. Every source cut, rename, modifier edit and proof cut is
backed by official Stage 2 parser/elaborator ranges. Existing nine published
problem payloads are reused unchanged. Generated files are not verification.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

from proof_graph import Sources, ROOT, OUT, BASE, load, sha, write_json


def digest(data):
    return hashlib.sha256(data).hexdigest()


def position_range(value):
    return value["start"]["offset"], value["end"]["offset"]


def covers(interval, start, end):
    return interval[0] <= start and end <= interval[1]


def edits(raw, changes):
    """Apply disjoint certified source edits, including token-boundary inserts."""
    unique = {}
    for a, b, text, why in changes:
        assert 0 <= a <= b <= len(raw), (a, b, why)
        key = (a, b)
        if key in unique:
            assert unique[key][0] == text, (key, unique[key], text, why)
        unique[key] = (text, why)
    previous = len(raw)
    result = raw
    for (a, b), (replacement, why) in sorted(unique.items(), reverse=True):
        assert b <= previous, (a, b, previous, why)
        result = result[:a] + replacement + result[b:]
        previous = a
    return result


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(text if isinstance(text, bytes) else text.encode())


def token_texts(command, key):
    assert key in command, (command["syntaxKind"], "Enhanced AST tokens missing", key)
    return command[key]


class Generator:
    def __init__(self, source, plan, definitions, output_dir):
        self.s, self.g, self.plan = source, source.graph, plan
        self.definition_manifest = definitions
        self.output = output_dir
        self.providers = definitions["constant_to_module"]
        self.embedded = set(plan["defEmbeddedClosureDeclarations"])
        self.names = set(plan["nodePlan"])
        self.rename = plan["renameMap"]
        self.mod_rank = {m: i for i, m in enumerate(self.s.module_order)}
        self.node_names = {n: plan["nodePlan"][n]["theorem_name"] for n in self.names}
        self.source_refs = {n: set(v) for n, v in plan.get("sourceReferenceDependencies", {}).items()}
        self.file_records = []
        self.proof_local_regenerations = defaultdict(list)
        self.all_node_modules = {n: "Theorems.Thm_" + self.node_names[n].replace(".", "_")
                                 for n in self.names}
        # Include all accepted context paths in the manifest, without writing or
        # changing their bytes. The root stages one unified import tree.
        self.context_modules = {"Definitions.Def_" + b["definition_name"]: b
                                for b in self.s.context["bundles"]}
        self.definition_bundles = {b["platform_module"]: b for b in definitions["bundles"]}

    def private_aux(self, node):
        user = self.g[node]["userName"]
        namespace = user.rsplit(".", 1)[0]
        leaf = "__p2m_sourceProof_" + digest(node.encode())[:16]
        return namespace + "." + leaf, leaf

    def command_context(self, module, before):
        """Flatten exactly active namespace/section scaffolding before a decl.

        Namespace names and command identities are read from AST token facts,
        never by source text matching. Closed scope commands are discarded.
        """
        scopes = [{"namespace": "", "commands": [], "kind": "root"}]
        declaration_spans = [(d["declStart"]["offset"], d["declEnd"]["offset"])
                             for d in self.s.decls[module]]
        for command in sorted(self.s.commands[module], key=lambda c: c["start"]["offset"]):
            start, end = position_range(command)
            if start >= before:
                break
            if any(covers(d, start, end) for d in declaration_spans):
                continue
            kind = command["syntaxKind"]
            if kind == "Lean.Parser.Command.namespace":
                identifiers = token_texts(command, "identTokens")
                assert len(identifiers) == 1, (module, command)
                name = identifiers[0]["text"]
                parent = scopes[-1]["namespace"]
                full = (name.removeprefix("_root_.") if name.startswith("_root_.")
                        else parent + "." + name if parent else name)
                scopes.append({"namespace": full, "kind": "namespace",
                               "commands": [(start, "open " + full + "\n")]})
            elif kind == "Lean.Parser.Command.section":
                scopes.append({"namespace": scopes[-1]["namespace"],
                               "commands": [], "kind": "section"})
            elif kind == "Lean.Parser.Command.end":
                assert len(scopes) > 1, (module, command, "scope underflow")
                scopes.pop()
            elif kind not in ("Lean.Parser.Command.moduleDoc", "Lean.Parser.Command.eoi"):
                # The selected context can contain global/local notations and
                # aliases. Source declarations themselves are supplied by Defs.
                text = self.s.raw[module][start:end].decode() + "\n"
                scopes[-1]["commands"].append((start, text))
        active = sorted((entry for scope in scopes for entry in scope["commands"]), key=lambda e: e[0])
        return "".join(text for _, text in active)

    def binding_replacement(self, node, decl, replacement_full):
        original = decl["nameText"]
        assert original is not None and decl.get("bindingRange"), node
        source_full = self.g[node]["userName"]
        if original.startswith("_root_."):
            assert source_full == original.removeprefix("_root_."), (source_full, original)
            return "_root_." + replacement_full
        assert source_full.endswith(original), (source_full, original)
        common_prefix = source_full[:-len(original)]
        assert replacement_full.startswith(common_prefix), (node, replacement_full, common_prefix)
        relative = replacement_full[len(common_prefix):]
        return relative

    def rename_ref_edits(self, module, intervals, *, skip=()):
        changes = []
        for reference in self.s.refs[module]:
            a, b = position_range(reference)
            if reference["const"] not in self.rename:
                continue
            if not any(covers(i, a, b) for i in intervals):
                continue
            if any(covers(i, a, b) for i in skip):
                continue
            changes.append((a, b, self.rename[reference["const"]].encode(),
                            "authoritative-reference-ASCII-rename"))
        return changes

    def statement(self, node, definition_imports):
        """New supporting node payload; existing targets bypass regeneration."""
        if node in self.s.targets:
            return dict(self.s.target_rows[node]["problem"])
        row = self.g[node]
        module = row["module"]
        d = self.s.declaration(node)
        a, b = d["declStart"]["offset"], d["valStart"]["offset"]
        assert d.get("bindingRange") and d.get("keywordRange"), (node, "missing enhanced ranges")
        ba, bb = position_range(d["bindingRange"])
        changes = [(ba, bb, self.node_names[node].encode(), "fully-qualified-statement-binding")]
        removed = []
        for key in ("docstring", "privateTok", "protectedTok"):
            if d.get(key):
                x, y = position_range(d[key])
                changes.append((x, y, b"", "strip-statement-" + key))
                removed.append((x, y))
        # `include hs in theorem` is a scoped wrapper; hoist the exact AST
        # identifiers to the preamble rather than leaving a leading wrapper.
        matching_commands = [c for c in self.s.commands[module]
                             if position_range(c) == (d["declStart"]["offset"], d["declEnd"]["offset"])]
        assert len(matching_commands) == 1, (node, matching_commands)
        command = matching_commands[0]
        keyword_a, _ = position_range(d["keywordRange"])
        atoms = [t for t in token_texts(command, "atomTokens")
                 if position_range(t["range"])[0] < keyword_a]
        hoisted = []
        for index, atom in enumerate(atoms):
            if atom["text"] not in ("include", "omit"):
                continue
            ends = [t for t in atoms[index + 1:] if t["text"] == "in"]
            assert ends, (node, "include wrapper has no in token")
            stop = ends[0]
            x, _ = position_range(atom["range"])
            _, y = position_range(stop["range"])
            ids = [t["text"] for t in token_texts(command, "identTokens")
                   if x <= position_range(t["range"])[0] < position_range(stop["range"])[0]]
            assert ids, (node, "empty include wrapper")
            hoisted.append(atom["text"] + " " + " ".join(ids) + "\n")
            changes.append((x, y, b"", "hoist-include-wrapper"))
            removed.append((x, y))
        changes += self.rename_ref_edits(module, [(a, b)], skip=[(ba, bb)] + removed)
        # Absolute byte edits are evaluated on the full original then sliced by
        # applying equivalent offsets to this one authoritative header fragment.
        header_changes = [(x-a, y-a, text, why) for x, y, text, why in changes]
        head = edits(self.s.raw[module][a:b], header_changes).decode().strip()
        preamble = "".join("import " + m + "\n" for m in ["Mathlib"] + definition_imports)
        preamble += "\n" + self.command_context(module, a) + "".join(hoisted)
        formal = head + " := by sorry"
        doc = ""
        if d.get("docstring"):
            x, y = position_range(d["docstring"])
            doc = self.s.raw[module][x:y].decode()
            # Delimiter removal is at the parser-certified doc-comment span.
            assert doc.startswith("/--") and doc.endswith("-/"), (node, doc[:25])
            doc = doc[3:-2].strip()
        title = self.node_names[node].rsplit(".", 1)[-1].replace("_", " ")
        prose = (doc + "\n\n" if doc else "") + (
            "This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. "
            "It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.\n\n"
            "Exact quantified source type:\n```lean\n" + row["type"] + "\n```")
        source_path = self.s.manifest[module]["path"]
        intended_link = ("https://github.com/iphysresearch/singularity-theorems-formalization/"
                         "blob/71bfd054da07a745863f0e1afdb08415dc7d9966/" + source_path
                         + "#L" + str(d["declStart"]["line"]) + "-L" + str(d["declEnd"]["line"]))
        source = ("He Wang, Singularity Theorems Formalization, frozen development commit "
                  + self.plan["sourceCommit"] + "; " + source_path + ", " + node
                  + ", lines " + str(d["declStart"]["line"]) + "–" + str(d["declEnd"]["line"])
                  + ". The exact source statement and its genuine source proof are transferred without adding hypotheses. "
                  "Intended source link " + intended_link
                  + ". GitHub mirror push has not been confirmed and is tracked separately.")
        return {"theorem_name": self.node_names[node], "theorem_title": title,
                "preamble": preamble, "formal_statement": formal,
                "natural_language_statement": prose, "source": source,
                "tags": ["singularity-theorems-formalization", "c2-causal-geometry", "hawking-penrose"]}

    def selected_definition_imports(self, source_names, modules, *, owner_node):
        dependencies = set()
        needed = set()
        for name in source_names:
            row = self.g[name]
            needed |= set(row["typeDeps"] + row["valueDeps"])
            needed |= self.source_refs.get(name, set())
        for module in modules:
            needed |= self.s.scaffolding_refs(module)
        for name in needed:
            if name in self.providers:
                dependencies.add(self.providers[name])
            elif name in self.s.stops:
                # Existing public scalar proof stop has its own theorem module;
                # no such stop currently occurs in the C2 source proof graph.
                raise AssertionError((name, "Public stop has no definition provider"))
            elif name in self.embedded:
                # Some matcher defs are generated inside theorem proofs and
                # have no independent source command. They belong to the full
                # semantic closure but must be regenerated by that proof, not
                # imported from a fictitious Def provider. Require its genuine
                # source parent to be selected in this exact solution.
                if name in self.g and self.g[name]["startLine"] == 0:
                    parent = name
                    while "." in parent:
                        parent = parent.rsplit(".", 1)[0]
                        if parent in source_names and self.g[parent]["startLine"] > 0:
                            self.proof_local_regenerations[owner_node].append(
                                {"constant": name, "regenerated_by_source_parent": parent})
                            break
                    else:
                        parent = None
                    if parent:
                        continue
                raise AssertionError((name, "Embedded definition provider missing"))
        # Preserve the selected original import context, including all instances.
        # Extra Def imports are harmless and avoid erasing necessary typeclass
        # side effects that never survive in final proof terms.
        source_context = set(modules)
        for module in modules:
            source_context |= self.s.ancestors[module]
        for original, bundle in ((b["module"], b) for b in self.s.context["bundles"]):
            if original in source_context:
                dependencies.add("Definitions.Def_" + bundle["definition_name"])
        for platform, bundle in self.definition_bundles.items():
            if bundle["module"] in source_context:
                dependencies.add(platform)
        return sorted(dependencies)

    def module_body(self, module, selected, *, main_node=None, solution=False):
        raw, declarations = self.s.raw[module], self.s.decls[module]
        chosen = defaultdict(list)
        for name in selected:
            if self.g[name]["module"] != module:
                continue
            d = self.s.declaration(name)
            assert d is not None, (name, "proof helper without declaration command")
            chosen[d["declStart"]["offset"]].append(name)
        header, = [f for f in self.s.facts[module] if f["kind"] == "header"]
        changes = [(header["start"]["offset"], header["end"]["offset"], b"", "remove-source-header")]
        retained, removed = [], []
        for d in declarations:
            a, b = d["declStart"]["offset"], d["declEnd"]["offset"]
            if a not in chosen:
                changes.append((a, b, b"", "subtract-unselected-declaration"))
                removed.append((a, b))
                continue
            names = chosen[a]
            assert d.get("keywordRange"), (module, names, "enhanced keyword range missing")
            assert d.get("bindingRange"), (module, names, "enhanced binding range missing")
            is_main = main_node in names if main_node else False
            public_nodes = set(names) & self.names
            assert not public_nodes - ({main_node} if is_main else set()), (
                "Different public nodes share one indivisible source command", names, main_node)
            ba, bb = position_range(d["bindingRange"])
            retained.append({"names": sorted(names), "start": a, "end": b,
                             "source_sha256": digest(raw[a:b]), "is_main": is_main})
            # Every copied inline helper is private in this new module. Otherwise
            # two proof-bearing mirrors could import/redeclare the same helper.
            if not is_main or solution:
                if d.get("protectedTok"):
                    x, y = position_range(d["protectedTok"])
                    changes.append((x, y, b"", "remove-protected-for-private-copy"))
                if not d.get("privateTok"):
                    x, _ = position_range(d["keywordRange"])
                    changes.append((x, x, b"private ", "privatize-copied-proof-helper"))
            if is_main and solution:
                full_aux, _ = self.private_aux(main_node)
                replacement = self.binding_replacement(main_node, d, full_aux)
                changes.append((ba, bb, replacement.encode(), "unique-real-source-proof-binding"))
            elif is_main and main_node in self.rename:
                replacement = self.binding_replacement(main_node, d, self.rename[main_node])
                changes.append((ba, bb, replacement.encode(), "ASCII-node-binding"))
            changes += self.rename_ref_edits(module, [(a, b)], skip=[(ba, bb)])
        for command in self.s.commands[module]:
            if command["syntaxKind"] == "Lean.Parser.Command.moduleDoc":
                x, y = position_range(command)
                # Module documentation is historic prose, not a proof dependency.
                if not any(covers(r, x, y) for r in removed):
                    changes.append((x, y, b"", "remove-historic-module-doc"))
        # Rename references in surviving scope/notation commands as well.
        scaffold_intervals = [position_range(c) for c in self.s.commands[module]
                              if not any(covers((d["declStart"]["offset"], d["declEnd"]["offset"]),
                                                *position_range(c)) for d in declarations)
                              and c["syntaxKind"] != "Lean.Parser.Command.moduleDoc"]
        changes += self.rename_ref_edits(module, scaffold_intervals)
        text = edits(raw, changes).decode()
        return "\nsection\n" + text + "\nend\n", retained

    def generate_node(self, name):
        node = self.plan["nodePlan"][name]
        helpers = set(node["inline_helpers"])
        selected = helpers | {name}
        modules = node["source_modules"]
        definition_imports = self.selected_definition_imports(selected, modules, owner_node=name)
        dependency_names = [self.node_names[n] for n in node["dependency_nodes"]]
        dependency_modules = [self.all_node_modules[n] for n in node["dependency_nodes"]]
        imports = ["Mathlib"] + definition_imports + dependency_modules
        own_module = self.all_node_modules[name]
        assert own_module not in imports
        problem = self.statement(name, definition_imports)
        # Existing target preambles are immutable and can import a strict subset
        # of the broader proof-side definition context. Record their real header.
        actual_stub_imports = [line[len("import "):].strip()
                               for line in problem["preamble"].splitlines()
                               if line.startswith("import ")]
        platform_name = self.node_names[name]
        slug = platform_name.replace(".", "_")
        stub_relative = "Theorems/Thm_" + slug + ".lean"
        stub_path = self.output / "platform" / stub_relative
        mirror_path = self.output / "verified" / stub_relative
        solution_path = self.output / "solutions/Solutions" / ("Sol_" + slug + ".lean")
        stub = problem["preamble"] + "\n" + problem["formal_statement"] + "\n"
        write(stub_path, stub)
        prefix = "".join("import " + m + "\n" for m in imports) + "\n"
        mirror, solution, source_commands = prefix, prefix, []
        for module in modules:
            body, retained = self.module_body(module, selected, main_node=name,
                                              solution=False)
            mirror += body
            source_commands += [{"module": module, **r} for r in retained]
            body, _ = self.module_body(module, selected, main_node=name, solution=True)
            solution += body
        aux, _ = self.private_aux(name)
        solution += "\n-- The complete source proof above determines this closed type.\n"
        solution += "theorem solution : _ := @" + aux + "\n"
        write(mirror_path, mirror)
        write(solution_path, solution)
        for path, kind, file_imports in [
            (stub_path, "statement-stub", actual_stub_imports),
            (mirror_path, "proof-bearing-mirror", imports),
            (solution_path, "standalone-solution", imports)]:
            self.file_records.append({"path": str(path.relative_to(ROOT)),
                                      "module": own_module if kind != "standalone-solution"
                                      else "Solutions.Sol_" + slug,
                                      "tree": "platform" if kind == "statement-stub" else
                                              "verified" if kind == "proof-bearing-mirror" else "solutions",
                                      "kind": kind, "imports": file_imports, "sha256": sha(path)})
        return {"source_name": name, "source_declaration": name,
                "source_module": self.g[name]["module"], "theorem_name": platform_name,
                "theorem_id": node["theorem_id"], "is_existing_target": node["is_existing_target"],
                "problem": problem, "stub_path": str(stub_path.relative_to(ROOT)),
                "problem_path": str(stub_path.relative_to(ROOT)), "statement_sha256": sha(stub_path),
                "solution_path": str(solution_path.relative_to(ROOT)), "solution_sha256": sha(solution_path),
                "mirror_path": str(mirror_path.relative_to(ROOT)), "mirror_sha256": sha(mirror_path),
                "dependencies": node["dependency_nodes"], "solution_import_nodes": dependency_names,
                "definition_imports": definition_imports, "imports": imports,
                "source_declarations": sorted(selected), "source_commands": source_commands,
                "source_auxiliary_user_name": aux,
                "proof_local_regenerated_companions": self.proof_local_regenerations[name],
                "original_type": self.g[name]["type"], "original_axioms": self.g[name]["axioms"],
                "classification": node["classification"], "status": "generated-not-verified"}

    def generate(self):
        nodes = [self.generate_node(n) for n in self.plan["nodeOrder"]]
        return {"status": "generated-not-yet-compiled-type-compared-or-published",
                "generatedAtUtc": datetime.now(timezone.utc).isoformat(),
                "source_commit": self.plan["sourceCommit"], "env": self.plan["env"],
                "counts": {"nodes": len(nodes), "existing_target_nodes": sum(n["is_existing_target"] for n in nodes),
                           "new_supporting_nodes": sum(not n["is_existing_target"] for n in nodes),
                           "files": len(self.file_records)},
                "nodes": nodes, "node_order": [self.node_names[n] for n in self.plan["nodeOrder"]],
                "source_node_order": self.plan["nodeOrder"], "rename_map": self.rename,
                "code_files": self.file_records,
                "immutable_existing_targets": sorted(self.s.targets),
                "both_mission_structures_changed": False,
                "headline_proofs_in_definitions": False,
                "existing_context_modules": sorted(self.context_modules),
                "new_definition_modules": sorted(self.definition_bundles),
                "generation_notes": [
                    "All copied inline helpers and the unique real source-proof auxiliary are private in each generated module",
                    "Every standalone solution exports a top-level theorem solution whose closed type is inferred from its complete genuine source proof",
                    "All nine existing public problem payloads are copied unchanged; only their separate proof files are new",
                    "All source cuts, bindings, keyword insertions and renames use official enhanced Stage2 ranges",
                    "No source-project imports or native_decide are introduced; compile/type/value/axiom gates remain mandatory"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN.json")
    parser.add_argument("--definitions", type=Path, default=OUT / "GENERATED_DEFINITION_MANIFEST.json")
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--output-dir", type=Path, default=OUT)
    parser.add_argument("--manifest", type=Path, default=OUT / "GENERATED_PROOF_MANIFEST.json")
    args = parser.parse_args()
    for key in ("plan", "definitions", "oracles", "output_dir", "manifest"):
        path = getattr(args, key)
        if not path.is_absolute():
            setattr(args, key, ROOT / path)
    assert not args.manifest.exists(), args.manifest
    source = Sources(args.oracles)
    plan, definitions = load(args.plan), load(args.definitions)
    assert definitions.get("status") == "generated-offline-unverified", definitions.get("status")
    assert definitions.get("reference_obligations") == 0, definitions.get("reference_obligations")
    for module, binding in plan["oracleInputs"].items():
        assert sha(source.oracles[module]) == binding["sha256"], (module, "Oracle changed since active plan")
    generator = Generator(source, plan, definitions, args.output_dir)
    manifest = generator.generate()
    manifest["plan_path"] = str(args.plan.relative_to(ROOT))
    manifest["plan_sha256"] = sha(args.plan)
    manifest["definition_manifest_path"] = str(args.definitions.relative_to(ROOT))
    manifest["definition_manifest_sha256"] = sha(args.definitions)
    write_json(args.manifest, manifest)
    print(json.dumps(manifest["counts"], ensure_ascii=False))
    print(str(args.manifest), sha(args.manifest))


if __name__ == "__main__":
    main()
