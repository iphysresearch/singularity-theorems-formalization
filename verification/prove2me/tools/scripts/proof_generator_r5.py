#!/usr/bin/env python3
"""Fresh r5 proof generation with the original ancestor namespace context.

Namespace registration restores lexical context only. Every name is recovered
from the original official AST / public ConstantInfo prefix facts, filtered to
the strict original source ancestors of each generated unit. No theorem,
definition, axiom, hypothesis or other mathematical constant is introduced.
"""
import argparse
import json
from pathlib import Path

import proof_generator as base
import namespace_registry_r5 as registry
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class AncestorNamespaceGenerator(base.Generator):
    def __init__(self, source, plan, definitions, output_dir, registry_path):
        super().__init__(source, plan, definitions, output_dir)
        self.registry_path = registry_path
        self.registry = registry.validate_registry(registry_path)
        assert self.registry["expectedNewMathematicalConstants"] == 0
        self.registration_emitted = {}

    def active_context_with_original_namespace_creation(self, module, before):
        """Flatten only active scopes and retain their own namespace creation.

        Original ancestor namespaces come from the header registry. A current
        namespace command itself is preserved as empty namespace/end followed
        by open, at its original place among the active source commands.
        """
        scopes = [{"namespace": "", "commands": [], "kind": "root"}]
        declaration_spans = [(d["declStart"]["offset"], d["declEnd"]["offset"])
                             for d in self.s.decls[module]]
        for command in sorted(self.s.commands[module], key=lambda c: c["start"]["offset"]):
            start, end = base.position_range(command)
            if start >= before:
                break
            if any(base.covers(d, start, end) for d in declaration_spans):
                continue
            kind = command["syntaxKind"]
            if kind == "Lean.Parser.Command.namespace":
                identifiers = base.token_texts(command, "identTokens")
                assert len(identifiers) == 1, (module, command)
                name = identifiers[0]["text"]
                parent = scopes[-1]["namespace"]
                full = (name.removeprefix("_root_.") if name.startswith("_root_.")
                        else parent + "." + name if parent else name)
                text = "namespace " + full + "\nend " + full + "\nopen " + full + "\n"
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

    def command_context(self, module, before):
        # Existing nine target problems bypass this method and remain exact.
        return (registry.registration_code_for_modules(self.registry, [module])
                + self.active_context_with_original_namespace_creation(module, before))

    def module_body(self, module, selected, *, main_node=None, solution=False):
        body, retained = super().module_body(module, selected, main_node=main_node, solution=solution)
        kind = "solution" if solution else "mirror"
        if not self.registration_emitted[kind]:
            self.registration_emitted[kind] = True
            body = self.current_registration_code + body
        return body, retained

    def generate_node(self, name):
        modules = self.plan["nodePlan"][name]["source_modules"]
        self.current_registration_code = registry.registration_code_for_modules(self.registry, modules)
        self.registration_emitted = {"solution": False, "mirror": False}
        result = super().generate_node(name)
        result["original_ancestor_namespaces_registered"] = [
            row["namespace"] for row in registry.registration_rows_for_modules(self.registry, modules)]
        result["namespace_registration_source_modules"] = modules
        return result

    def generate(self):
        result = super().generate()
        result["namespace_registry_path"] = str(self.registry_path.relative_to(ROOT))
        result["namespace_registry_sha256"] = sha(self.registry_path)
        result["namespace_registry_scope"] = self.registry["scope"]
        result["namespace_registration_expected_new_mathematical_constants"] = 0
        result["generator_version"] = "r5-original-strict-ancestor-namespace-context"
        result["generation_notes"].append(
            "Each proof unit restores only namespaces already registered by its original source modules' strict import ancestors; active current namespace commands retain their original position in new auxiliary preambles")
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN_r2.json")
    parser.add_argument("--definitions", type=Path, default=OUT / "GENERATED_DEFINITION_MANIFEST_r5.json")
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--registry", type=Path, default=OUT / "NAMESPACE_REGISTRY_r5.json")
    parser.add_argument("--output-dir", type=Path, default=OUT / "generation_r5")
    parser.add_argument("--manifest", type=Path, default=OUT / "GENERATED_PROOF_MANIFEST_r5.json")
    args = parser.parse_args()
    for key in ("plan", "definitions", "oracles", "registry", "output_dir", "manifest"):
        path = getattr(args, key)
        if not path.is_absolute():
            setattr(args, key, ROOT / path)
    assert not args.manifest.exists(), args.manifest
    sources, plan, definitions = Sources(args.oracles), load(args.plan), load(args.definitions)
    assert definitions["status"] == "generated-offline-unverified"
    assert definitions["reference_obligations"] == 0
    for module, binding in plan["oracleInputs"].items():
        assert sha(sources.oracles[module]) == binding["sha256"]
    result = AncestorNamespaceGenerator(sources, plan, definitions, args.output_dir, args.registry).generate()
    result["plan_path"], result["plan_sha256"] = str(args.plan.relative_to(ROOT)), sha(args.plan)
    result["definition_manifest_path"] = str(args.definitions.relative_to(ROOT))
    result["definition_manifest_sha256"] = sha(args.definitions)
    result["generator_sources"] = {str(path.resolve().relative_to(ROOT)): sha(path.resolve())
                                   for path in [Path(__file__), Path(base.__file__), Path(registry.__file__)]}
    write_json(args.manifest, result)
    print(json.dumps(result["counts"]))
    print(str(args.manifest), sha(args.manifest))


if __name__ == "__main__":
    main()
