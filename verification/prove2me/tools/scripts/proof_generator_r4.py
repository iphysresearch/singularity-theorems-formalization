#!/usr/bin/env python3
"""Fresh proof generation preserving source-derived empty namespace context.

The r3 generator and all its outputs stay unchanged. Namespace registrations
are certified by the original Stage 2 namespace identifier fact, introduce no
mathematical constants, and precede original scope commands. Existing nine
problem payloads are always copied without modification.
"""
import argparse
import hashlib
import json
from pathlib import Path

import proof_generator as base
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class RegisteredGenerator(base.Generator):
    def __init__(self, source, plan, definitions, output_dir, registrations_path):
        super().__init__(source, plan, definitions, output_dir)
        self.registrations_path = registrations_path
        self.registrations = load(registrations_path)
        assert self.registrations["expectedNewMathematicalConstants"] == 0
        for row in self.registrations["registrations"]:
            assert sha(ROOT / row["sourcePath"]) == row["sourceSha256"]
            assert sha(ROOT / row["oraclePath"]) == row["oracleSha256"]
            command = row["oracleCommandFact"]
            assert command["syntaxKind"] == "Lean.Parser.Command.namespace"
            assert row["identifierToken"] in command["identTokens"]
            assert row["identifierToken"]["text"] == row["namespace"]
            a, b = base.position_range(row["identifierToken"]["range"])
            assert (ROOT / row["sourcePath"]).read_bytes()[a:b].decode() == row["namespace"]
            assert row["headerCode"] == (
                "namespace " + row["namespace"] + "\nend " + row["namespace"] + "\n")
            assert set(row["appliesToModules"]) <= source.participating

    def registration_code(self, module):
        return "".join(row["headerCode"] for row in self.registrations["registrations"]
                       if module in row["appliesToModules"])

    def command_context(self, module, before):
        # base.statement calls this after its exact generated import header.
        # Existing target problems bypass command_context entirely.
        return self.registration_code(module) + super().command_context(module, before)

    def module_body(self, module, selected, *, main_node=None, solution=False):
        body, retained = super().module_body(module, selected, main_node=main_node,
                                             solution=solution)
        return self.registration_code(module) + body, retained

    def generate(self):
        result = super().generate()
        result["namespace_registration_path"] = str(self.registrations_path.relative_to(ROOT))
        result["namespace_registration_sha256"] = sha(self.registrations_path)
        result["namespace_registration_expected_new_mathematical_constants"] = 0
        result["generation_notes"].append(
            "Original empty namespace registration is restored from certified source AST; no new mathematical constant or assumption is introduced")
        result["generator_version"] = "r4-source-derived-empty-namespace-context"
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN_r2.json")
    parser.add_argument("--definitions", type=Path, default=OUT / "GENERATED_DEFINITION_MANIFEST_r4.json")
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--registrations", type=Path, default=OUT / "NAMESPACE_REGISTRATIONS_r4.json")
    parser.add_argument("--output-dir", type=Path, default=OUT / "generation_r4")
    parser.add_argument("--manifest", type=Path, default=OUT / "GENERATED_PROOF_MANIFEST_r4.json")
    args = parser.parse_args()
    for key in ("plan", "definitions", "oracles", "registrations", "output_dir", "manifest"):
        path = getattr(args, key)
        if not path.is_absolute():
            setattr(args, key, ROOT / path)
    assert not args.manifest.exists(), args.manifest
    sources, plan, definitions = Sources(args.oracles), load(args.plan), load(args.definitions)
    assert definitions["status"] == "generated-offline-unverified"
    assert definitions["reference_obligations"] == 0
    for module, binding in plan["oracleInputs"].items():
        assert sha(sources.oracles[module]) == binding["sha256"]
    generated = RegisteredGenerator(sources, plan, definitions, args.output_dir, args.registrations).generate()
    generated["plan_path"], generated["plan_sha256"] = str(args.plan.relative_to(ROOT)), sha(args.plan)
    generated["definition_manifest_path"] = str(args.definitions.relative_to(ROOT))
    generated["definition_manifest_sha256"] = sha(args.definitions)
    generated["generator_sources"] = {
        str(Path(__file__).resolve().relative_to(ROOT)): sha(Path(__file__).resolve()),
        str(Path(base.__file__).resolve().relative_to(ROOT)): sha(Path(base.__file__).resolve())}
    write_json(args.manifest, generated)
    print(json.dumps(generated["counts"]))
    print(str(args.manifest), sha(args.manifest))


if __name__ == "__main__":
    main()
