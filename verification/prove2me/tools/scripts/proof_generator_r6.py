#!/usr/bin/env python3
"""Fresh r6: hoist source option/open wrappers out of new formal statements.

The whole-command parser atom ranges certify every wrapper and its closing in
token. Hoisting affects one generated statement only; real proofs retain the
original source wrappers. Existing nine public payloads remain byte-exact.
"""
import argparse
import json
from pathlib import Path

import proof_generator as base
import proof_generator_r5 as previous
import namespace_registry_r5 as registry
from proof_graph import Sources, ROOT, OUT, load, sha, write_json


class WrapperHoistingGenerator(previous.AncestorNamespaceGenerator):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.wrapper_hoists = {}

    def statement(self, node, definition_imports):
        payload = super().statement(node, definition_imports)
        if node in self.s.targets:
            return payload
        d = self.s.declaration(node)
        module, raw = self.g[node]["module"], self.s.raw[self.g[node]["module"]]
        a, keyword = d["declStart"]["offset"], d["keywordRange"]["start"]["offset"]
        command, = [c for c in self.s.commands[module] if c["start"]["offset"] == a]
        atoms = [t for t in command["atomTokens"] if base.position_range(t["range"])[0] < keyword]
        wrappers = []
        for index, token in enumerate(atoms):
            if token["text"] not in ("set_option", "open"):
                continue
            subsequent = [t for t in atoms[index + 1:] if t["text"] == "in"]
            assert subsequent, (node, token, "No AST wrapper in token")
            closing = subsequent[0]
            start, _ = base.position_range(token["range"])
            in_start, end = base.position_range(closing["range"])
            wrappers.append({"start": start, "end": end, "kind": token["text"],
                             "hoisted_code": raw[start:in_start].decode().strip() + "\n"})
        if not wrappers:
            assert payload["formal_statement"].lstrip().startswith("theorem "), node
            return payload
        # Certify that no attribute or other prefix syntax is silently lost.
        prefix_edits = [(w["start"]-a, w["end"]-a, b"", "hoist-certified-wrapper") for w in wrappers]
        for field in ("docstring", "privateTok", "protectedTok"):
            if d.get(field):
                start, end = base.position_range(d[field])
                prefix_edits.append((start-a, end-a, b"", "strip-certified-prefix-" + field))
        residual = base.edits(raw[a:keyword], prefix_edits).strip()
        assert not residual, (node, "Unsupported prefix beyond certified wrappers", residual)
        end = d["valStart"]["offset"]
        binding_start, binding_end = base.position_range(d["bindingRange"])
        tail_edits = [(binding_start-keyword, binding_end-keyword, self.node_names[node].encode(),
                       "fully-qualified-statement-binding")]
        for start, stop, text, why in self.rename_ref_edits(
                module, [(keyword, end)], skip=[(binding_start, binding_end)]):
            tail_edits.append((start-keyword, stop-keyword, text, why))
        head = base.edits(raw[keyword:end], tail_edits).decode().strip()
        assert head.startswith("theorem "), (node, head[:30])
        payload["preamble"] += "\n" + "".join(w["hoisted_code"] for w in wrappers)
        payload["formal_statement"] = head + " := by sorry"
        self.wrapper_hoists[node] = wrappers
        return payload

    def generate(self):
        result = super().generate()
        result["generator_version"] = "r6-ancestor-namespace-and-certified-wrapper-hoisting"
        result["formal_statement_wrapper_hoists"] = self.wrapper_hoists
        result["all_formal_statements_start_with_theorem"] = all(
            n["problem"]["formal_statement"].lstrip().startswith("theorem ") for n in result["nodes"])
        assert result["all_formal_statements_start_with_theorem"]
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN_r2.json")
    parser.add_argument("--definitions", type=Path, default=OUT / "GENERATED_DEFINITION_MANIFEST_r5.json")
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--registry", type=Path, default=OUT / "NAMESPACE_REGISTRY_r5.json")
    parser.add_argument("--output-dir", type=Path, default=OUT / "generation_r6")
    parser.add_argument("--manifest", type=Path, default=OUT / "GENERATED_PROOF_MANIFEST_r6.json")
    args = parser.parse_args()
    for key in ("plan", "definitions", "oracles", "registry", "output_dir", "manifest"):
        if not getattr(args, key).is_absolute():
            setattr(args, key, ROOT / getattr(args, key))
    assert not args.manifest.exists(), args.manifest
    sources, plan, definitions = Sources(args.oracles), load(args.plan), load(args.definitions)
    assert definitions["status"] == "generated-offline-unverified" and definitions["reference_obligations"] == 0
    for module, binding in plan["oracleInputs"].items():
        assert sha(sources.oracles[module]) == binding["sha256"]
    result = WrapperHoistingGenerator(sources, plan, definitions, args.output_dir, args.registry).generate()
    result["plan_path"], result["plan_sha256"] = str(args.plan.relative_to(ROOT)), sha(args.plan)
    result["definition_manifest_path"], result["definition_manifest_sha256"] = str(args.definitions.relative_to(ROOT)), sha(args.definitions)
    result["generator_sources"] = {str(path.resolve().relative_to(ROOT)): sha(path.resolve())
        for path in [Path(__file__), Path(base.__file__), Path(previous.__file__), Path(registry.__file__)]}
    write_json(args.manifest, result)
    print(json.dumps({**result["counts"], "hoisted_statement_wrappers": len(result["formal_statement_wrapper_hoists"])}))
    print(str(args.manifest), sha(args.manifest))


if __name__ == "__main__":
    main()
