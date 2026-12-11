#!/usr/bin/env python3
"""Add the original rfl simp lemma erased from the kernel dependency term.

This records an elaboration-context edge separately from genuine ConstantInfo
type/value dependencies. The original graph, source, proofs and node statements
are unchanged. Only proof-local helper selection is recomputed.
"""
from collections import defaultdict
from copy import deepcopy
import json

from proof_graph import Sources, OUT, ROOT, load, sha, write_json


def main():
    s = Sources()
    before_path = OUT / "ACTIVE_FULLPROOF_PLAN_r2.json"
    old = load(before_path)
    plan = deepcopy(old)
    consumer = "SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis"
    support = "SingularityLab.Geometry.LorentzMetricC2.riemOp_apply"
    assert consumer in {r["name"] for r in old["reachableDeclarations"]}
    assert support in {r["name"] for r in old["reachableDeclarations"]}
    nodes, embedded = set(old["nodePlan"]), set(old["defEmbeddedClosureDeclarations"])
    assert support not in nodes and support not in embedded
    module = s.graph[support]["module"]
    decl = s.declaration(support)
    command, = [c for c in s.commands[module] if c["start"]["offset"] == decl["declStart"]["offset"]]
    tokens = [t for t in command["identTokens"] + command["atomTokens"] if t["text"] == "simp"
              and t["range"]["start"]["offset"] < decl["keywordRange"]["start"]["offset"]]
    assert len(tokens) == 1, "Original source simp attribute not certified"
    token = tokens[0]
    a, z = token["range"]["start"]["offset"], token["range"]["end"]["offset"]
    assert s.raw[module][a:z] == b"simp"
    artifact = {"kind": "source-attribute-elaboration-context-not-semantic-ConstantInfo-dependency",
                "sourceCommit": old["sourceCommit"],
                "edges": [{"consumer": consumer, "support": support,
                           "reason": "Original @[simp] riemOp_apply normalizes the trace summand; its rfl proof was erased from the elaborated kernel dependency term",
                           "support_original_declaration": s.graph[support],
                           "support_declaration_fact": decl, "support_command_fact": command,
                           "original_simp_attribute_token": token,
                           "source_module": module, "source_sha256": s.manifest[module]["sha256"],
                           "oracle_path": str(s.oracles[module].relative_to(ROOT)),
                           "oracle_sha256": sha(s.oracles[module]),
                           "consumer_original_declaration": s.graph[consumer],
                           "consumer_declaration_fact": s.declaration(consumer)}],
                "new_mathematical_statements": 0, "new_definitions": 0,
                "source_proofs_or_statements_edited": False, "source_attribute_preserved": True,
                "required_gate": "Actual standalone proof and mirror elaboration, original closed type equality, standard-three-axiom audit"}
    artifact_path = OUT / "ELABORATION_SUPPORT_r7.json"
    write_json(artifact_path, artifact)
    extras = {n: set(ds) for n, ds in old["sourceReferenceDependencies"].items()}
    extras.setdefault(consumer, set()).add(support)

    def consumed(node):
        dependencies, helpers, visited = set(), set(), set()
        todo = list(s.graph[node]["typeDeps"] + s.graph[node]["valueDeps"])
        todo += list(extras.get(node, ()))
        while todo:
            name = todo.pop()
            if name == node or name in visited or name in s.stops or name in embedded:
                continue
            visited.add(name)
            if name in nodes:
                dependencies.add(name)
                continue
            assert name in s.graph, name
            helpers.add(name)
            row = s.graph[name]
            todo += row["typeDeps"] + row["valueDeps"] + list(extras.get(name, ())) + s.constructors[name]
        return dependencies, helpers

    changed = []
    for name, row in plan["nodePlan"].items():
        dependencies, helpers = consumed(name)
        spanned = {n for n in helpers if s.graph[n]["startLine"] > 0}
        row["dependency_nodes"] = sorted(dependencies)
        row["inline_helpers"] = sorted(spanned)
        row["regenerated_helpers"] = sorted(helpers - spanned)
        modules = {s.graph[n]["module"] for n in spanned | {name}}
        row["source_modules"] = [m for m in s.module_order if m in modules]
        if row != old["nodePlan"][name]:
            changed.append(name)
    assert changed == ["SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci"], changed
    # Keep sourceReferenceDependencies honest: the additional edge is from an
    # original source attribute used implicitly by simp, not an explicit ref.
    plan["elaborationSupportPath"], plan["elaborationSupportSha256"] = str(artifact_path.relative_to(ROOT)), sha(artifact_path)
    plan["elaborationSupportEdges"] = [{"consumer": consumer, "support": support}]
    plan["elaborationSupportChangedNodePlans"] = changed
    plan["parentPlanPath"], plan["parentPlanSha256"] = str(before_path.relative_to(ROOT)), sha(before_path)
    plan["status"] = "source-reference-plan-with-explicit-source-attribute-elaboration-support-not-yet-validated"
    path = OUT / "ACTIVE_FULLPROOF_PLAN_r7.json"
    write_json(path, plan)
    print(json.dumps({"changed_node_plans": changed, "new_definitions": 0, "new_public_nodes": 0}))
    print(str(path), sha(path))


if __name__ == "__main__":
    main()
