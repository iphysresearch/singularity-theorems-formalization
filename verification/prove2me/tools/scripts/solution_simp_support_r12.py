#!/usr/bin/env python3
"""r12: make two solutions carry their own actual source rfl simp lemma.

The server imports theorem statements, so an imported solution's private simp
attribute cannot supply this elaboration context. Only the two CE solutions
gain a private source-proved riemOp_apply before their original proof bodies.
All public payloads, mirrors, definitions, IDs and other solutions are unchanged.
No Lean execution or platform requests occur in this generator.
"""
from copy import deepcopy
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

from proof_graph import ROOT, OUT, FROZEN, load, jsonl, sha, write_json
from proof_generator import edits, position_range

TARGETS = {
    "SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg": "ricci_null",
    "SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg": "ricci_timelike"}
SUPPORT = "SingularityLab.Geometry.LorentzMetricC2.riemOp_apply"
SOURCE_MODULE = "SingularityLab.Geometry.C2Defs"


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def make_private_helper():
    graph = {r["name"]: r for r in jsonl(FROZEN / "DECLARATIONS.jsonl")}
    sources = {r["module"]: r for r in load(FROZEN / "PRODUCTION_SOURCES.json")["files"]}
    source_row = sources[SOURCE_MODULE]
    source_path = ROOT / source_row["path"]
    assert sha(source_path) == source_row["sha256"]
    oracle_path = OUT / "oracles" / (SOURCE_MODULE.replace(".", "_") + ".jsonl")
    oracle_binding = load(OUT / "ACTIVE_FULLPROOF_PLAN_r7.json")["oracleInputs"][SOURCE_MODULE]
    assert sha(oracle_path) == oracle_binding["sha256"]
    facts, raw = jsonl(oracle_path), source_path.read_bytes()
    declarations = [f for f in facts if f["kind"] == "decl"]
    header, = [f for f in facts if f["kind"] == "header"]
    selected, = [f for f in declarations
                if f["declStart"]["line"] <= graph[SUPPORT]["startLine"] <= f["declEnd"]["line"]]
    command, = [f for f in facts if f["kind"] == "command"
                and f["start"]["offset"] == selected["declStart"]["offset"]]
    keyword, _ = position_range(selected["keywordRange"])
    simp_token, = [t for t in command["atomTokens"] + command["identTokens"]
                   if t["text"] == "simp" and t["range"]["start"]["offset"] < keyword]
    assert not selected["privateTok"] and not selected["protectedTok"]
    assert selected["nameText"] == "riemOp_apply"
    assert graph[SUPPORT]["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    changes = [(header["start"]["offset"], header["end"]["offset"], b"", "strip-original-imports")]
    changes += [(d["declStart"]["offset"], d["declEnd"]["offset"], b"", "subtract-unselected-declaration")
                for d in declarations if d is not selected]
    changes += [(f["start"]["offset"], f["end"]["offset"], b"", "remove-source-module-doc")
                for f in facts if f["kind"] == "command" and f["syntaxKind"] == "Lean.Parser.Command.moduleDoc"]
    changes.append((keyword, keyword, b"private ", "privatize-real-source-simp-lemma"))
    block = b"\nsection\n" + edits(raw, changes) + b"\nend\n"
    a, z = selected["declStart"]["offset"], selected["declEnd"]["offset"]
    evidence = {"support": SUPPORT, "source_module": SOURCE_MODULE,
                "source_path": str(source_path.relative_to(ROOT)), "source_sha256": sha(source_path),
                "oracle_path": str(oracle_path.relative_to(ROOT)), "oracle_sha256": sha(oracle_path),
                "original_declaration": graph[SUPPORT], "declaration_fact": selected,
                "command_fact": command, "original_simp_attribute_token": simp_token,
                "retained_source_command_sha256": hashlib.sha256(raw[a:z]).hexdigest(),
                "source_body_unchanged": True, "only_declaration_modifier_edit": "private before original theorem keyword",
                "helper_block_sha256": hashlib.sha256(block).hexdigest(),
                "helper_block_bytes": len(block)}
    return block, evidence


def main():
    parent_path = OUT / "GENERATED_PROOF_MANIFEST_r11.json"
    parent, result = load(parent_path), None
    result = deepcopy(parent)
    block, evidence = make_private_helper()
    output = OUT / "generation_r12/solutions/Solutions"
    manifest_path = OUT / "GENERATED_PROOF_MANIFEST_r12.json"
    assert not manifest_path.exists()
    changed, path_changes = [], {}
    remote_evidence = {}
    for row in result["nodes"]:
        name = row["source_declaration"]
        if name not in TARGETS:
            continue
        assert SUPPORT not in row["source_declarations"]
        assert "Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs" in row["imports"]
        old_path = ROOT / row["solution_path"]
        assert sha(old_path) == row["solution_sha256"]
        original = old_path.read_bytes()
        prefix = ("".join("import " + m + "\n" for m in row["imports"]) + "\n").encode()
        assert original.startswith(prefix)
        code = prefix + block + original[len(prefix):]
        slug = row["theorem_name"].replace(".", "_")
        new_path = output / ("Sol_" + slug + ".lean")
        write(new_path, code)
        previous_path = row["solution_path"]
        row["solution_path"], row["solution_sha256"] = str(new_path.relative_to(ROOT)), sha(new_path)
        path_changes[previous_path] = {"path": row["solution_path"], "sha256": row["solution_sha256"]}
        row["solution_only_elaboration_support"] = [evidence]
        row["solution_parent_path"], row["solution_parent_sha256"] = previous_path, sha(old_path)
        row["solution_only_added_source_declarations"] = [SUPPORT]
        changed.append(name)
        # Read-only binding to the exact CE receipts, without modifying retries.
        state_path = OUT / "remote" / ("Theorems_Thm_" + slug + ".json")
        state = load(state_path)
        assert state["verification"]["status"] == "CE"
        remote_evidence[name] = {"state_path": str(state_path.relative_to(ROOT)), "state_sha256": sha(state_path),
                                 "theorem_id": state["theorem_id"], "submission_id": state["submission_id"],
                                 "status": "CE", "error_message": state["verification"]["error_message"]}
    assert set(changed) == set(TARGETS)
    for code in result["code_files"]:
        if code["path"] in path_changes:
            code.update(path_changes[code["path"]])
    repair = {"status": "source-proved-private-simp-context-repair-awaiting-real-public-stub-and-strict-kernel-validation",
              "changed_solutions": changed, "changed_solution_count": 2, "changed_other_solutions": 0,
              "changed_mirrors": 0, "changed_formal_statements": 0, "changed_public_payloads": 0,
              "changed_definitions": 0, "new_axioms_or_assumptions": 0,
              "support_evidence": evidence, "original_platform_CE_receipts": remote_evidence,
              "reason": "Private simp lemmas in imported proof-bearing local mirrors are absent from the platform's statement-only theorem import modules; each corrected solution carries its own actual source lemma"}
    result["status"] = repair["status"]
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    result["parent_proof_manifest_path"], result["parent_proof_manifest_sha256"] = str(parent_path.relative_to(ROOT)), sha(parent_path)
    result["generator_version"] = "r12-two-own-private-source-riemOp-simp-helpers"
    result["own_source_simp_repair"] = repair
    result["generator_sources"][str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__).resolve())
    receipt_path = OUT / "SOLUTION_OWN_SIMP_REPAIR_RECEIPT_r12.json"
    write_json(receipt_path, repair)
    result["own_source_simp_repair_receipt_path"], result["own_source_simp_repair_receipt_sha256"] = str(receipt_path.relative_to(ROOT)), sha(receipt_path)
    write_json(manifest_path, result)
    print(json.dumps({"changed_solutions": changed, "changed_public_payloads": 0,
                      "changed_mirrors": 0, "changed_definitions": 0}, ensure_ascii=False))
    print(str(manifest_path), sha(manifest_path))


if __name__ == "__main__":
    main()
