#!/usr/bin/env python3
"""Fresh files with an explicit built-in type_of% alias header only.

The original generated trailer is an exact known literal, not a source-parser
guess. All proof bodies, problem payloads, statements, mirrors and imports are
copied byte-for-byte. The native header elaborator obtains the completed
private proof's type before processing the alias proof. Original kernel type
and axiom gates remain mandatory.
"""
from copy import deepcopy
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

from proof_graph import ROOT, OUT, load, sha, write_json


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def main():
    parent = OUT / "GENERATED_PROOF_MANIFEST_r7.json"
    original = load(parent)
    result = deepcopy(original)
    destination = OUT / "generation_r8"
    manifest_path = OUT / "GENERATED_PROOF_MANIFEST_r8.json"
    assert not manifest_path.exists(), manifest_path
    old_file_to_new = {}
    counts = {"unchanged_stub_files": 0, "unchanged_mirror_files": 0, "solution_alias_header_repairs": 0}
    for row in result["nodes"]:
        slug = row["theorem_name"].replace(".", "_")
        aux = row["source_auxiliary_user_name"]
        old_tail = ("theorem solution : _ := @" + aux + "\n").encode()
        new_tail = ("theorem solution : type_of% (@" + aux + ") := @" + aux + "\n").encode()
        destinations = {"stub_path": destination / "platform/Theorems" / ("Thm_" + slug + ".lean"),
                        "mirror_path": destination / "verified/Theorems" / ("Thm_" + slug + ".lean"),
                        "solution_path": destination / "solutions/Solutions" / ("Sol_" + slug + ".lean")}
        hashes = {"stub_path": "statement_sha256", "mirror_path": "mirror_sha256", "solution_path": "solution_sha256"}
        for field, new_path in destinations.items():
            old_path = ROOT / row[field]
            data = old_path.read_bytes()
            assert hashlib.sha256(data).hexdigest() == row[hashes[field]], old_path
            if field == "solution_path":
                assert data.endswith(old_tail), (row["source_declaration"], "Known generated alias trailer changed")
                data = data[:-len(old_tail)] + new_tail
                counts["solution_alias_header_repairs"] += 1
            else:
                counts["unchanged_stub_files" if field == "stub_path" else "unchanged_mirror_files"] += 1
            write(new_path, data)
            new_relative = str(new_path.relative_to(ROOT))
            old_file_to_new[row[field]] = {"path": new_relative, "sha256": sha(new_path)}
            row[field] = new_relative
            row[hashes[field]] = sha(new_path)
        row["problem_path"] = row["stub_path"]
        row["solution_type_header"] = "native Lean type_of% of the completed private source-proof auxiliary"
    for row in result["code_files"]:
        old = row["path"]
        row.update(old_file_to_new[old])
    result["status"] = "generated-alias-header-repair-not-yet-full-kernel-validated-or-published"
    result["generatedAtUtc"] = datetime.now(timezone.utc).isoformat()
    result["parent_proof_manifest_path"] = str(parent.relative_to(ROOT))
    result["parent_proof_manifest_sha256"] = sha(parent)
    result["generator_version"] = "r8-native-type-of-completed-source-proof"
    result["alias_header_repair_counts"] = counts
    result["generator_sources"][str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__).resolve())
    result["generation_notes"].append(
        "Only the generated solution alias header changes: native type_of% obtains the already completed auxiliary theorem's type before the alias proof is processed; kernel equality to the original source row is checked separately")
    write_json(manifest_path, result)
    print(json.dumps(counts))
    print(str(manifest_path), sha(manifest_path))


if __name__ == "__main__":
    main()
