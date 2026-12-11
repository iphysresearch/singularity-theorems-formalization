#!/usr/bin/env python3
"""A historical SKETCH_ACCEPTED is usable only after its actual graph is closed.

Contract source: Prove2Me official references/prove.md, reductions and status
sections (https://prove2.me/references/prove.md). SKETCH_ACCEPTED records a
verified reduction; parent theorem resolution is separately reported as Proved.
This module never changes or relabels a server submission status.
"""
from pathlib import Path
import hashlib

DOC_PATH = Path(__file__).resolve().parent / "docs/prove_0_14_5_snapshot.md"
DOC_SHA256 = "64c76b50218c9e8f5cae65f04352c4aaa0d6b24d014326086e557eeddd6abf33"


def official_contract():
    if hashlib.sha256(DOC_PATH.read_bytes()).hexdigest() != DOC_SHA256:
        raise ValueError("Official reduction/status documentation snapshot changed")
    return {"source":"https://prove2.me/references/prove.md", "snapshot_path":str(DOC_PATH), "snapshot_sha256":DOC_SHA256}


def validate_closed_sketch(theorem_id, submission_id, actual, verification, leaves, decompositions, env, expected_theorem_modules=()):
    if actual.get("theorem_id") != theorem_id or actual.get("status") != "Proved":
        raise ValueError("Sketch parent is not actually Proved")
    if actual.get("visibility") != "public" or actual.get("mathlib_rev") != env or actual.get("flags"):
        raise ValueError("Sketch parent public environment differs")
    if (verification.get("status") != "SKETCH_ACCEPTED" or verification.get("id") != submission_id
            or verification.get("theorem_id") != theorem_id):
        raise ValueError("Historical sketch status/submission identity differs")
    if leaves.get("root_id") != theorem_id or leaves.get("total") != 0 or leaves.get("open_leaves") != []:
        raise ValueError("Sketch dependency graph still has open leaves")
    matches = [d for d in decompositions["decompositions"] if d.get("submission_id") == submission_id]
    if len(matches) != 1 or matches[0].get("deprecated_at") is not None:
        raise ValueError("No unique active decomposition for the same submission")
    children = matches[0]["children"]
    proved, proved_modules = [], set()
    for child in children:
        if child.get("deprecated_at") is not None or child.get("mathlib_rev") != env:
            raise ValueError("Sketch child deprecated or in a different environment")
        if child.get("theorem_id"):
            if child.get("definition_id") or child.get("status") != "Proved":
                raise ValueError("Sketch direct theorem child is not Proved")
            if not child.get("theorem_name") or child["theorem_id"] in proved:
                raise ValueError("Sketch child theorem name absent or ID duplicated")
            proved.append(child["theorem_id"])
            proved_modules.add("Theorems.Thm_" + child["theorem_name"].replace(".", "_"))
        elif not child.get("definition_id"):
            raise ValueError("Unrecognized sketch dependency child")
    if not proved:
        raise ValueError("No proved theorem children in the accepted reduction")
    expected = {m for m in expected_theorem_modules if m.startswith("Theorems.")}
    if not expected <= proved_modules:
        raise ValueError("Sketch decomposition misses frozen proof dependencies")
    contract = official_contract()
    return {"status":"closed", "theorem_id":theorem_id, "submission_id":submission_id,
            "submission_status":"SKETCH_ACCEPTED", "theorem_status":"Proved",
            "open_leaf_count":0, "all_direct_theorem_children_proved":True,
            "proved_theorem_child_ids":proved, "direct_definition_children":len(children)-len(proved),
            "status_was_not_relabelled":True, "proved_theorem_child_modules":sorted(proved_modules),
            "frozen_expected_theorem_modules":sorted(expected), "official_contract":contract}


def validate_recorded_closure(state, actual, row, env, sha, load):
    recorded = state.get("closed_sketch", {})
    if (recorded.get("status") != "closed" or recorded.get("submission_status") != "SKETCH_ACCEPTED"
            or recorded.get("solution_sha256") != row["solution_sha256"]
            or recorded.get("source_payload_sha256") != state.get("payload_sha256")):
        raise ValueError("Historical sketch lacks a source-bound recorded closure")
    files = recorded.get("artifact_files_sha256", {})
    required = ("theorem.json", "verification.json", "open-leaves.json", "decompositions.json")
    directory = Path(recorded["artifact_directory"])
    for filename in required:
        if str(directory / filename) not in files:
            raise ValueError("Recorded sketch closure artifact missing")
    for filename,digest in files.items():
        path = Path(filename)
        if path.resolve().parent != directory.resolve() or sha(path.read_bytes()) != digest:
            raise ValueError("Recorded sketch closure artifact hash differs")
    checked = validate_closed_sketch(state["theorem_id"],state["submission_id"],actual,state["verification"],
        load(directory / "open-leaves.json"),load(directory / "decompositions.json"),env,row.get("proof_depends_on", ()))
    artifact_checked = validate_closed_sketch(state["theorem_id"],state["submission_id"],
        load(directory / "theorem.json"),load(directory / "verification.json"),
        load(directory / "open-leaves.json"),load(directory / "decompositions.json"),env,row.get("proof_depends_on", ()))
    for key in checked:
        if checked[key] != recorded.get(key) or checked[key] != artifact_checked.get(key):
            raise ValueError("Recorded closure facts differ: " + key)
    return checked
