#!/usr/bin/env python3
"""Read-only final acceptance audit, parallel GETs, original receipts untouched.

Run ONLY after the publisher has released the task-global transport lock.
All original tasks must already be accepted, with their exact returned proof
bytes on disk. This tool never uploads, publishes, verifies anew, or invokes
Transport.proof/publication/state. Authentication refresh is the sole permitted
non-GET request. Every fresh readback is saved under an exclusively new output
directory, and every original receipt/proof file is hashed before and after.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import fcntl
import hashlib
import json
from pathlib import Path
import sys
import threading
import urllib.parse

ROOT = Path(__file__).resolve().parents[3]
TASK = ROOT / "release/c2_fullproof_20261211"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import transport_exact_r3 as exact
import sketch_closure_r5 as closure
network = exact.network
core = exact.core
LOCAL = threading.local()


class ReadOnlyClient(exact.ExactReadClient):
    def request(self, method, path, body=None, mime="application/json", auth=True):
        if method != "GET" and not (method == "POST" and path == "/agent/refresh" and auth is False):
            raise RuntimeError("Read-only audit forbids non-GET: " + method + " " + path)
        return super().request(method, path, body, mime, auth)


def read_client():
    if not hasattr(LOCAL, "client"):
        LOCAL.client = ReadOnlyClient(core.CREDENTIALS)
    return LOCAL.client


def sha_file(path):
    return core.sha(Path(path).read_bytes())


def state_path(records, row):
    return records / (row["key"].replace(".", "_") + ".json")


@contextmanager
def audit_lock():
    # Same lock as the sole publisher; opening without truncation preserves its
    # last-run metadata and refuses to run concurrently with writes/readback.
    path = TASK / "TRANSPORT.lock"
    with path.open("a+") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise RuntimeError("An active publisher/audit still owns " + str(path))
        yield


def preflight_receipts(manifest, records):
    """Zero network; missing/unfinished/uncertain work is a hard stop."""
    receipt_rows = []
    for kind, rows in (("definition", manifest["definitions"]), ("theorem", manifest["theorems"])):
        for row in rows:
            path = state_path(records, row)
            state = core.load(path)
            payload = row["payload"] if kind == "definition" else row["problem"]
            if state.get("payload_sha256") != core.sha(core.canonical(payload)):
                raise ValueError("Original payload receipt hash mismatch: " + row["key"])
            if state.get("publish_write_pending") or state.get("proof_write_pending"):
                raise ValueError("Uncertain original POST remains: " + row["key"])
            if state.get("exact_code_bytes") is not True:
                raise ValueError("Original exact-code readback absent: " + row["key"])
            ident = state.get("definition_id" if kind == "definition" else "theorem_id")
            if not ident:
                raise ValueError("Original public ID absent: " + row["key"])
            if state.get("job_id") and state.get("publish_job", {}).get("status") != "PUBLISHED":
                raise ValueError("Original publication is not terminal PUBLISHED: " + row["key"])
            if kind == "theorem":
                if row.get("existing_id") and row["existing_id"] != ident:
                    raise ValueError("Existing target ID changed")
                verification = state.get("verification", {})
                if verification.get("status") not in ("ACCEPTED", "SKETCH_ACCEPTED") or not state.get("submission_id"):
                    raise ValueError("Original proof is neither ACCEPTED nor a recorded closed sketch: " + row["key"])
                if verification["status"] == "SKETCH_ACCEPTED":
                    actual = core.load(path.with_suffix(".actual.json"))
                    closure.validate_recorded_closure(state, actual, row, core.REV, core.sha, core.load)
                if verification.get("id") != state["submission_id"] or verification.get("theorem_id") != ident:
                    raise ValueError("Original accepted submission identity differs: " + row["key"])
                expected = row["solution_sha256"]
                if (state.get("solution_sha256") != expected or state.get("returned_proof_sha256") != expected
                        or state.get("proof_bytes_match") is not True or state.get("status") != "Proved"):
                    raise ValueError("Original proof byte/Proved receipt absent: " + row["key"])
                returned = path.with_suffix(".returned.lean")
                if returned.read_bytes() != row["solution"].encode() or sha_file(returned) != expected:
                    raise ValueError("Original returned proof differs: " + row["key"])
            receipt_rows.append({"kind":kind, "key":row["key"], "path":str(path),
                                 "sha256":sha_file(path), "id":ident,
                                 "submission_id":state.get("submission_id"),
                                 "actual_submission_status":state.get("verification", {}).get("status")})
    return receipt_rows


def validate_public(actual, payload, kind):
    required = ("definition_name", "definition") if kind == "definition" else ("theorem_name", "preamble", "formal_statement")
    for field in required:
        if actual.get(field) != payload[field]:
            raise ValueError("Fresh public bytes differ: " + field)
    for field in ("source", "natural_language_statement", "definition_title" if kind == "definition" else "theorem_title"):
        if actual.get(field) != payload[field]:
            raise ValueError("Fresh metadata differs: " + field)
    if set(actual.get("tags", [])) != set(payload.get("tags", [])):
        raise ValueError("Fresh tags differ")
    if actual.get("visibility") != "public" or actual.get("mathlib_rev") != core.REV or actual.get("flags"):
        raise ValueError("Fresh visibility/environment/flag check failed")
    if kind == "theorem" and actual.get("status") != "Proved":
        raise ValueError("Fresh theorem status is not Proved")


def check_definition(row, receipt, output, get_client):
    c = get_client()
    path = output / (row["key"].replace(".", "_") + ".actual.json")
    actual = c.get("/definitions/" + receipt["id"])
    core.exclusive_json(path, actual)
    validate_public(actual, row["payload"], "definition")
    return {"kind":"definition", "key":row["key"], "id":receipt["id"],
            "exact_code_and_metadata":True, "fresh_readback_sha256":sha_file(path)}


def check_theorem(row, receipt, output, get_client):
    c = get_client()
    slug = row["key"].replace(".", "_")
    actual = c.get("/theorems/" + receipt["id"])
    actual_path = output / (slug + ".actual.json")
    core.exclusive_json(actual_path, actual)
    validate_public(actual, row["problem"], "theorem")
    verification = c.get("/verify?" + urllib.parse.urlencode({"submission_id":receipt["submission_id"]}))
    verification_path = output / (slug + ".verification.json")
    core.exclusive_json(verification_path, verification)
    result = verification.get("job", verification)
    if (result.get("status") not in ("ACCEPTED", "SKETCH_ACCEPTED") or result.get("id") != receipt["submission_id"]
            or result.get("theorem_id") != receipt["id"]):
        raise ValueError("Fresh successful submission status/identity differs: " + row["key"])
    closed_sketch = None
    closure_paths = []
    if result["status"] == "SKETCH_ACCEPTED":
        leaves = c.get("/theorems/" + receipt["id"] + "/open-leaves")
        leaves_path = output / (slug + ".open-leaves.json")
        core.exclusive_json(leaves_path, leaves)
        closure_paths.append(leaves_path)
        decompositions = c.get("/theorems/" + receipt["id"] + "/decompositions")
        decomposition_path = output / (slug + ".decompositions.json")
        core.exclusive_json(decomposition_path, decompositions)
        closure_paths.append(decomposition_path)
        closed_sketch = closure.validate_closed_sketch(receipt["id"],receipt["submission_id"],actual,result,
            leaves,decompositions,core.REV,row.get("proof_depends_on", ()))
    returned = c.get("/submissions/" + receipt["submission_id"] + "/solution")
    returned_path = output / (slug + ".returned.json")
    core.exclusive_json(returned_path, returned)
    code = returned["content"]
    if not isinstance(code, str) or code != row["solution"] or core.sha(code) != row["solution_sha256"]:
        raise ValueError("Fresh returned solution bytes differ: " + row["key"])
    proof_path = output / (slug + ".returned.lean")
    with proof_path.open("xb") as handle:
        handle.write(code.encode())
    return {"kind":"proof", "key":row["key"], "id":receipt["id"],
            "submission_id":receipt["submission_id"], "status":"Proved",
            "solution_sha256":core.sha(code), "exact_returned_proof_bytes":True,
            "actual_submission_status":result["status"], "closed_sketch":closed_sketch,
            "fresh_readbacks_sha256":{str(p.name):sha_file(p) for p in [actual_path, verification_path, returned_path, proof_path] + closure_paths}}


def check_missions(transport, output, get_client):
    c = get_client()
    for label, ident in core.MISSIONS.items():
        actual = c.get("/mission-proposals/" + ident)
        core.exclusive_json(output / ("final_mission_" + label + ".json"), actual)
        before = core.load(transport.baseline_file(label))
        if core.mission_structure(actual) != core.mission_structure(before):
            raise ValueError("Proposal structure changed: " + label)
        milestones = c.get("/mission-proposals/" + ident + "/milestones")
        core.exclusive_json(output / ("final_milestones_" + label + ".json"), milestones)
        before = core.load(transport.baseline_file(label, milestones=True))
        if core.milestone_structure(milestones) != core.milestone_structure(before):
            raise ValueError("Proposal milestone structure changed: " + label)
    # This core helper contains only GETs and fresh artifact writes. Give it
    # the new output directory, never the publisher's original state directory.
    observer = core.Transport.__new__(core.Transport)
    observer.baseline, observer.records = transport.baseline, output
    return observer.live_readback(c)


def snapshot_files(records, exclude=None):
    files = {}
    for path in sorted(records.rglob("*")):
        if path.is_file() and (exclude is None or not path.is_relative_to(exclude)):
            files[str(path)] = sha_file(path)
    return files


def run_parallel(transport, output, workers=8, get_client=read_client):
    records = transport.records
    # Require a fresh child directory and preserve existing run/failure history.
    output = Path(output).resolve()
    if output.exists():
        raise ValueError("Output directory exists; choose a fresh readback directory")
    original_files = snapshot_files(records)
    immutable_inputs = {str(p):sha_file(p) for p in (transport.manifest_path, transport.gate_path)}
    accepted = preflight_receipts(transport.manifest, records)
    output.mkdir(parents=True, exist_ok=False)
    core.exclusive_json(output / "ORIGINAL_ACCEPTED_RECEIPTS.json", {"receipts":accepted})
    core.exclusive_json(output / "ORIGINAL_FILES_PRE.json", original_files)
    core.exclusive_json(output / "AUDIT_STARTED.json", {"at":core.now(), "workers":workers,
        "original_state_mutation":False, "publication_or_proof_posts":0,
        "manifest_sha256":sha_file(transport.manifest_path), "gate_sha256":sha_file(transport.gate_path)})
    by_key = {r["key"]:r for r in accepted}
    results, failures = [], []
    try:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = {}
            for row in transport.manifest["definitions"]:
                futures[pool.submit(check_definition,row,by_key[row["key"]],output,get_client)] = row["key"]
            for row in transport.manifest["theorems"]:
                futures[pool.submit(check_theorem,row,by_key[row["key"]],output,get_client)] = row["key"]
            for future in as_completed(futures):
                key = futures[future]
                try:
                    results.append(future.result())
                except Exception as error:
                    failures.append({"key":key, "error":type(error).__name__ + ": " + str(error)})
                if len(results) % 25 == 0 or failures:
                    print("READ-ONLY FINAL AUDIT",len(results),"/",len(futures),"failures",len(failures),flush=True)
        if failures:
            raise RuntimeError("Fresh proof/definition readback failed; inspect FAILED.json")
        live = check_missions(transport, output, get_client)
        if any(sha_file(path) != digest for path,digest in immutable_inputs.items()):
            raise ValueError("Manifest/gate inputs changed during audit")
        changed = [path for path,digest in original_files.items() if not Path(path).is_file() or sha_file(path) != digest]
        if changed:
            raise ValueError("Original publisher receipts changed: " + repr(changed[:5]))
        current = snapshot_files(records, exclude=output)
        if current != original_files:
            raise ValueError("Original publisher receipt file set changed during audit")
        roots = [r for r in results if r.get("id") in set(core.TARGET_IDS.values())]
        if len(roots) != 9 or not all(r["status"] == "Proved" for r in roots):
            raise ValueError("Not all nine original targets are freshly Proved")
        receipt = {"status":"ALL_NINE_EXISTING_TARGETS_PROVED", "checked_at":core.now(),
            "mode":"parallel-read-only-fresh-server-readback", "workers":workers,
            "manifest_sha256":sha_file(transport.manifest_path), "gate_sha256":sha_file(transport.gate_path),
            "definitions":len(transport.manifest["definitions"]), "proved_theorems":len(transport.manifest["theorems"]),
            "actual_submission_status_counts":{status:sum(r.get("actual_submission_status") == status for r in results)
                for status in ("ACCEPTED", "SKETCH_ACCEPTED")},
            "historical_sketches_count_only_with_fresh_proved_closed_graph":True,
            "all_submission_statuses_accepted_claimed":False,
            "target_proofs":sorted(roots,key=lambda r:r["key"]), "all_results":sorted(results,key=lambda r:r["key"]),
            "original_receipts_pre_post_hash_identical":True, "original_file_count":len(original_files),
            "both_mission_structures_unchanged":True, "nine_statement_bytes_unchanged":True,
            "publication_or_proof_posts":0, "mission_writes":0,
            "human_confirm_or_submit_executed":False, "live_mission_readback":live}
        core.exclusive_json(output / "ORIGINAL_FILES_POST.json", current)
        core.exclusive_json(output / "FINAL_READBACK.json", receipt)
        print("FINAL READ-ONLY AUDIT PASS: 9/9 original targets Proved; all proofs exact; structures unchanged",flush=True)
        return receipt
    except Exception as error:
        core.exclusive_json(output / "FAILED.json", {"at":core.now(), "error":type(error).__name__ + ": " + str(error), "failures":failures,
            "original_receipts_changed":[p for p,h in original_files.items() if not Path(p).is_file() or sha_file(p) != h]})
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("manifest", "gate", "baseline", "records", "output"):
        parser.add_argument("--"+name, required=True, type=Path)
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    if not 1 <= args.workers <= 16:
        raise ValueError("Use 1–16 read-only workers")
    # Transport constructor validates the exact manifest/gate and immutable nine
    # statement bytes; it does not issue a network request or change receipts.
    transport = core.Transport(args.manifest,args.gate,args.baseline,args.records)
    with audit_lock():
        run_parallel(transport,args.output,args.workers)


if __name__ == "__main__":
    main()
