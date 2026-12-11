#!/usr/bin/env python3
"""Resume accepted dependency-closed tasks from exact local receipts.

Only Transport.run is overridden. Publication, proof, pending-write policy,
HTTP handling, mathematical manifest, and gate are unchanged. Cached terminal
receipts are a declared reuse of earlier acceptance, not a fresh server audit.
A separate final readback_parallel.py run must freshly check the whole graph.
"""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import transport_exact_r3 as exact
core = exact.core
BaseTransport = core.Transport


def exact_actual(actual, payload, kind, ident):
    idkey = "definition_id" if kind == "definition" else "theorem_id"
    fields = (("definition_name", "definition", "definition_title") if kind == "definition"
              else ("theorem_name", "preamble", "formal_statement", "theorem_title"))
    if actual.get(idkey) != ident:
        raise ValueError("Cached public ID differs")
    for field in fields + ("source", "natural_language_statement"):
        if actual.get(field) != payload[field]:
            raise ValueError("Cached actual payload differs: " + field)
    if set(actual.get("tags", [])) != set(payload.get("tags", [])):
        raise ValueError("Cached actual tags differ")
    if actual.get("visibility") != "public" or actual.get("mathlib_rev") != core.REV or actual.get("flags"):
        raise ValueError("Cached actual public environment/flag check failed")
    if kind == "theorem" and actual.get("status") not in ("Open", "Proved"):
        raise ValueError("Cached actual theorem status is not usable")


def seed_completed(transport):
    """Offline-only seed discovery; malformed completed evidence is rejected."""
    candidates, evidence, excluded, file_bytes = set(), {}, [], {}
    for kind, rows in (("definition", transport.manifest["definitions"]), ("theorem", transport.manifest["theorems"])):
        for row in rows:
            path = transport.state_path(row)
            if not path.exists():
                continue
            raw = path.read_bytes()
            state = core.load(path)
            if state.get("publish_write_pending") or state.get("proof_write_pending"):
                excluded.append({"key":row["key"], "reason":"unresolved-pending-write"})
                continue
            idkey = "definition_id" if kind == "definition" else "theorem_id"
            ident = state.get(idkey)
            actual_path = path.with_suffix(".actual.json")
            if not ident or not state.get("exact_code_bytes") or not actual_path.exists():
                continue
            payload = row["payload"] if kind == "definition" else row["problem"]
            if state.get("payload_sha256") != core.sha(core.canonical(payload)):
                raise ValueError("Cached source payload hash differs: " + row["key"])
            job = state.get("publish_job", {})
            if state.get("job_id"):
                if job.get("status") != "PUBLISHED":
                    continue
                if job.get("id") != state["job_id"]:
                    raise ValueError("Cached publication job ID differs: " + row["key"])
                public_id = job.get("definition_id") or job.get("theorem_id")
                if public_id != ident:
                    raise ValueError("Cached publication result ID differs: " + row["key"])
            elif not (row.get("existing_id") == ident or state.get("publication_reconciled_by_name") is True):
                continue
            if row.get("existing_id") and row["existing_id"] != ident:
                raise ValueError("Existing target ID differs: " + row["key"])
            actual_raw = actual_path.read_bytes()
            actual = core.load(actual_path)
            exact_actual(actual, payload, kind, ident)
            pubkey = ("def:" if kind == "definition" else "pub:") + row["key"]
            candidates.add(pubkey)
            evidence[pubkey] = {"key":row["key"], "kind":kind, "id":ident,
                "source_payload_sha256":state["payload_sha256"], "state_sha256":core.sha(raw),
                "actual_sha256":core.sha(actual_raw), "prior_job_id":state.get("job_id"),
                "terminal_publication_reused":True}
            file_bytes[str(path)] = raw
            file_bytes[str(actual_path)] = actual_raw
            if kind != "theorem":
                continue
            verification = state.get("verification", {})
            if verification.get("status") != "ACCEPTED" or not state.get("proof_bytes_match"):
                continue
            sid = state.get("submission_id")
            if not sid or verification.get("id") != sid or verification.get("theorem_id") != ident:
                raise ValueError("Cached accepted submission identity differs: " + row["key"])
            expected = row["solution_sha256"]
            if (state.get("status") != "Proved" or actual.get("status") != "Proved"
                    or state.get("solution_sha256") != expected or state.get("returned_proof_sha256") != expected):
                raise ValueError("Cached Proved/proof hash receipt differs: " + row["key"])
            returned_path = path.with_suffix(".returned.lean")
            returned = returned_path.read_bytes()
            if returned != row["solution"].encode() or core.sha(returned) != expected:
                raise ValueError("Cached accepted proof bytes differ: " + row["key"])
            proofkey = "proof:" + row["key"]
            candidates.add(proofkey)
            evidence[proofkey] = {"key":row["key"], "kind":"proof", "id":ident,
                "prior_submission_id":sid, "solution_sha256":expected,
                "source_payload_sha256":state["payload_sha256"], "state_sha256":core.sha(raw),
                "actual_sha256":core.sha(actual_raw), "terminal_acceptance_reused":True}
            file_bytes[str(returned_path)] = returned
    # Cached parent acceptance cannot stand on a missing/corrupt/uncertain
    # child receipt. Refuse to start rather than silently using an open child.
    violations = [{"task":key,"missing":[d for d in transport.tasks[key][1] if d not in candidates]}
                  for key in sorted(candidates) if any(d not in candidates for d in transport.tasks[key][1])]
    if violations:
        raise ValueError("Cached seed is not dependency-closed: " + repr(violations[:5]))
    return candidates, evidence, excluded, file_bytes


class ReceiptResumeTransport(BaseTransport):
    def run(self, workers=16):
        if not 1 <= workers <= 16:
            raise ValueError("Use 1–16 publisher workers")
        with self.publisher_lock():
            seeds, seed_evidence, excluded, seed_files = seed_completed(self)
            seed_dir = self.records / ("SEED_" + self.current_run)
            seed_dir.mkdir()
            for source, content in seed_files.items():
                destination = seed_dir / Path(source).name
                with destination.open("xb") as handle:
                    handle.write(content)
            seed_receipt = {"status":"exact-local-terminal-receipts-reused", "at":core.now(),
                "manifest_sha256":core.sha(self.manifest_path.read_bytes()),
                "gate_sha256":core.sha(self.gate_path.read_bytes()),
                "cached_tasks":len(seeds), "total_tasks":len(self.tasks),
                "cached_definitions":sum(k.startswith("def:") for k in seeds),
                "cached_public_theorems":sum(k.startswith("pub:") for k in seeds),
                "cached_accepted_proofs":sum(k.startswith("proof:") for k in seeds),
                "dependency_closed":True, "fresh_server_recheck_claimed":False,
                "excluded":excluded, "evidence":seed_evidence,
                "preserved_original_file_sha256":{p:core.sha(b) for p,b in seed_files.items()}}
            core.exclusive_json(seed_dir / "SEED_RECEIPT.json", seed_receipt)
            print("RESUME EXACT RECEIPTS",len(seeds),"cached /",len(self.tasks),"total; fresh final audit still required",flush=True)
            # Only the original external-dependency checks are repeated. No
            # publication/proof routine is called for an accepted seed task.
            self.check_external()
            todo = set(self.tasks) - seeds
            done, running, results, failures = set(seeds), {}, [], []
            with ThreadPoolExecutor(max_workers=workers) as pool:
                while todo or running:
                    if not failures:
                        ready = sorted(k for k in todo if set(self.tasks[k][1]) <= done)
                        for key in ready[:max(0,workers-len(running))]:
                            row = self.tasks[key][0]
                            fn = self.proof if key.startswith("proof:") else lambda r,k=key:self.publication(r,"definition" if k.startswith("def:") else "theorem")
                            running[pool.submit(fn,row)] = key
                            todo.remove(key)
                    if not running:
                        if todo and not failures:
                            raise ValueError("Resume scheduler stalled")
                        break
                    finished,_ = wait(running,return_when=FIRST_COMPLETED,timeout=30)
                    for future in finished:
                        key = running.pop(future)
                        try:
                            results.append(future.result())
                            done.add(key)
                        except Exception as error:
                            failures.append({"task":key,"error":type(error).__name__+": "+str(error),"at":core.now()})
                            print("TRANSPORT HALTED",key,str(error),flush=True)
                    core.save(self.records / "RUN_PROGRESS.json", {"run":self.current_run,"at":core.now(),
                        "completed":len(done),"cached_completed":len(seeds),"new_completed":len(done)-len(seeds),
                        "total":len(self.tasks),"running":list(running.values()),"remaining":len(todo),"failures":failures})
            receipt = {"status":"FAILED" if failures else "ALL_TASKS_SATISFIED_FINAL_READBACK_REQUIRED",
                "at":core.now(),"manifest_sha256":core.sha(self.manifest_path.read_bytes()),
                "gate_sha256":core.sha(self.gate_path.read_bytes()),"results":results,
                "cached_task_count":len(seeds),"new_task_count":len(results),"total_task_count":len(self.tasks),
                "seed_receipt_path":str(seed_dir / "SEED_RECEIPT.json"),
                "seed_receipt_sha256":core.sha((seed_dir / "SEED_RECEIPT.json").read_bytes()),
                "failures":failures,"remaining":sorted(todo),"mission_writes":0,
                "single_fresh_run_claimed":False,"fresh_final_server_readback_complete":False,
                "automatic_serial_readback_skipped":True}
            core.exclusive_json(self.records / ("RUN_"+self.current_run+".json"),receipt)
            if failures:
                raise RuntimeError("Transport failed; preserve receipts and resolve the recorded task")
            if len(done) != len(self.tasks):
                raise ValueError("Not all dependency tasks are satisfied")
            print("ALL TASKS SATISFIED; cached",len(seeds),"new",len(results),"; run independent parallel fresh readback next",flush=True)
            return receipt


core.Transport = ReceiptResumeTransport
if __name__ == "__main__":
    core.main()
