#!/usr/bin/env python3
"""Resume direct proofs and historically accepted reductions whose graph is closed.

The real server verification status is preserved verbatim. SKETCH_ACCEPTED
alone never counts as finished. Same-submission graph closure, actual Proved,
source-bound exact proof bytes, and the frozen dependency interface are checked.
No original submission is reposted and no old wrapper/math/gate is changed.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import transport_resume_r4 as r4
import sketch_closure_r5 as closure
core = r4.core
exact_actual = r4.exact_actual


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
            if verification.get("status") not in ("ACCEPTED", "SKETCH_ACCEPTED") or not state.get("proof_bytes_match"):
                continue
            if verification.get("status") == "SKETCH_ACCEPTED" and not state.get("closed_sketch"):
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
            if verification["status"] == "SKETCH_ACCEPTED":
                closure.validate_recorded_closure(state, actual, row, core.REV, core.sha, core.load)
            proofkey = "proof:" + row["key"]
            candidates.add(proofkey)
            evidence[proofkey] = {"key":row["key"], "kind":"proof", "id":ident,
                "prior_submission_id":sid, "solution_sha256":expected,
                "source_payload_sha256":state["payload_sha256"], "state_sha256":core.sha(raw),
                "actual_sha256":core.sha(actual_raw), "terminal_acceptance_reused":True, "actual_submission_status":verification["status"],
                "closed_sketch_reused":verification["status"] == "SKETCH_ACCEPTED"}
            file_bytes[str(returned_path)] = returned
    # Cached parent acceptance cannot stand on a missing/corrupt/uncertain
    # child receipt. Refuse to start rather than silently using an open child.
    violations = [{"task":key,"missing":[d for d in transport.tasks[key][1] if d not in candidates]}
                  for key in sorted(candidates) if any(d not in candidates for d in transport.tasks[key][1])]
    if violations:
        raise ValueError("Cached seed is not dependency-closed: " + repr(violations[:5]))
    return candidates, evidence, excluded, file_bytes


class ReceiptResumeTransportR5(r4.ReceiptResumeTransport):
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
                "cached_successful_proofs":sum(k.startswith("proof:") for k in seeds),
                "cached_actual_submission_status_counts":{status:sum(k.startswith("proof:") and seed_evidence[k].get("actual_submission_status") == status for k in seeds)
                    for status in ("ACCEPTED", "SKETCH_ACCEPTED")},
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
            actual_statuses = {}
            for row in self.manifest["theorems"]:
                path = self.state_path(row)
                if path.exists():
                    actual = core.load(path).get("verification", {}).get("status", "NO_VERIFICATION")
                    actual_statuses[actual] = actual_statuses.get(actual, 0) + 1
            receipt = {"status":"FAILED" if failures else "ALL_TASKS_SATISFIED_FINAL_READBACK_REQUIRED",
                "at":core.now(),"manifest_sha256":core.sha(self.manifest_path.read_bytes()),
                "gate_sha256":core.sha(self.gate_path.read_bytes()),"results":results,
                "cached_task_count":len(seeds),"new_task_count":len(results),"total_task_count":len(self.tasks),
                "seed_receipt_path":str(seed_dir / "SEED_RECEIPT.json"),
                "seed_receipt_sha256":core.sha((seed_dir / "SEED_RECEIPT.json").read_bytes()),
                "failures":failures,"remaining":sorted(todo),"mission_writes":0,
                "single_fresh_run_claimed":False,"fresh_final_server_readback_complete":False,
                "actual_submission_status_counts":actual_statuses,
                "all_submission_statuses_accepted_claimed":False,
                "historical_sketches_count_only_with_source_bound_proved_closed_graph":True,
                "automatic_serial_readback_skipped":True}
            core.exclusive_json(self.records / ("RUN_"+self.current_run+".json"),receipt)
            if failures:
                raise RuntimeError("Transport failed; preserve receipts and resolve the recorded task")
            if len(done) != len(self.tasks):
                raise ValueError("Not all dependency tasks are satisfied")
            print("ALL TASKS SATISFIED; cached",len(seeds),"new",len(results),"; run independent parallel fresh readback next",flush=True)
            return receipt


    def proof(self, row):
        try:
            result = super().proof(row)
            state = core.load(self.state_path(row))
            result["actual_submission_status"] = state["verification"]["status"]
            return result
        except RuntimeError as error:
            if not str(error).startswith("Terminal SKETCH_ACCEPTED; inspect "):
                raise
        state, state_path = self.state(row, "theorem")
        verification = state.get("verification", {})
        if (verification.get("status") != "SKETCH_ACCEPTED" or not state.get("submission_id")
                or state.get("proof_write_pending") or state.get("publish_write_pending")):
            raise RuntimeError("Historical sketch recovery lacks an unambiguous original submission")
        c = core.client()
        actual = self.exact_readback(c, row, state, state_path, "theorem")
        exact_actual(actual, row["problem"], "theorem", state["theorem_id"])
        if actual.get("status") != "Proved":
            raise RuntimeError("Historical sketch parent is not Proved; no new proof is posted")
        directory = (self.records / ("CLOSED_SKETCH_" + self.current_run + "_" + row["key"].replace(".", "_"))).resolve()
        directory.mkdir()
        core.exclusive_json(directory / "theorem.json", actual)
        core.exclusive_json(directory / "verification.json", verification)
        leaves = c.get("/theorems/" + state["theorem_id"] + "/open-leaves")
        core.exclusive_json(directory / "open-leaves.json", leaves)
        decompositions = c.get("/theorems/" + state["theorem_id"] + "/decompositions")
        core.exclusive_json(directory / "decompositions.json", decompositions)
        checked = closure.validate_closed_sketch(state["theorem_id"], state["submission_id"], actual,
            verification, leaves, decompositions, core.REV, row.get("proof_depends_on", ()))
        returned = c.get("/submissions/" + state["submission_id"] + "/solution")
        core.exclusive_json(directory / "returned.json", returned)
        content = returned["content"]
        expected = row["solution_sha256"]
        if not isinstance(content, str) or content != row["solution"] or core.sha(content) != expected:
            raise ValueError("Historical sketch returned proof bytes differ")
        proof_path = state_path.with_suffix(".returned.lean")
        if proof_path.exists():
            if proof_path.read_bytes() != content.encode():
                raise ValueError("Existing historical sketch proof file differs")
        else:
            with proof_path.open("xb") as handle:
                handle.write(content.encode())
        checked.update(checked_at=core.now(), solution_sha256=expected,
            source_payload_sha256=state["payload_sha256"], artifact_directory=str(directory),
            artifact_files_sha256={str(p):core.sha(p.read_bytes()) for p in directory.iterdir() if p.is_file()})
        # Preserve verification.status == SKETCH_ACCEPTED exactly as the server
        # returned it. Proved is the separate, checked theorem graph status.
        state.update(closed_sketch=checked, proof_bytes_match=True, returned_proof_sha256=expected,
            solution_sha256=expected, proved_readback_at=core.now(), status="Proved")
        core.save(state_path, state)
        print("CLOSED-SKETCH+PROVED+EXACT-PROOF", row["key"], state["theorem_id"], "original status SKETCH_ACCEPTED", flush=True)
        return {"kind":"proof", "key":row["key"], "id":state["theorem_id"],
            "submission_id":state["submission_id"], "status":"Proved", "solution_sha256":expected,
            "actual_submission_status":"SKETCH_ACCEPTED", "closed_sketch":True,
            "open_leaf_count":0, "all_direct_theorem_children_proved":True}


# New R5 scheduler preserves R4 task/POST policy and reports actual statuses.
core.Transport = ReceiptResumeTransportR5
if __name__ == "__main__":
    core.main()
