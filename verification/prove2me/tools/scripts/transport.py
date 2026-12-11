#!/usr/bin/env python3
"""Frozen, validation-gated, resume-safe Prove2Me proof transport.

Offline commands: prepare, check. Network commands: baseline, publish, readback.
This tool NEVER edits a mission/proposal and never retries an uncertain write.
Every POST is preceded by an atomic durable pending receipt. Terminal server
responses and downloaded exact proof bytes are retained. No credentials are
copied to the task directory. A single process lock excludes two publishers.

Normalized manifest (all upload code inline, no mutable path indirection):
 {env, definitions:[{key,payload,depends_on:[]}],
  theorems:[{key,problem,existing_id:null,solution,explanation,
             depends_on:[],proof_depends_on:[],is_existing_target:bool}]}
Keys are actual Definition/Theorem module names. Existing platform dependencies
may appear in external_dependencies; they are checked live before any write.
A gate must bind manifest_sha256 and set allow_publication, all_types_match,
proofs_standard_three_axioms_only, solutions_sorry_free, no_own_target_imports,
original_project_imports_absent to true. This is a gate consumer, not a Lean
validator: only the root verifier may create that gate after actual checks.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import fcntl
import hashlib
import json
from pathlib import Path
import sys
import threading
import time
import urllib.parse
import uuid

ROOT = Path(__file__).resolve().parents[3]
TASK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from release_prove2me import Client, REV, save

CREDENTIALS = Path("/home/disk/lean-work/Prove2Me-Kerr/credentials.json")
MISSIONS = {"I":"8fbb11a7-cf7c-4367-a069-a153bd6228d1",
            "II":"3450cbfe-32ff-4344-839c-c60e7b56ffde"}
PREFIX = "SingularityLab.Geometry.LorentzSpacetimeC2."
TARGET_IDS = {PREFIX + k:v for k,v in {
 "c2_noCompactCausalDisconnection_of_HP":"e4253de0-85bc-517b-b72d-3f86a3f760d9",
 "c2_hp1970_causalCore":"2421a7ce-5364-5e36-aaa1-c18ac58244b7",
 "c2_hp1970_ricci":"e1f65353-f77b-53e7-815f-5e991a934658",
 "c2HP1970AreaInitial_iff":"b0583485-81b9-5d19-b079-21424aa15cda",
 "c2_hp1970_causalCore_primaryCurves":"e604a9fd-5e65-5f64-ac0e-dd9b9adf7743",
 "c2_hp1970_closedTrappedSurface_primaryCurves":"9f357f90-975b-5935-8ad2-9b5ef54ef07d",
 "c2_hp1970_pastCone_primaryCurves":"1f337633-eec3-5195-b535-08af58358fbe",
 "c2_hp1970_compactSpacelikeHypersurface_primaryCurves":"b3bb1226-dfa0-5f19-aeef-344afd693ac4",
 "c2_hp1970_geometric_primaryCurves":"485605f4-9cac-5597-83f1-d2bce671e2f3"}.items()}
ACTIVE = {"PENDING","QUEUED","COMPILING","PROCESSING","RUNNING","VERIFYING"}
LOCAL = threading.local()


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(value):
    if isinstance(value, str): value = value.encode()
    return hashlib.sha256(value).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def load(path):
    return json.loads(Path(path).read_text())


def exclusive_json(path, data):
    with Path(path).open("x") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write("\n")


def resolve(path):
    p = Path(path)
    return p if p.is_absolute() else ROOT / p


def text_from(row, field, path_field):
    if field in row: return row[field]
    return resolve(row[path_field]).read_text()


def client():
    if not hasattr(LOCAL, "client"):
        LOCAL.client = Client(CREDENTIALS)
    return LOCAL.client


def module_of(row, kind):
    name = row["definition_name"] if kind == "definition" else row["theorem_name"]
    return ("Definitions.Def_" if kind == "definition" else "Theorems.Thm_") + name.replace(".", "_")


def prepare(args):
    """Freeze generator artifacts; requires complete reviewed metadata."""
    definitions, theorems = load(args.definitions), load(args.proofs)
    metadata = load(args.metadata) if args.metadata else {}
    if isinstance(metadata, dict) and "bundles" in metadata:
        metadata = {r.get("module", r.get("source_module")):r for r in metadata["bundles"]}
    ds = []
    external = {}
    for bundle in definitions["bundles"]:
        if bundle.get("already_published"):
            continue
        payload = dict(bundle.get("payload", bundle.get("metadata", {})))
        payload.update(metadata.get(bundle.get("source_module", bundle.get("module")), {}))
        if not payload:
            raise ValueError("Definition metadata missing: " + str(bundle.get("module")))
        for key in ("definition_name","definition_title","natural_language_statement","source","tags"):
            if key not in payload: raise ValueError("Missing definition payload field " + key)
        payload["definition"] = payload.get("definition") or text_from(bundle, "code", "path")
        payload.update(env=REV, private=False)
        payload = {k:payload[k] for k in ("definition_name","definition_title","natural_language_statement","source","tags","definition","env","private")}
        ds.append({"key":module_of(payload,"definition"), "payload":payload,
                   "depends_on":bundle.get("definition_dependencies", bundle.get("bundle_dependencies", bundle.get("imports", [])))})
    for row in definitions.get("external_dependencies", []):
        external[row["key"]] = row
    ts = []
    for node in theorems["nodes"]:
        problem = {k:v for k,v in node["problem"].items() if k != "kind"}
        code = text_from(node,"solution","solution_path")
        if node.get("solution_sha256") and sha(code) != node["solution_sha256"]:
            raise ValueError("Solution hash mismatch: " + node["theorem_name"])
        is_target = problem["theorem_name"] in TARGET_IDS
        expected_id = TARGET_IDS.get(problem["theorem_name"])
        if node.get("theorem_id") != expected_id:
            raise ValueError("Existing ID differs: " + problem["theorem_name"])
        deps = [n if n.startswith("Theorems.") else "Theorems.Thm_" + n.replace(".","_") for n in node.get("solution_import_nodes", [])]
        ts.append({"key":module_of(problem,"theorem"), "problem":problem,
                   "existing_id":expected_id,"is_existing_target":is_target,
                   "solution":code, "solution_sha256":sha(code),
                   "explanation":node.get("explanation", problem["natural_language_statement"]),
                   "depends_on":node.get("statement_imports", node.get("definition_imports", [])),
                   "proof_depends_on":deps + node.get("definition_imports", [])})
    defined = {r["key"] for r in ds + ts}
    # External dependency records must supply actual public IDs. Old context
    # bundles are recovered from their bound, already-read-back receipt.
    prior = ROOT / "release/c2_confirm_context_20261211/PUBLICATION_RECEIPT.json"
    for row in load(prior)["results"]:
        key = ("Definitions.Def_" if row["kind"] == "definition" else "Theorems.Thm_") + row["name"].replace(".","_")
        if key not in defined:
            external[key] = {"key":key,"kind":row["kind"],"name":row["name"],"id":row["id"]}
    used = set()
    for row in ds + ts:
        for field in ("depends_on","proof_depends_on"):
            row[field] = [d for d in dict.fromkeys(row.get(field, [])) if d.startswith(("Definitions.","Theorems."))]
            used.update(d for d in row[field] if d not in defined)
    missing = used - set(external)
    if missing: raise ValueError("Unresolved external imports: " + repr(sorted(missing)))
    manifest = {"status":"prepared-unvalidated-complete-proof-upload", "env":REV,
                "source_commit":theorems.get("source_commit"), "definitions":ds,"theorems":ts,
                "external_dependencies":[external[k] for k in sorted(used)],
                "generator_inputs_sha256":{str(Path(p)):sha(Path(p).read_bytes()) for p in (args.definitions,args.proofs)}}
    validate_manifest(manifest)
    exclusive_json(args.output, manifest)
    print("PREPARED", len(ds), "definitions", len(ts), "theorems", "sha256", sha(Path(args.output).read_bytes()))


def validate_manifest(manifest):
    if manifest["env"] != REV: raise ValueError("Environment drift")
    ds, ts = manifest["definitions"], manifest["theorems"]
    keys = [r["key"] for r in ds + ts]
    if len(set(keys)) != len(keys): raise ValueError("Duplicate module keys")
    targets = {r["problem"]["theorem_name"]:r["existing_id"] for r in ts if r["is_existing_target"]}
    if targets != TARGET_IDS: raise ValueError("The nine immutable target identities changed")
    for r in ds:
        if r["key"] != module_of(r["payload"],"definition"): raise ValueError("Definition module naming mismatch")
        if r["payload"].get("env") != REV or r["payload"].get("private") is not False:
            raise ValueError("Definition must target the pinned public environment")
        if any(d.startswith("Theorems.") for d in r["depends_on"]):
            raise ValueError("A definition bundle imports theorem stubs")
    for r in ts:
        if r["key"] != module_of(r["problem"],"theorem"): raise ValueError("Theorem module naming mismatch")
        if sha(r["solution"]) != r["solution_sha256"]: raise ValueError("Solution hash mismatch")
        if r["key"] in r["proof_depends_on"]: raise ValueError("Own target dependency")
        if r["existing_id"] != TARGET_IDS.get(r["problem"]["theorem_name"]):
            raise ValueError("Unexpected existing theorem ID")
    tasks = build_tasks(manifest)
    todo, done = set(tasks), set()
    while todo:
        ready = {k for k in todo if set(tasks[k][1]) <= done}
        if not ready: raise ValueError("Task dependency cycle or unresolved dependency: " + repr(sorted(todo)[:8]))
        todo -= ready
        done |= ready
    return tasks


def build_tasks(manifest):
    kinds = {r["key"]:"definition" for r in manifest["definitions"]}
    kinds.update({r["key"]:"theorem" for r in manifest["theorems"]})
    externals = {r["key"] for r in manifest.get("external_dependencies", [])}
    def publication(dep):
        if dep in externals: return None
        if dep not in kinds: raise ValueError("Unknown dependency: " + dep)
        return ("def:" if kinds[dep] == "definition" else "pub:") + dep
    def proof(dep):
        if dep in externals: return None
        if dep not in kinds: raise ValueError("Unknown proof dependency: " + dep)
        return ("def:" if kinds[dep] == "definition" else "proof:") + dep
    tasks = {}
    for row in manifest["definitions"]:
        tasks["def:" + row["key"]] = (row, [p for d in row["depends_on"] if (p:=publication(d))])
    for row in manifest["theorems"]:
        tasks["pub:" + row["key"]] = (row, [p for d in row["depends_on"] if (p:=publication(d))])
        tasks["proof:" + row["key"]] = (row, ["pub:" + row["key"]] + [p for d in row["proof_depends_on"] if (p:=proof(d))])
    return tasks


def mission_structure(row):
    return {k:row.get(k) for k in ("id","name","description","env","visibility","goal_item_ids","item_order")} | {
        "items":[{k:r.get(k) for k in ("id","kind","theorem_id","sort_order")} for r in row["items"]]}


def milestone_structure(row):
    rows = row if isinstance(row,list) else row["milestones"]
    return [{k:r.get(k) for k in ("id","item_id","title","milestone_description","sort_order")} for r in rows]


def live_mission_structure(row):
    """Freeze identity/text/goals, allowing expected theorem-status progress."""
    return {k:row.get(k) for k in ("id","name","description","created_at","mission_type","visibility","fields","creator")} | {
        "goals":[{k:g.get(k) for k in ("theorem_id","theorem_name","theorem_title","formal_statement","natural_language_statement","deprecated_at")}
                 for g in row.get("goals", [])]}


def unwrap_milestones(row):
    # Root's baseline preserves the HTTP envelope; actual Client.get returns
    # just the successful body. Both representations have the same content.
    if isinstance(row, dict) and "http_status" in row:
        if row["http_status"] != 200: raise ValueError("Baseline live milestones request failed")
        row = row["response"]
    return row


def live_milestone_structure(row):
    row = unwrap_milestones(row)
    rows = row if isinstance(row, list) else row["milestones"]
    return [{k:r.get(k) for k in ("id","title","milestone_description","sort_order","created_by","created_at")} | {
        "theorem":{k:r.get("theorem", {}).get(k) for k in ("id","theorem_name")}}
        for r in rows]


def baseline(args):
    dest = Path(args.output)
    if dest.exists(): raise ValueError("Baseline path exists; preserve it")
    dest.mkdir()
    c = client()
    for label, ident in MISSIONS.items():
        save(dest / ("mission_" + label + ".json"), c.get("/mission-proposals/" + ident))
        save(dest / ("milestones_" + label + ".json"), c.get("/mission-proposals/" + ident + "/milestones"))
    for name, ident in TARGET_IDS.items():
        save(dest / (ident + ".json"), c.get("/theorems/" + ident))
    save(dest / "BASELINE.json", {"checked_at":now(),"targets":TARGET_IDS,"no_mission_writes":True})
    print("BASELINE SAVED", dest)


class Transport:
    def __init__(self, manifest_path, gate_path, baseline_path, records, poll_seconds=5, timeout=3600):
        self.manifest_path, self.gate_path = Path(manifest_path), Path(gate_path)
        self.manifest, self.gate = load(manifest_path), load(gate_path)
        self.tasks = validate_manifest(self.manifest)
        for k in ("allow_publication","all_types_match","proofs_standard_three_axioms_only",
                  "solutions_sorry_free","no_own_target_imports","original_project_imports_absent"):
            if self.gate.get(k) is not True: raise ValueError("Validation gate missing: " + k)
        if self.gate["manifest_sha256"] != sha(self.manifest_path.read_bytes()): raise ValueError("Manifest/gate hash mismatch")
        self.baseline = Path(baseline_path)
        base_index = self.baseline / "BASELINE.json"
        if base_index.exists():
            if load(base_index)["targets"] != TARGET_IDS: raise ValueError("Invalid baseline")
        else:
            base_index = self.baseline.parent / "IMMUTABLE_BASELINE.json"
            indexed = load(base_index)
            if {r["name"]:r["id"] for r in indexed["theorems"]} != TARGET_IDS:
                raise ValueError("Invalid immutable baseline")
            for filename,digest in indexed["mission_files"].items():
                if sha((self.baseline / filename).read_bytes()) != digest:
                    raise ValueError("Immutable mission baseline bytes changed")
        for row in self.manifest["theorems"]:
            if row["is_existing_target"]:
                original = load(self.baseline / (row["existing_id"] + ".json"))
                for k in ("preamble","formal_statement","theorem_name"):
                    if row["problem"][k] != original[k]: raise ValueError("Immutable target changed: " + k)
        self.records = Path(records)
        self.records.mkdir(parents=True, exist_ok=True)
        self.poll_seconds, self.timeout = poll_seconds, timeout
        self.current_run = uuid.uuid4().hex

    def state_path(self, row):
        return self.records / (row["key"].replace(".","_") + ".json")

    def state(self, row, kind):
        p = self.state_path(row)
        s = load(p) if p.exists() else {"name":row["key"],"kind":kind,"created_at":now()}
        payload = row["payload"] if kind == "definition" else row["problem"]
        fingerprint = sha(canonical(payload))
        if s.get("payload_sha256", fingerprint) != fingerprint:
            raise ValueError("Immutable payload changed after attempted publication: " + row["key"])
        s["payload_sha256"] = fingerprint
        return s,p

    def poll(self, c, path, s, p, key, wanted):
        deadline, previous = time.monotonic() + self.timeout, None
        while time.monotonic() < deadline:
            raw = c.get(path)
            row = raw.get("job", raw)
            status = row.get("status")
            s[key], s["last_polled_at"] = row, now()
            save(p,s)
            if status != previous:
                print(s["name"], key, status, flush=True)
                previous = status
            if status == wanted: return row
            if status not in ACTIVE:
                raise RuntimeError("Terminal " + str(status) + "; inspect " + str(p))
            time.sleep(self.poll_seconds)
        raise RuntimeError("Recorded job still active; resume by its ID: " + str(p))

    def exact_readback(self, c, row, s, p, kind):
        payload = row["payload"] if kind == "definition" else row["problem"]
        ident = s["definition_id" if kind == "definition" else "theorem_id"]
        actual = c.get(("/definitions/" if kind == "definition" else "/theorems/") + ident)
        save(p.with_suffix(".actual.json"), actual)
        required = ("definition_name","definition") if kind == "definition" else ("theorem_name","preamble","formal_statement")
        for k in required:
            if actual.get(k) != payload[k]: raise ValueError("Readback bytes differ: " + row["key"] + " " + k)
        if actual["visibility"] != "public" or actual["mathlib_rev"] != REV:
            raise ValueError("Readback visibility/environment mismatch")
        if actual.get("flags"): raise ValueError("Public content flagged")
        if kind == "theorem" and actual["status"] not in ("Open","Proved"):
            raise ValueError("Unexpected theorem status")
        s.update(readback_at=now(),exact_code_bytes=True,status=actual.get("status"),last_run=self.current_run)
        save(p,s)
        return actual

    def publication(self, row, kind):
        c, (s,p) = client(), self.state(row,kind)
        payload = row["payload"] if kind == "definition" else row["problem"]
        idkey = "definition_id" if kind == "definition" else "theorem_id"
        endpoint = "/definitions" if kind == "definition" else "/theorems"
        if row.get("existing_id"):
            if s.get(idkey, row["existing_id"]) != row["existing_id"]: raise ValueError("Existing ID drift")
            s[idkey] = row["existing_id"]
            save(p,s)
        if not s.get(idkey) and not s.get("job_id"):
            namekey = "definition_name" if kind == "definition" else "theorem_name"
            name = payload[namekey]
            listing = c.get(endpoint + "?" + urllib.parse.urlencode({"q":name,"env":REV,"limit":200}))
            hits = [r for r in listing["definitions" if kind == "definition" else "theorems"] if r.get(namekey) == name]
            if len(hits) > 1: raise ValueError("Ambiguous platform name")
            if hits:
                s[idkey] = hits[0].get(idkey) or hits[0]["id"]
                s["publication_reconciled_by_name"] = True
                save(p,s)
            else:
                if s.get("publish_write_pending"):
                    raise RuntimeError("Uncertain publication POST; reconcile publish jobs before retry: " + str(p))
                s.update(publish_write_pending=True,publish_attempt_at=now())
                save(p,s)
                body = payload if kind == "definition" else {"problems":[payload],"env":REV}
                status, reply = c.request("POST", "/submit-definition" if kind == "definition" else "/submit-problem", body)
                s.update(publish_http_status=status,publish_response=reply)
                if status not in (200,201,202) or reply.get("errors"):
                    # Only documented, explicit prequeue rejections resolve
                    # uncertainty. A 5xx response can follow a queued write.
                    s["publish_write_pending"] = not (status in (400,401,403,404,409,413,415,422,429)
                                                       and not reply.get("jobs") and not reply.get("job_id"))
                    save(p,s)
                    raise RuntimeError("Publication rejected HTTP " + str(status) + "; inspect " + str(p))
                # A malformed success leaves pending=true, so no accidental retry.
                jobid = reply["job_id"] if kind == "definition" else reply["jobs"][0]["job_id"]
                s.update(job_id=jobid,publish_write_pending=False)
                save(p,s)
        if not s.get(idkey):
            job = self.poll(c,"/publish-jobs/"+s["job_id"],s,p,"publish_job","PUBLISHED")
            ident = (job.get("definition_id") or job.get("theorem_id")) if kind == "definition" else job["theorem_id"]
            if not ident: raise ValueError("PUBLISHED job lacks public ID")
            s[idkey] = ident
            save(p,s)
        actual = self.exact_readback(c,row,s,p,kind)
        print("PUBLISHED+READBACK",row["key"],actual.get("status", "definition"),flush=True)
        return {"kind":kind,"key":row["key"],"id":s[idkey],"status":actual.get("status"),"readback":True}

    def proof(self, row):
        c, (s,p) = client(), self.state(row,"theorem")
        if not s.get("theorem_id"): raise ValueError("Proof scheduled before publication")
        self.exact_readback(c,row,s,p,"theorem")
        expected = row["solution_sha256"]
        if s.get("solution_sha256", expected) != expected:
            raise ValueError("Proof changed after attempted verification; preserve state and prepare explicit new attempt")
        if not s.get("submission_id"):
            if s.get("proof_write_pending"):
                raise RuntimeError("Uncertain verification POST; reconcile submissions before retry: " + str(p))
            boundary = "----SGCompleteProof" + uuid.uuid4().hex
            parts = []
            for field,value in (("theorem_id",s["theorem_id"]),("proof_type","prove"),("explanation",row["explanation"])):
                parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="{field}"\r\n\r\n{value}\r\n').encode())
            parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="solution.lean"\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n').encode()+row["solution"].encode()+b"\r\n")
            parts.append(f"--{boundary}--\r\n".encode())
            s.update(proof_write_pending=True,proof_attempt_at=now(),solution_sha256=expected)
            save(p,s)
            status, reply = c.request("POST","/verify",b"".join(parts),"multipart/form-data; boundary="+boundary)
            s.update(proof_http_status=status,proof_response=reply)
            if status not in (200,201,202):
                s["proof_write_pending"] = not (status in (400,401,403,404,409,413,415,422,429)
                                                 and not reply.get("submission_id") and not reply.get("id"))
                save(p,s)
                raise RuntimeError("Verification rejected HTTP " + str(status) + "; inspect " + str(p))
            submission = reply.get("submission_id") or reply["id"]
            s.update(submission_id=submission,proof_write_pending=False)
            save(p,s)
        self.poll(c,"/verify?"+urllib.parse.urlencode({"submission_id":s["submission_id"]}),s,p,"verification","ACCEPTED")
        actual = self.exact_readback(c,row,s,p,"theorem")
        if actual["status"] != "Proved": raise ValueError("Accepted proof has not resolved to Proved")
        returned = c.get("/submissions/"+s["submission_id"]+"/solution")
        content = returned["content"]
        if not isinstance(content,str) or sha(content) != expected or content != row["solution"]:
            raise ValueError("Returned solution bytes differ")
        proof_path = p.with_suffix(".returned.lean")
        if proof_path.exists():
            if proof_path.read_text() != content: raise ValueError("Stored proof changed")
        else:
            with proof_path.open("x") as f: f.write(content)
        s.update(proof_bytes_match=True,returned_proof_sha256=sha(content),proved_readback_at=now())
        save(p,s)
        print("ACCEPTED+PROVED+EXACT-PROOF",row["key"],s["theorem_id"],flush=True)
        return {"kind":"proof","key":row["key"],"id":s["theorem_id"],"submission_id":s["submission_id"],"status":"Proved","solution_sha256":expected}

    def check_external(self):
        c = client()
        envs = c.get("/environments")["environments"]
        if not any(e["mathlib_rev"]==REV and e["toolchain"]=="leanprover/lean4:v4.33.1" for e in envs):
            raise ValueError("Pinned platform environment missing")
        payloads = load(ROOT / "release/c2_confirm_context_20261211/PUBLICATION_PAYLOADS.json")
        defs = {r["payload"]["definition_name"]:r["payload"] for r in payloads["definitions"]}
        for dep in self.manifest.get("external_dependencies", []):
            kind = dep["kind"]
            actual = c.get(("/definitions/" if kind == "definition" else "/theorems/")+dep["id"])
            if actual["visibility"]!="public" or actual["mathlib_rev"]!=REV: raise ValueError("External dependency unavailable")
            if kind=="theorem" and actual["status"]!="Proved": raise ValueError("External theorem remains Open")
            if kind=="definition" and dep["name"] in defs:
                if actual["definition"]!=defs[dep["name"]]["definition"]: raise ValueError("External definition changed")
            save(self.records / (dep["key"].replace(".","_")+".external.json"),actual)

    def publisher_lock(self):
        from contextlib import contextmanager
        @contextmanager
        def locked():
            # Task-global lock, not records-global: alternate receipt paths
            # cannot start a second publisher of the same frozen content.
            lock_path = TASK / "TRANSPORT.lock"
            with lock_path.open("a+") as lock:
                try: fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
                except BlockingIOError:
                    lock.seek(0)
                    raise RuntimeError("An active transport owns " + str(lock_path) + ": " + lock.read())
                lock.seek(0)
                lock.truncate()
                lock.write(json.dumps({"run":self.current_run,"records":str(self.records),"started_at":now()}))
                lock.flush()
                yield
        return locked()

    def baseline_file(self, label, milestones=False):
        conventional = self.baseline / (("milestones_" if milestones else "mission_") + label + ".json")
        return conventional if conventional.exists() else self.baseline / (label + ("_milestones" if milestones else "") + ".json")

    def run(self, workers=4):
        with self.publisher_lock():
            self.check_external()
            todo, done, running, results, failures = set(self.tasks), set(), {}, [], []
            with ThreadPoolExecutor(max_workers=workers) as pool:
                while todo or running:
                    if not failures:
                        ready = sorted(k for k in todo if set(self.tasks[k][1])<=done)
                        for key in ready[:max(0,workers-len(running))]:
                            row = self.tasks[key][0]
                            fn = self.proof if key.startswith("proof:") else lambda r,k=key:self.publication(r,"definition" if k.startswith("def:") else "theorem")
                            running[pool.submit(fn,row)] = key
                            todo.remove(key)
                    if not running:
                        if todo and not failures: raise ValueError("Scheduler stalled")
                        break
                    finished,_ = wait(running,return_when=FIRST_COMPLETED,timeout=30)
                    for future in finished:
                        key = running.pop(future)
                        try:
                            result = future.result()
                            results.append(result)
                            done.add(key)
                        except Exception as error:
                            failures.append({"task":key,"error":type(error).__name__+": "+str(error),"at":now()})
                            print("TRANSPORT HALTED",key,str(error),flush=True)
                    save(self.records / "RUN_PROGRESS.json",{"run":self.current_run,"at":now(),"completed":len(done),"total":len(self.tasks),"running":list(running.values()),"remaining":len(todo),"failures":failures})
            receipt = {"status":"FAILED" if failures else "ALL_PUBLISHED_ACCEPTED_AND_PROVED",
                       "at":now(),"manifest_sha256":sha(self.manifest_path.read_bytes()),
                       "gate_sha256":sha(self.gate_path.read_bytes()),"results":results,
                       "failures":failures,"remaining":sorted(todo),"mission_writes":0}
            exclusive_json(self.records / ("RUN_"+self.current_run+".json"),receipt)
            if failures: raise RuntimeError("Transport failed; preserve receipts and fix the recorded task")
            return self.readback()

    def live_readback(self, c):
        """Optionally audit launched missions from the public catalog.

        GET /missions/:id currently returns 405. The supported catalog route
        supplies the actual live goal records; milestones have a separate GET.
        No proposal lifecycle or confirmation assumptions are made here.
        """
        baseline_paths = {label:self.baseline / (label + "_live_catalog_match.json") for label in MISSIONS}
        present = [p.exists() for p in baseline_paths.values()]
        if not any(present):
            return {"checked":False,"reason":"No live mission baseline supplied"}
        if not all(present): raise ValueError("Incomplete live mission baseline")
        expected = {label:load(p) for label,p in baseline_paths.items()}
        wanted = {row["id"] for row in expected.values()}
        found, offset = {}, 0
        while wanted - set(found):
            page = c.get("/missions?" + urllib.parse.urlencode({"limit":100,"offset":offset}))
            save(self.records / ("final_live_catalog_" + str(offset) + ".json"), page)
            rows = page["missions"]
            for row in rows:
                if row["id"] in wanted:
                    if row["id"] in found and found[row["id"]] != row:
                        raise ValueError("Mission catalog changed during pagination")
                    found[row["id"]] = row
            if not rows: break
            offset += len(rows)
            total = page.get("total", page.get("pagination", {}).get("total"))
            if total is not None and offset >= total: break
        if set(found) != wanted: raise ValueError("A baseline live mission is missing from the catalog")
        checks = []
        for label, original in expected.items():
            actual = found[original["id"]]
            save(self.records / ("final_live_" + label + ".json"), actual)
            if live_mission_structure(actual) != live_mission_structure(original):
                raise ValueError("Live mission identity/text/goal structure changed: " + label)
            if not all(g["status"] == "Proved" for g in actual.get("goals", [])):
                raise ValueError("Live mission goal has not yet resolved to Proved: " + label)
            old_path = self.baseline / (label + "_live_milestones.json")
            if not old_path.exists(): raise ValueError("Missing live milestone baseline: " + label)
            old = load(old_path)
            collected, offset = [], 0
            while True:
                page = c.get("/missions/" + actual["id"] + "/milestones?" + urllib.parse.urlencode({"limit":100,"offset":offset}))
                save(self.records / ("final_live_milestones_" + label + "_" + str(offset) + ".json"), page)
                rows = page if isinstance(page, list) else page["milestones"]
                collected.extend(rows)
                offset += len(rows)
                total = None if isinstance(page,list) else page.get("total",page.get("pagination",{}).get("total"))
                if not rows or total is None or offset >= total: break
            combined = {"mission_id":actual["id"],"milestones":collected}
            save(self.records / ("final_live_milestones_" + label + ".json"), combined)
            if live_milestone_structure(combined) != live_milestone_structure(old):
                raise ValueError("Live milestone structure changed: " + label)
            if not all(r.get("completed") is True and r.get("theorem",{}).get("status") == "Proved" for r in collected):
                raise ValueError("Live milestones have not yet resolved to completed/Proved: " + label)
            checks.append({"label":label,"mission_id":actual["id"],"status":actual.get("status"),
                           "goals":len(actual.get("goals", [])),"all_goals_proved":True,
                           "milestones":len(collected),"all_milestones_completed_and_proved":True,
                           "static_goal_and_milestone_structure_unchanged":True})
        return {"checked":True,"missions":checks,"catalog_route":"/missions?limit=100&offset=..."}

    def readback(self):
        c, checked = client(), []
        for row in self.manifest["definitions"]:
            s,p = self.state(row,"definition")
            self.exact_readback(c,row,s,p,"definition")
        for row in self.manifest["theorems"]:
            # Reuses actual ACCEPTED submission and proof-byte gates; never POSTs
            # because a missing prior ID is refused here.
            s,p = self.state(row,"theorem")
            if not s.get("submission_id"): raise ValueError("No accepted proof receipt: "+row["key"])
            checked.append(self.proof(row))
        for label,ident in MISSIONS.items():
            actual = c.get("/mission-proposals/"+ident)
            old = load(self.baseline_file(label))
            if mission_structure(actual)!=mission_structure(old): raise ValueError("Mission structure changed: "+label)
            milestones = c.get("/mission-proposals/"+ident+"/milestones")
            before = load(self.baseline_file(label, milestones=True))
            if milestone_structure(milestones)!=milestone_structure(before): raise ValueError("Milestones changed: "+label)
            save(self.records / ("final_mission_"+label+".json"),actual)
            save(self.records / ("final_milestones_"+label+".json"),milestones)
        live_checks = self.live_readback(c)
        roots = [r for r in checked if r["id"] in set(TARGET_IDS.values())]
        if len(roots)!=9: raise ValueError("Not all nine roots checked")
        receipt = {"status":"ALL_NINE_EXISTING_TARGETS_PROVED", "checked_at":now(),
                   "manifest_sha256":sha(self.manifest_path.read_bytes()),"gate_sha256":sha(self.gate_path.read_bytes()),
                   "definitions":len(self.manifest["definitions"]),"proved_theorems":len(checked),
                   "target_proofs":roots,"all_proofs":checked,"both_mission_structures_unchanged":True,
                   "nine_statement_bytes_unchanged":True,"mission_writes":0,"human_confirm_or_submit_executed":False,
                   "live_mission_readback":live_checks}
        exclusive_json(self.records / ("FINAL_READBACK_"+self.current_run+".json"),receipt)
        print("FINAL READBACK: 9/9 EXISTING TARGETS PROVED; BOTH MISSION STRUCTURES UNCHANGED",flush=True)
        return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command",required=True)
    prep = sub.add_parser("prepare")
    prep.add_argument("--definitions",required=True)
    prep.add_argument("--proofs",required=True)
    prep.add_argument("--metadata")
    prep.add_argument("--output",required=True)
    base = sub.add_parser("baseline")
    base.add_argument("--output",required=True)
    check = sub.add_parser("check")
    check.add_argument("--manifest",required=True)
    for command in ("publish","readback"):
        p = sub.add_parser(command)
        p.add_argument("--manifest",required=True)
        p.add_argument("--gate",required=True)
        p.add_argument("--baseline",required=True)
        p.add_argument("--records",required=True)
        p.add_argument("--workers",type=int,default=4)
        p.add_argument("--poll-seconds",type=float,default=5)
        p.add_argument("--timeout",type=int,default=3600)
    args = parser.parse_args()
    if args.command=="prepare": return prepare(args)
    if args.command=="baseline": return baseline(args)
    if args.command=="check":
        tasks = validate_manifest(load(args.manifest))
        print("OFFLINE MANIFEST CHECK PASSED",len(tasks),"tasks",sha(Path(args.manifest).read_bytes()))
        return
    transport = Transport(args.manifest,args.gate,args.baseline,args.records,args.poll_seconds,args.timeout)
    if args.command=="publish": transport.run(args.workers)
    else:
        with transport.publisher_lock():
            transport.readback()


if __name__=="__main__":
    main()
