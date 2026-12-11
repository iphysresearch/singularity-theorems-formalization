#!/usr/bin/env python3
"""Resume-safe release transport. Credentials stay outside every release archive.

Only the fixed HTTPS Prove2Me API origin receives credentials. Non-GET requests
are never retried automatically. A pending write without a receipt must be
reconciled by readback before another write is allowed.
"""
import argparse
import hashlib
import json
import time
import urllib.error
import urllib.request
import urllib.parse
import uuid
from pathlib import Path

BASE = "https://prove2.me/api/v1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOT = Path(__file__).resolve().parents[1]
DRAFTS = ROOT / "notes/SG_RELEASE_DRAFT_20261210"


def source_citation(url, declaration, source_commit, publication_commit):
    """Human-readable provenance; never put parser byte-offset dumps in metadata."""
    parsed = urllib.parse.urlparse(url)
    parts = parsed.path.split("/")
    assert parsed.netloc == "github.com" and parts[1:4] == ["iphysresearch", "singularity-theorems-formalization", "blob"]
    path = "/".join(parts[5:])
    lines = parsed.fragment.removeprefix("L").replace("-L", "–")
    return (f"He Wang, Singularity Theorems Formalization, frozen development commit {source_commit}; "
            f"{path}, {declaration}, lines {lines}. Publication snapshot {publication_commit}; "
            f"intended source link {url}. GitHub mirror push is pending authentication. "
            "The exact Lean statement and proof are supplied to Prove2Me.")


def save(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(path)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


class Client:
    def __init__(self, credentials):
        self.credentials = credentials
        self.opener = urllib.request.build_opener(NoRedirect)
        self.token = None
        self.expiry = 0

    def refresh(self):
        key = json.loads(self.credentials.read_text())["api_key"]
        status, row = self.request("POST", "/agent/refresh", {"api_key": key}, auth=False)
        if status != 200:
            raise RuntimeError(f"Prove2Me authentication failed: HTTP {status}")
        self.token = row["access_token"]
        self.expiry = time.time() + 3300
        if row.get("version") != "0.14.5":
            raise RuntimeError("Platform version changed; refresh public documentation before any write")

    def request(self, method, path, body=None, mime="application/json", auth=True):
        assert path.startswith("/") and not path.startswith("//")
        if auth and (not self.token or time.time() >= self.expiry):
            self.refresh()
        headers = {"Accept": "application/json", "User-Agent": "SingularityTheoremsFormalization/0.1.0"}
        if auth:
            headers["Authorization"] = "Bearer " + self.token
        if body is not None:
            headers["Content-Type"] = mime
        data = body if isinstance(body, bytes) else (None if body is None else json.dumps(body, ensure_ascii=False).encode())
        req = urllib.request.Request(BASE + path, data=data, method=method, headers=headers)
        try:
            with self.opener.open(req, timeout=50) as response:
                raw = response.read().decode()
                try:
                    row = json.loads(raw)
                except ValueError:
                    row = {"text": raw}
                return response.status, row
        except urllib.error.HTTPError as error:
            try:
                row = json.load(error)
            except ValueError:
                row = {"message": "non-JSON HTTP response"}
            return error.code, row

    def get(self, path):
        status, row = self.request("GET", path)
        if status != 200:
            raise RuntimeError(f"GET {path}: HTTP {status}")
        return row


def proposals(client, records):
    envs = client.get("/environments")["environments"]
    assert any(e["mathlib_rev"] == REV and e["toolchain"] == "leanprover/lean4:v4.33.1" for e in envs)
    fields = client.get("/fields")["fields"]
    field_ids = [f["id"] for f in fields if f["slug"] in ("mathematical-physics", "differential-geometry")]
    assert len(field_ids) == 2
    existing = []
    offset = 0
    while True:
        page = client.get(f"/mission-proposals?limit=100&offset={offset}")
        existing.extend(page["proposals"])
        offset += len(page["proposals"])
        if not page["proposals"] or offset >= page["total"]:
            break
    for slug, name, filename in (
        ("cinf-focusing", "Singularity Theorems I: C∞ Lorentzian Geometry and Focusing", "CINF_PUBLIC_DESCRIPTION.md"),
        ("c2-causal-geometry", "Singularity Theorems II: C² Causal Geometry and Hawking–Penrose Interfaces", "C2_PUBLIC_DESCRIPTION.md"),
    ):
        state_path = records / (slug + ".json")
        state = json.loads(state_path.read_text()) if state_path.exists() else {}
        hits = [p for p in existing if p["name"] == name]
        assert len(hits) <= 1, "Ambiguous existing proposals; manual readback required"
        payload = {"name": name, "description": (DRAFTS / filename).read_text(), "mission_type": "Textbook",
                   "field_ids": field_ids, "env": REV, "visibility": "public"}
        if state.get("id"):
            row = client.get("/mission-proposals/" + state["id"])
        elif hits:
            row = client.get("/mission-proposals/" + hits[0]["id"])
        else:
            assert state.get("phase") != "write-pending", "Uncertain prior write; reconcile by listing before retry"
            state = {"phase": "write-pending", "name": name, "payload_sha256": hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()}
            save(state_path, state)
            status, row = client.request("POST", "/mission-proposals", payload)
            if status not in (200, 201):
                state.update(phase="write-failed", http_status=status, response=row)
                save(state_path, state)
                raise RuntimeError(f"Create proposal HTTP {status}: {row}")
            state.update(id=row["id"], phase="created")
            save(state_path, state)
            row = client.get("/mission-proposals/" + row["id"])
        assert row["name"] == name
        assert row["description"] == payload["description"], "Remote description differs; do not overwrite automatically"
        state.update(id=row["id"], phase="readback-passed", name=name, status=row["status"],
                     visibility=row.get("visibility"), env=row.get("env"),
                     url="https://prove2.me/mission-proposals/" + row["id"],
                     item_count=len(row.get("items", [])), public_launch_completed=False)
        save(state_path, state)
        print(json.dumps(state, ensure_ascii=False), flush=True)


def wait_job(client, path, active, success, state, state_path, result_key):
    deadline = time.time() + 900
    previous = None
    while time.time() < deadline:
        row = client.get(path)
        if isinstance(row.get("job"), dict):
            row = row["job"]
        status = row.get("status")
        if status != previous:
            print(state["name"], result_key, status, flush=True)
            previous = status
        state[result_key] = row
        save(state_path, state)
        if status == success:
            return row
        if status not in active:
            raise RuntimeError(f"{state['name']}: terminal {status}; inspect {state_path}")
        time.sleep(5)
    raise RuntimeError(f"Job still active; resume by recorded id in {state_path}")


def upload_first_batch(client, records, batch_path=None, accepted_path=None, result_name="first_batch_result.json"):
    batch_path = batch_path or ROOT / "release/publish_20261211/staged/FIRST_BATCH.json"
    batch = json.loads(batch_path.read_text())
    accepted_path = accepted_path or ROOT / "logs/release_first_batch_20261211_r1.receipt.json"
    accepted = json.loads(accepted_path.read_text())
    if "second_batch_sha256" in accepted:
        assert accepted["status"] == "local-transplant-validation-passed"
        assert hashlib.sha256(batch_path.read_bytes()).hexdigest() == accepted["second_batch_sha256"]
        batch["source_publication_commit"] = batch["intended_source_publication_commit"]
        batch["source_publication_pending"] = True
    audits = {r["theorem_name"]: r for r in accepted["checks"]}
    # The API accepts a source citation as well as a URL, and source is editable.
    # A pending GitHub mirror must be explicit; it never weakens proof checks.
    sources = json.loads((DRAFTS / "PRODUCTION_SOURCES.json").read_text())
    hashes = {r["path"]: r["sha256"] for r in sources["files"]}
    for node in batch["nodes"]:
        url = node["problem"]["source"]
        assert "SOURCE_COMMIT_PENDING" not in url
        parsed = urllib.parse.urlparse(url)
        parts = parsed.path.split("/")
        assert parsed.netloc == "github.com" and parts[1:4] == ["iphysresearch", "singularity-theorems-formalization", "blob"]
        source_path = "/".join(parts[5:])
        raw_url = "https://raw.githubusercontent.com/iphysresearch/singularity-theorems-formalization/" + "/".join(parts[4:])
        if batch.get("source_publication_pending"):
            exported = ROOT / "release/publish_20261211/repository" / source_path
            assert hashlib.sha256(exported.read_bytes()).hexdigest() == hashes[source_path]
            assert hashlib.sha256((ROOT / source_path).read_bytes()).hexdigest() == hashes[source_path]
            problem = node["problem"]
            problem["source"] = source_citation(url, problem["theorem_name"], sources["sourceCommit"], batch["source_publication_commit"])
        else:
            with urllib.request.urlopen(raw_url, timeout=30) as response:
                assert hashlib.sha256(response.read()).hexdigest() == hashes[source_path], "Public source bytes differ"
        audit = audits[node["problem"]["theorem_name"]]
        type_matches = audit.get("original_type_equals_staged_type") or all(m["type_equals_original"] for m in audit["modes"].values())
        assert type_matches and audit["solution_sorry_free"] and not audit["own_target_import"]
        assert hashlib.sha256(node["solution"].encode()).hexdigest() == audit["solution_sha256"]
    results = []
    for node in batch["nodes"]:
        problem = node["problem"]
        name = problem["theorem_name"]
        state_path = records / (name.replace(".", "_") + ".json")
        state = json.loads(state_path.read_text()) if state_path.exists() else {"name": name}
        if not state.get("theorem_id") and not state.get("job_id"):
            query = urllib.parse.urlencode({"theorem_name": name, "env": REV})
            hits = client.get("/theorems?" + query)["theorems"]
            exact = [r for r in hits if r["theorem_name"] == name]
            assert len(exact) <= 1
            if exact:
                state["theorem_id"] = exact[0].get("theorem_id") or exact[0]["id"]
                row = client.get("/theorems/" + state["theorem_id"])
                assert all((row.get(k) or "").strip() == problem[k].strip() for k in ("preamble", "formal_statement")), "Existing name has a different statement"
                save(state_path, state)
            else:
                assert not state.get("publish_write_pending"), "Uncertain previous publication; reconcile publish jobs before retry"
                state["publish_write_pending"] = True
                save(state_path, state)
                status, row = client.request("POST", "/submit-problem", {"problems": [problem], "env": REV})
                if status not in (200, 201, 202) or row.get("errors"):
                    state.update(publish_response=row, publish_http_status=status, publish_write_pending=False)
                    save(state_path, state)
                    raise RuntimeError(f"Publish rejected for {name}: HTTP {status}; inspect receipt")
                state.update(job_id=row["jobs"][0]["job_id"], publish_write_pending=False)
                save(state_path, state)
        if not state.get("theorem_id"):
            row = wait_job(client, "/publish-jobs/" + state["job_id"],
                           {"PENDING", "QUEUED", "COMPILING", "PROCESSING", "RUNNING"}, "PUBLISHED",
                           state, state_path, "publish_job")
            state["theorem_id"] = row["theorem_id"]
            save(state_path, state)
        if not state.get("submission_id"):
            assert not state.get("proof_write_pending"), "Uncertain previous verification; reconcile submissions before retry"
            boundary = "----SGRelease" + uuid.uuid4().hex
            parts = []
            for field, value in (("theorem_id", state["theorem_id"]), ("proof_type", "prove"),
                                 ("explanation", "Mechanically transplanted from the frozen Lean source snapshot. Original and staged Lean types are byte-identical. " + problem["natural_language_statement"])):
                parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="{field}"\r\n\r\n{value}\r\n').encode())
            parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="solution.lean"\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n').encode() + node["solution"].encode() + b"\r\n")
            parts.append(f"--{boundary}--\r\n".encode())
            state["proof_write_pending"] = True
            save(state_path, state)
            status, row = client.request("POST", "/verify", b"".join(parts), "multipart/form-data; boundary=" + boundary)
            if status not in (200, 201, 202):
                state.update(proof_response=row, proof_http_status=status, proof_write_pending=False)
                save(state_path, state)
                raise RuntimeError(f"Proof rejected for {name}: HTTP {status}; inspect receipt")
            state.update(submission_id=row.get("submission_id") or row["id"], proof_write_pending=False,
                         solution_sha256=hashlib.sha256(node["solution"].encode()).hexdigest())
            save(state_path, state)
        row = wait_job(client, "/verify?" + urllib.parse.urlencode({"submission_id": state["submission_id"]}),
                       {"PENDING", "QUEUED", "COMPILING", "PROCESSING", "RUNNING", "VERIFYING"}, "ACCEPTED",
                       state, state_path, "verification")
        readback = client.get("/theorems/" + state["theorem_id"])
        assert readback["status"] == "Proved" and readback["visibility"] == "public"
        assert readback["mathlib_rev"] == REV
        assert all((readback.get(k) or "").strip() == problem[k].strip() for k in ("preamble", "formal_statement"))
        state.update(readback="Proved", url="https://prove2.me/theorems/" + state["theorem_id"])
        save(state_path, state)
        results.append(state)
        print(name, state["url"], "Proved", flush=True)
    save(records / result_name, {"sourceCommit": batch["source_publication_commit"], "nodes": results})


def upload_second_batch(client, records):
    directory = ROOT / "release/publish_20261211/staged_second"
    batch_path = directory / "SECOND_BATCH.json"
    receipt_path = directory / "VALIDATION_RECEIPT.json"
    receipt = json.loads(receipt_path.read_text())
    assert receipt["status"] == "local-transplant-validation-passed"
    assert receipt["second_batch_sha256"] == hashlib.sha256(batch_path.read_bytes()).hexdigest()
    integrity = json.loads((ROOT / "logs/release_second_batch_20261211_r2.integrity.json").read_text())
    assert integrity["pass"] and integrity["validation_receipt_sha256"] == hashlib.sha256(receipt_path.read_bytes()).hexdigest()
    batch = json.loads(batch_path.read_text())
    for definition in batch["definitions"]:
        body = dict(definition)
        body["source"] = source_citation(body["source"], "SingularityLab.Scalar.expansion", batch["source_development_commit"], batch["intended_source_publication_commit"])
        name = body["definition_name"]
        path = records / ("definition_" + name + ".json")
        state = json.loads(path.read_text()) if path.exists() else {"name": name}
        if not state.get("definition_id") and not state.get("job_id"):
            hits = client.get("/definitions?" + urllib.parse.urlencode({"q": name, "env": REV, "limit": 200}))["definitions"]
            exact = [r for r in hits if r["definition_name"] == name]
            assert len(exact) <= 1
            if exact:
                state["definition_id"] = exact[0].get("definition_id") or exact[0]["id"]
                save(path, state)
            else:
                assert not state.get("write_pending"), "Uncertain prior definition write; reconcile jobs first"
                state["write_pending"] = True
                save(path, state)
                status, row = client.request("POST", "/submit-definition", body)
                if status not in (200, 201, 202):
                    state.update(write_pending=False, response=row, http_status=status)
                    save(path, state)
                    raise RuntimeError(f"Definition rejected HTTP {status}")
                state.update(job_id=row["job_id"], write_pending=False)
                save(path, state)
        if not state.get("definition_id"):
            row = wait_job(client, "/publish-jobs/" + state["job_id"], {"PENDING", "QUEUED", "COMPILING", "PROCESSING", "RUNNING"}, "PUBLISHED", state, path, "publish_job")
            state["definition_id"] = row.get("definition_id") or row["theorem_id"]
            save(path, state)
        actual = client.get("/definitions/" + state["definition_id"])
        assert actual["definition"].strip() == body["definition"].strip()
        assert actual["definition_name"] == name and actual["visibility"] == "public" and actual["mathlib_rev"] == REV
        state.update(readback="public", url="https://prove2.me/definitions/" + state["definition_id"], definition_sha256=hashlib.sha256(body["definition"].encode()).hexdigest())
        save(path, state)
        print(name, state["url"], "public definition", flush=True)
    upload_first_batch(client, records, batch_path, receipt_path, "second_batch_result.json")


def stage_first_batch(client, records):
    """Store mutable proposal items; does not publish or claim proof acceptance."""
    batch = json.loads((ROOT / "release/publish_20261211/staged/FIRST_BATCH.json").read_text())
    state_path = records / "cinf-focusing.json"
    state = json.loads(state_path.read_text())
    path = "/mission-proposals/" + state["id"]
    page = client.get(path)
    assert page["status"] == "Draft"
    by_name = {r.get("theorem_name"): r for r in page.get("items", []) if r["kind"] == "theorem"}
    ids = []
    for node in batch["nodes"]:
        problem = node["problem"]
        name = problem["theorem_name"]
        if name in by_name:
            item = by_name[name]
            assert all((item.get(k) or "").strip() == problem[k].strip() for k in ("preamble", "formal_statement"))
        else:
            key = records / (name.replace(".", "_") + ".draft.json")
            old = json.loads(key.read_text()) if key.exists() else {}
            assert not old.get("write_pending"), "Uncertain proposal item write; reconcile proposal details first"
            save(key, {"name": name, "write_pending": True})
            status, item = client.request("POST", path + "/items", {"kind": "theorem", **problem})
            if status not in (200, 201):
                save(key, {"name": name, "write_pending": False, "status": status, "response": item})
                raise RuntimeError(f"Draft item rejected: HTTP {status}")
            if isinstance(item.get("item"), dict):
                item = item["item"]
            save(key, {"name": name, "write_pending": False, "id": item["id"], "proposal_id": state["id"], "status": "draft-text-only"})
        ids.append(item["id"])
    status, row = client.request("PATCH", path, {"item_order": ids, "goal_item_ids": [ids[1], ids[2]]})
    assert status == 200, f"Proposal metadata update HTTP {status}"
    page = client.get(path)
    assert page["status"] == "Draft" and len(page["items"]) == 3
    assert page["item_order"] == ids
    for node in batch["nodes"]:
        actual = next(r for r in page["items"] if r.get("theorem_name") == node["problem"]["theorem_name"])
        assert all((actual.get(k) or "").strip() == node["problem"][k].strip() for k in ("preamble", "formal_statement", "source"))
    state.update(item_count=3, item_order=ids, goal_item_ids=page["goal_item_ids"],
                 item_status="draft-text-only; locally-validated; server-proof-verification-pending")
    save(state_path, state)
    print(json.dumps(state, ensure_ascii=False), flush=True)


def attach_first_batch(client, records):
    """Replace the three draft texts by references to their accepted public proofs."""
    result = json.loads((records / "first_batch_result.json").read_text())
    assert len(result["nodes"]) == 3 and all(n["readback"] == "Proved" for n in result["nodes"])
    state_path = records / "cinf-focusing.json"
    state = json.loads(state_path.read_text())
    path = "/mission-proposals/" + state["id"]
    page = client.get(path)
    assert page["status"] == "Draft"
    names = {n["name"] for n in result["nodes"]}
    drafts = [r for r in page["items"] if r["kind"] == "theorem" and r.get("theorem_name") in names]
    if drafts:
        status, _ = client.request("PATCH", path, {"goal_item_ids": []})
        assert status == 200
        for draft in drafts:
            status, row = client.request("DELETE", path + "/items/" + draft["id"])
            assert status in (200, 204), f"Draft deletion HTTP {status}"
        page = client.get(path)
    refs = {r["theorem_id"]: r["id"] for r in page["items"] if r["kind"] == "reference"}
    ids = []
    for node in result["nodes"]:
        tid = node["theorem_id"]
        theorem = client.get("/theorems/" + tid)
        assert theorem["status"] == "Proved" and theorem["visibility"] == "public"
        if tid not in refs:
            key = records / (node["name"].replace(".", "_") + ".reference.json")
            old = json.loads(key.read_text()) if key.exists() else {}
            assert not old.get("write_pending"), "Uncertain reference write; reconcile proposal before retry"
            save(key, {"theorem_id": tid, "write_pending": True})
            status, row = client.request("POST", path + "/items", {"kind": "reference", "theorem_id": tid})
            assert status in (200, 201), f"Reference insertion HTTP {status}"
            if isinstance(row.get("item"), dict):
                row = row["item"]
            refs[tid] = row["id"]
            save(key, {"theorem_id": tid, "id": row["id"], "write_pending": False})
        ids.append(refs[tid])
    status, _ = client.request("PATCH", path, {"item_order": ids, "goal_item_ids": ids[1:]})
    assert status == 200
    milestones = client.get(path + "/milestones")
    if isinstance(milestones, dict):
        milestones = milestones["milestones"]
    if not any(m.get("item_id") == ids[0] for m in milestones):
        status, row = client.request("POST", path + "/milestones", {
            "item_id": ids[0], "milestone_title": "Finite-budget derivative bootstrap",
            "milestone_description": "Under the exact derivative regularity, initial contraction and finite comparison-budget hypotheses, positivity of the amplitude on the prescribed subinterval forces strict negativity of its derivative."})
        assert status in (200, 201), f"Milestone insertion HTTP {status}"
    page = client.get(path)
    assert page["status"] == "Draft" and len(page["items"]) == 3 and all(r["kind"] == "reference" for r in page["items"])
    state.update(item_count=3, item_order=ids, goal_item_ids=page["goal_item_ids"],
                 item_status="three public Proved theorem references; complete Project transfer and public launch pending")
    save(state_path, state)
    print(json.dumps(state, ensure_ascii=False), flush=True)


def attach_shared_c2(client, records):
    """Attach shared proved foundations without turning them into C2 headline goals."""
    result = json.loads((records / "first_batch_result.json").read_text())
    state_path = records / "c2-causal-geometry.json"
    state = json.loads(state_path.read_text())
    path = "/mission-proposals/" + state["id"]
    page = client.get(path)
    assert page["status"] == "Draft"
    plan = json.loads((DRAFTS / "C2_PLATFORM_TRANSFER_PLAN.json").read_text())
    reachable = {r["name"] if isinstance(r, dict) else r for r in plan["reachableDeclarations"]}
    if not any(n["name"] in reachable for n in result["nodes"]):
        state.update(item_count=len(page["items"]), goal_item_ids=page["goal_item_ids"],
                     item_status="C2 causal-core/endpoint transplant pending; no scalar-node substitution for headline dependencies")
        save(state_path, state)
        print(json.dumps(state, ensure_ascii=False), flush=True)
        return
    assert all(n["name"] in reachable for n in result["nodes"]), "Replan shared references from actual declaration reachability"
    modules = {r["module"] for r in json.loads((DRAFTS / "C2_DEPENDENCIES.json").read_text())["projectModules"]}
    assert {"SingularityLab.Scalar.BudgetFocusing", "SingularityLab.Scalar.ClassicalLimit"} <= modules
    refs = {r["theorem_id"]: r["id"] for r in page["items"] if r["kind"] == "reference"}
    ids = []
    for node in result["nodes"]:
        tid = node["theorem_id"]
        row = client.get("/theorems/" + tid)
        assert row["status"] == "Proved" and row["visibility"] == "public"
        if tid not in refs:
            key = records / ("c2_shared_" + node["name"].replace(".", "_") + ".json")
            old = json.loads(key.read_text()) if key.exists() else {}
            assert not old.get("write_pending"), "Uncertain C2 reference write; reconcile proposal first"
            save(key, {"theorem_id": tid, "write_pending": True})
            status, item = client.request("POST", path + "/items", {"kind": "reference", "theorem_id": tid})
            assert status in (200, 201)
            if isinstance(item.get("item"), dict):
                item = item["item"]
            refs[tid] = item["id"]
            save(key, {"theorem_id": tid, "id": item["id"], "write_pending": False})
        ids.append(refs[tid])
    page = client.get(path)
    assert len(page["items"]) == 3, "Unexpected items; preserve user edits and reconcile explicitly"
    # No analytic scalar theorem is mislabeled as the C2 global headline goal.
    status, _ = client.request("PATCH", path, {"item_order": ids, "goal_item_ids": []})
    assert status == 200
    page = client.get(path)
    assert page["goal_item_ids"] == [] and all(r["kind"] == "reference" for r in page["items"])
    state.update(item_count=3, item_order=ids, goal_item_ids=[],
                 item_status="shared public Proved analytic foundations only; C2 causal-core/endpoint transplant pending")
    save(state_path, state)
    print(json.dumps(state, ensure_ascii=False), flush=True)


def attach_second_batch(client, records):
    first = json.loads((records / "first_batch_result.json").read_text())
    second = json.loads((records / "second_batch_result.json").read_text())
    definition = json.loads((records / "definition_SingularityLab_Scalar_ThetaExpansion.json").read_text())
    assert definition["readback"] == "public" and all(n["readback"] == "Proved" for n in second["nodes"])
    state_path = records / "cinf-focusing.json"
    state = json.loads(state_path.read_text())
    path = "/mission-proposals/" + state["id"]
    page = client.get(path)
    assert page["status"] == "Draft"
    refs = {r["theorem_id"]: r["id"] for r in page["items"] if r["kind"] == "reference"}
    public_ids = [definition["definition_id"]] + [n["theorem_id"] for n in first["nodes"] + second["nodes"]]
    ids = []
    for public_id in public_ids:
        if public_id not in refs:
            receipt = records / ("reference_" + public_id + ".json")
            previous = json.loads(receipt.read_text()) if receipt.exists() else {}
            assert not previous.get("write_pending"), "Uncertain reference insertion; reconcile by readback"
            save(receipt, {"theorem_id": public_id, "write_pending": True})
            status, item = client.request("POST", path + "/items", {"kind": "reference", "theorem_id": public_id})
            assert status in (200, 201)
            if isinstance(item.get("item"), dict):
                item = item["item"]
            refs[public_id] = item["id"]
            save(receipt, {"theorem_id": public_id, "id": item["id"], "write_pending": False})
        ids.append(refs[public_id])
    page = client.get(path)
    assert len(page["items"]) == 7, "Unexpected items; preserve user edits and reconcile"
    status, _ = client.request("PATCH", path, {"item_order": ids, "goal_item_ids": ids[2:]})
    assert status == 200
    page = client.get(path)
    assert page["status"] == "Draft" and page["item_order"] == ids and len(page["goal_item_ids"]) == 5
    state.update(item_count=7, item_order=ids, goal_item_ids=page["goal_item_ids"],
                 item_status="one public definition and six public Proved theorem references; complete Project transfer and public launch pending")
    save(state_path, state)
    print(json.dumps(state, ensure_ascii=False), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["preflight", "create-proposals", "stage-first-batch", "upload-first-batch", "attach-first-batch", "attach-shared-c2", "upload-second-batch", "attach-second-batch"])
    parser.add_argument("--credentials", type=Path, required=True)
    parser.add_argument("--records", type=Path, default=ROOT / "release/publish_20261211/remote")
    args = parser.parse_args()
    args.records.mkdir(parents=True, exist_ok=True)
    client = Client(args.credentials)
    if args.action == "preflight":
        account = client.get("/me")
        result = {"account": {k: account.get(k) for k in ("user_id", "username", "licensing")},
                  "environments": client.get("/environments")}
        save(args.records / "preflight.json", result)
        print(json.dumps(result, ensure_ascii=False))
    elif args.action == "create-proposals":
        proposals(client, args.records)
    elif args.action == "stage-first-batch":
        stage_first_batch(client, args.records)
    elif args.action == "attach-first-batch":
        attach_first_batch(client, args.records)
    elif args.action == "attach-shared-c2":
        attach_shared_c2(client, args.records)
    elif args.action == "upload-second-batch":
        upload_second_batch(client, args.records)
    elif args.action == "attach-second-batch":
        attach_second_batch(client, args.records)
    else:
        upload_first_batch(client, args.records)


if __name__ == "__main__":
    main()
