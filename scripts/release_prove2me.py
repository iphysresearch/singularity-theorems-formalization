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
from pathlib import Path

BASE = "https://prove2.me/api/v1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOT = Path(__file__).resolve().parents[1]
DRAFTS = ROOT / "notes/SG_RELEASE_DRAFT_20261210"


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
                return response.status, json.load(response)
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
        ("cinf-focusing", "Smooth Lorentzian Geometry and Focusing", "CINF_PUBLIC_DESCRIPTION.md"),
        ("c2-causal-geometry", "$C^2$ Actual Causal Geometry and Hawking–Penrose Interfaces", "C2_PUBLIC_DESCRIPTION.md"),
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["preflight", "create-proposals"])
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
    else:
        proposals(client, args.records)


if __name__ == "__main__":
    main()
