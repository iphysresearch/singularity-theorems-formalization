#!/usr/bin/env python3
"""Prepare exact Git tree payloads for the GitHub connector fallback.

No credentials, networking or GitHub mutations. Read from the committed release
snapshot only; normal text trees are batched and large blobs read in chunks.
The caller must persist remote object IDs and compare blob/tree hashes before
moving any branch. This is distinct from a successful Git push receipt.
"""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "release/publish_20261211"
REPO = BASE / "repository"
DEST = BASE / "github_transport"
MAX_BATCH = 500_000


def git(*args):
    return subprocess.check_output(["git", *args], cwd=REPO)


def prepare():
    assert not DEST.exists(), "Preserve existing transport plans and state"
    assert not git("status", "--porcelain").strip(), "Release snapshot must be clean"
    DEST.mkdir()
    commit = git("rev-parse", "HEAD").decode().strip()
    tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    rows = []
    for row in git("ls-tree", "-rz", "HEAD").decode().split("\0"):
        if not row:
            continue
        meta, path = row.split("\t", 1)
        mode, kind, sha = meta.split()
        assert kind == "blob", "Unexpected submodule or tree"
        data = git("cat-file", "blob", sha)
        actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        assert actual == sha
        text = data.decode("utf-8")
        rows.append({"path": path, "mode": mode, "type": kind, "sha": sha, "bytes": len(data), "text": text})
    batches, batch, size, large = [], [], 0, []
    for row in rows:
        if row["bytes"] > MAX_BATCH:
            large.append({k: v for k, v in row.items() if k != "text"})
            continue
        if batch and size + row["bytes"] > MAX_BATCH:
            batches.append(batch)
            batch, size = [], 0
        batch.append({"path": row["path"], "mode": row["mode"], "type": "blob", "content": row["text"]})
        size += row["bytes"]
    if batch:
        batches.append(batch)
    for i, entries in enumerate(batches):
        (DEST / f"tree_{i:04}.json").write_text(json.dumps(entries, ensure_ascii=False) + "\n")
    plan = {"repository": "iphysresearch/singularity-theorems-formalization", "sourceCommit": commit,
            "expectedTreeSha": tree, "fileCount": len(rows), "treeBatches": len(batches), "largeBlobs": large,
            "note": "Prepared local payloads only. All write authorization and remote readback remain required."}
    (DEST / "PLAN.json").write_text(json.dumps(plan, indent=2) + "\n")
    print(json.dumps({k: v for k, v in plan.items() if k != "largeBlobs"}, indent=2))
    print("large_blob_count", len(large))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("prepare", "tree", "blob-chunk"))
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--length", type=int, default=100_000)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare()
    elif args.action == "tree":
        print((DEST / f"tree_{args.index:04}.json").read_text(), end="")
    else:
        plan = json.loads((DEST / "PLAN.json").read_text())
        row = plan["largeBlobs"][args.index]
        text = git("cat-file", "blob", row["sha"]).decode("utf-8")
        print(json.dumps({"content": text[args.offset:args.offset + args.length], "characters": len(text),
                          "sha": row["sha"], "path": row["path"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
