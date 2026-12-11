#!/usr/bin/env python3
"""Export an allowlisted source snapshot without development caches or credentials.

Production/audit sources and existing tooling are read from the frozen Git HEAD.
Release metadata is copied explicitly from reviewed working-tree files. The
development checkout, unknown untracked work and its Git history are untouched.
"""
import hashlib
import io
import json
import shutil
import subprocess
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "release/publish_20261211"
DEST = BASE / "repository"
SLUG = "singularity-theorems-formalization"


def main():
    assert not DEST.exists(), "Do not overwrite a previously materialized release"
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    selected = [p for p in tracked if p and (
        p.startswith("SingularityLab/") and p.endswith(".lean") or
        p.startswith("audit/") and p.endswith((".lean", ".txt")) or
        p.startswith("scripts/") and p.endswith((".py", ".sh")) or
        p.startswith("notes/") and p.endswith((".md", ".txt", ".json", ".sha256", ".csv")) or
        p in ("SingularityLab.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"))]
    DEST.mkdir()
    archive = subprocess.check_output(["git", "archive", commit, "--", *selected], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as stream:
        for member in stream.getmembers():
            assert not Path(member.name).is_absolute() and ".." not in Path(member.name).parts
        stream.extractall(DEST)
    for name in ("LICENSE", "LICENSES/CC-BY-4.0.txt", "LICENSING.md", "NOTICE", "CITATION.cff", ".zenodo.json",
                 "scripts/release_manifest.py", "scripts/release_prove2me.py", "scripts/release_export.py"):
        target = DEST / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    draft = "notes/SG_RELEASE_DRAFT_20261210"
    shutil.copytree(ROOT / draft, DEST / draft)
    evidence = DEST / "verification"
    evidence.mkdir()
    for rel in (
        "logs/release_entrycheck_20261211_r1.receipt.json",
        "logs/release_oracles_20261211_r2.receipt.json",
        "logs/tidal_extended_final_acceptance_matrix_20261126.json",
        "logs/tidal_extended_goal_conjunction_acceptance_20261126.json",
        "logs/tidal_extended_final_20261126_r1/FINAL_VERDICT.txt",
        "logs/tidal_extended_final_20261126_r1/STEP_MANIFEST.tsv",
        "logs/tidal_extended_final_20261126_r1/EXIT_CODES.txt",
        "logs/tidal_extended_final_20261126_r1.integrity.json",
    ):
        path = ROOT / rel
        if path.is_file():
            target = evidence / rel.removeprefix("logs/")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
    shutil.copytree(BASE / "receipts", evidence / "release_receipts")
    (DEST / ".gitignore").write_text("/.lake/\n/scratch/\n/release/\n/credentials.json\n*.olean\n*.ilean\n*.pyc\n__pycache__/\n.env\n")
    (DEST / "SOURCE_BASELINE.md").write_text(
        f"# Source provenance\n\nFrozen development source commit: `{commit}`.\n\n"
        "This publication uses a new Git history and preserves all 820 production Lean modules byte-for-byte. "
        "PRODUCTION_SOURCES.json and DECLARATIONS.jsonl bind the baseline to exact source hashes and Lean types. "
        "Historical receipts refer to their original development commit; they are provenance, not a new clean-archive receipt.\n\n"
        "Included: production source, tracked audit fixtures and scripts, tracked mathematical notes, release manifests and selected verification receipts. "
        "Excluded: build caches, credentials, downloaded third-party papers/images, bulk runtime logs and unresolved untracked research. "
        "Audit fixtures deliberately contain negative examples and are not production-library imports. "
        "Chinese manuscripts in the notes are historical appendices; no author-owned PDF has yet been selected for this candidate.\n")
    (DEST / "README.md").write_text(
        "# Singularity Theorems Formalization\n\n"
        "A Lean formalization of Lorentzian focusing and causal geometry, by **He Wang**.\n\n"
        "| Project | Scope |\n|---|---|\n"
        "| Smooth Lorentzian Geometry and Focusing | Scalar and matrix focusing, Jacobi and index geometry, smooth spacetime interfaces, averaged criteria and explicit witnesses |\n"
        "| C² Actual Causal Geometry and Hawking–Penrose Interfaces | Actual maximal affine domains, trapped carriers, post-focal causal exits, causal contradiction and typed finite affine endpoints |\n\n"
        "The two Projects share one library and overlapping dependencies. Each declaration retains all its hypotheses. "
        "The source inventory distinguishes theorem-kind accessors from independent mathematical results; its row counts are not a novelty claim.\n\n"
        "## Build\n\nPinned to Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.\n\n"
        "```sh\nlake exe cache get\nlake build SingularityLab\n# A single-file check must pass the option explicitly:\nlake env lean -DautoImplicit=false SingularityLab/Scalar/BudgetFocusing.lean\n```\n\n"
        "## Inventories and verification\n\n"
        f"See [the release plan]({draft}/RELEASE_PLAN_DRAFT.md), "
        f"[C∞ theorem manifest]({draft}/CINF_THEOREM_MANIFEST.tsv), "
        f"[C² theorem manifest]({draft}/C2_THEOREM_MANIFEST.tsv), "
        f"[inventory method]({draft}/MANIFEST_METHOD.md), and "
        f"[pre-release checklist]({draft}/RELEASE_VERIFICATION_CHECKLIST.md). "
        "The machine-readable declaration inventory includes exact qualified names, printed types, axiom closures, source spans, and statement/proof dependency edges. "
        "Current receipts are in [verification/](verification/); [SOURCE_BASELINE.md](SOURCE_BASELINE.md) states their precise scope. "
        "Version 0.1.0 remains a release candidate until archive-specific checks finish. No DOI or public-project approval is claimed.\n\n"
        "This work does not assert an Einstein–matter existence theorem, arbitrary initial-data result, MGHD, SCC or WCCC. "
        "A local focusing result is not by itself a global singularity theorem. Control models and distinct same-spacetime witnesses remain separate.\n\n"
        "## Author\n\nHe Wang — International Centre for Theoretical Physics Asia-Pacific (ICTP-AP), "
        "University of Chinese Academy of Sciences (UCAS), Beijing, China. "
        "[ORCID 0000-0002-1353-391X](https://orcid.org/0000-0002-1353-391X); hewang@ucas.ac.cn.\n\n"
        "## Acknowledgments\n\nThe author thanks Li Li (李理), Institute of Theoretical Physics, Chinese Academy of Sciences.\n\n"
        "## License\n\nProject-owned code and documentation: [Apache-2.0](LICENSE). "
        "Author-owned PDF appendices: [CC BY 4.0](LICENSES/CC-BY-4.0.txt). "
        "Third-party materials retain their own licenses; see [LICENSING.md](LICENSING.md).\n")
    inventory = json.loads((DEST / draft / "PRODUCTION_SOURCES.json").read_text())
    for row in inventory["files"]:
        assert hashlib.sha256((DEST / row["path"]).read_bytes()).hexdigest() == row["sha256"]
    files = sorted(p for p in DEST.rglob("*") if p.is_file())
    assert not any(p.name in ("credentials.json", ".env") or p.suffix in (".pdf", ".olean", ".ilean") for p in files)
    lines = [f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(DEST)}" for p in files]
    (DEST / "SOURCE_SHA256SUMS").write_text("\n".join(lines) + "\n")
    receipt = {"sourceCommit": commit, "destination": str(DEST), "sourceFiles": len(files),
               "bytes": sum(p.stat().st_size for p in files), "productionFilesMatched": len(inventory["files"]),
               "gitRemote": f"https://github.com/iphysresearch/{SLUG}.git", "published": False}
    (BASE / "receipts/export.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
