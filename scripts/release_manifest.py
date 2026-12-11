#!/usr/bin/env python3
"""Render release inventories from Lean-exported declarations and module metadata.

This tool does not infer theorem names or assumptions from source text. Run
ExtractReleaseInventory.lean first. Compiler auxiliaries stay in DECLARATIONS;
the public theorem tables contain source-spanned, non-private theorem constants
(including generated structure accessors). Nothing here certifies publication.
"""
import csv
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "notes/SG_RELEASE_DRAFT_20261210"
ENTRIES = {
    "CINF": [
        "SingularityLab.Scalar.BudgetFocusing", "SingularityLab.Scalar.ClassicalLimit",
        "SingularityLab.Scalar.Example", "SingularityLab.Scalar.ThetaBridge",
        "SingularityLab.Geometry.Spacetime", "SingularityLab.Geometry.GeodesicFlow",
        "SingularityLab.Geometry.Jacobi", "SingularityLab.Geometry.Frame",
        "SingularityLab.Geometry.SG31Conj", "SingularityLab.Geometry.SG31Budget",
        "SingularityLab.Geometry.NullFocal", "SingularityLab.Geometry.HyperFocal",
        "SingularityLab.Geometry.LengthVariation", "SingularityLab.Geometry.Minkowski",
        "SingularityLab.Geometry.ClassicalHP", "SingularityLab.Geometry.AverageHP",
        "SingularityLab.Geometry.HalfLineHP", "SingularityLab.Geometry.SurfaceBudgetHP",
        "SingularityLab.Geometry.P07PlusGoalWitness", "SingularityLab.Geometry.BounceWindowGoalWitness",
    ],
    "C2": [
        "SingularityLab.Geometry." + name for name in [
            "C2TwoSidedNearMaxChains", "C2ChainAlignment", "C2FutureChainDevelopment",
            "C2PastChainDevelopment", "C2TwoSidedDevelopment", "C2NoTwoSidedVertexMaximum",
            "C2GlobalSurfaceExpansion", "C2UniformFixedScaleFocusing", "C2IntrinsicPostFocal",
            "C2FixedScaleHorismosExit", "C2NormalRayCoverage", "C2CompactHorismos",
            "C2HP1970CausalCoreProof", "C2HP1970RicciProof", "C2HP1970PrimaryCurves",
            "C2HP1970GeometricInitial", "C2HPTimeDualBranches", "C2FaithfulCompactHypersurface",
            "C2TidalHPBranchTotal", "RadialWarpG2StrictInstance", "RadialWarpHomothetyFamily",
            "RadialWarpKRPhysicalIndex", "RadialWarpGateCauchyCompact",
            "NormalFK44ActualPastConsumer", "HEActualNormalComparison",
        ]
    ],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source(module):
    return ROOT / (module.replace(".", "/") + ".lean")


def main():
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    modules = {row["module"]: row["imports"] for row in map(json.loads, (OUT / "MODULE_IMPORTS.jsonl").read_text().splitlines())}
    declarations = sorted(map(json.loads, (OUT / "DECLARATIONS.jsonl").read_text().splitlines()), key=lambda r: r["name"])
    assert len({r["name"] for r in declarations}) == len(declarations)
    for row in declarations:
        assert row["module"] in modules
        assert set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    file_rows = []
    for module in sorted(modules):
        path = source(module)
        frozen = subprocess.check_output(["git", "show", f"{commit}:{path.relative_to(ROOT)}"], cwd=ROOT)
        assert frozen == path.read_bytes(), f"source differs from frozen commit: {path}"
        file_rows.append({"module": module, "path": str(path.relative_to(ROOT)), "sha256": digest(path), "bytes": path.stat().st_size})
    sha = {row["module"]: row["sha256"] for row in file_rows}
    closures = {}
    summary = {"sourceCommit": commit, "declarationInventorySha256": digest(OUT / "DECLARATIONS.jsonl"),
               "moduleInventorySha256": digest(OUT / "MODULE_IMPORTS.jsonl"), "productionModules": len(modules),
               "declarationConstants": len(declarations), "projects": {}}
    header = ["project", "name", "module", "source", "startLine", "endLine", "kind", "axioms", "type",
              "typeDeps", "valueDeps", "sourceSha256", "verificationStatus"]
    for project, entries in ENTRIES.items():
        assert set(entries) <= set(modules), f"missing entry: {set(entries)-set(modules)}"
        closure, work = set(), list(entries)
        while work:
            m = work.pop()
            if m not in modules or m in closure:
                continue
            closure.add(m)
            work.extend(modules[m])
        closures[project] = closure
        deps = {
            "project": project, "sourceCommit": commit, "entries": entries,
            "projectModules": [r for r in file_rows if r["module"] in closure],
            "moduleImports": {m: modules[m] for m in sorted(closure)},
            "externalDirectImports": sorted({d for m in closure for d in modules[m] if d not in modules}),
            "note": "Overlapping thematic source views. Imported C2 modules do not change a theorem's stated regularity. Types and assumptions are authoritative.",
        }
        (OUT / f"{project}_DEPENDENCIES.json").write_text(json.dumps(deps, indent=2, ensure_ascii=False) + "\n")
        text = [f"# {project} dependency closure from Lean environment metadata", f"# source commit: {commit}", "# Entry modules", *entries,
                "# Recursive project import closure", *sorted(closure), "# Direct external imports", *deps["externalDirectImports"]]
        (OUT / f"{project}_DEPENDENCY_MANIFEST.txt").write_text("\n".join(text) + "\n")
        rows = [r for r in declarations if r["module"] in closure and r["kind"] == "theorem" and r["startLine"] > 0 and not r["isPrivate"]]
        with (OUT / f"{project}_THEOREM_MANIFEST.tsv").open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(header)
            for r in rows:
                writer.writerow([project, r["name"], r["module"], str(source(r["module"]).relative_to(ROOT)),
                                 r["startLine"], r["endLine"], r["kind"], ",".join(sorted(r["axioms"])),
                                 r["type"].replace("\n", "\\n"), json.dumps(r["typeDeps"], ensure_ascii=False),
                                 json.dumps(r["valueDeps"], ensure_ascii=False), sha[r["module"]],
                                 "root-build-and-axiom-check-passed; platform-transfer-pending"])
        summary["projects"][project] = {"entries": len(entries), "closureModules": len(closure), "publicSourceTheoremConstants": len(rows),
                                           "manifestSha256": digest(OUT / f"{project}_THEOREM_MANIFEST.tsv")}
    union = set.union(*closures.values())
    summary["sharedClosureModules"] = len(closures["CINF"] & closures["C2"])
    summary["additionalRepositorySupportModules"] = len(set(modules) - union)
    (OUT / "PRODUCTION_SOURCES.json").write_text(json.dumps({"sourceCommit": commit, "files": file_rows}, indent=2) + "\n")
    (OUT / "REPOSITORY_SUPPORT_MODULES.txt").write_text("\n".join(sorted(set(modules) - union)) + "\n")
    (OUT / "MANIFEST_SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n")
    (OUT / "MANIFEST_METHOD.md").write_text(
        "# Inventory method\n\nThe authoritative input is the Lean environment imported from the production root, "
        "exported by ExtractReleaseInventory.lean. Names, types (all binders), axiom closures, source spans and type/proof "
        "dependency edges come from elaborated declarations. Module imports come from environment metadata.\n\n"
        "The TSV files list public, source-spanned theorem-kind constants; this includes structure accessors and is not a count "
        "of independent mathematical results. Compiler auxiliaries and private helpers remain in DECLARATIONS.jsonl. "
        "Both Projects are overlapping thematic views, not a disjoint partition by file name or regularity. Every production "
        "module is retained in the repository master source inventory; modules outside the current entry closures are listed "
        "in REPOSITORY_SUPPORT_MODULES.txt.\n\nThe source hash for each module was checked byte-for-byte against the frozen Git commit. "
        "The project-specific platform transformations, server acceptance, clean release archive and fresh verification are "
        "separate gates. A Lean theorem proves its type with all hypotheses; it does not assert that those hypotheses hold in "
        "every spacetime. Independent control witnesses and open research obligations retain their own status.\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
