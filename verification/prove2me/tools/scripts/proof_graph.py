#!/usr/bin/env python3
"""Authoritative Stage 1 + Stage 2 full-proof graph planning, no Lean or API.

Only emitted parser/elaborator positions drive source selection. Existing
published contexts are hard stops. Output is exclusive-create by default.
"""
from collections import Counter, defaultdict
from datetime import datetime, timezone
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "release/c2_fullproof_20261211"
BASE = ROOT / "release/c2_confirm_context_20261211"
FROZEN = ROOT / "notes/SG_RELEASE_DRAFT_20261210"


def load(path):
    return json.loads(Path(path).read_text())


def jsonl(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()
            if line.startswith("{")]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write("\n")


class Sources:
    def __init__(self, oracle_dir=None, require_all=True):
        self.oracle_dir = Path(oracle_dir or OUT / "oracles")
        self.graph = {r["name"]: r for r in jsonl(FROZEN / "DECLARATIONS.jsonl")}
        self.imports = {r["module"]: r["imports"] for r in jsonl(FROZEN / "MODULE_IMPORTS.jsonl")}
        self.manifest = {r["module"]: r for r in load(FROZEN / "PRODUCTION_SOURCES.json")["files"]}
        self.prior = load(FROZEN / "C2_PLATFORM_TRANSFER_PLAN.json")
        self.context = load(BASE / "PLATFORM_CONTEXT.json")
        self.target_rows = {t["source_declaration"]: t for t in self.context["targets"]}
        self.targets = set(self.target_rows)
        self.published = {r["name"]: r for r in load(BASE / "PUBLICATION_RECEIPT.json")["results"]}
        self.provided = {r["name"] for r in load(BASE / "SOURCE_PROVIDED_CONSTANTS.json")["declarations"]}
        self.stops = set(self.provided)
        self.stops |= {"SingularityLab.Scalar." + n for n in [
            "deriv_neg_of_pos", "budget_focusing", "classical_focusing",
            "budget_focusing_first_zero", "scalar_raychaudhuri_iff",
            "budget_focusing_theta_blowup"]}
        self.constructors = defaultdict(list)
        self.rows_by_module = defaultdict(list)
        for n, r in self.graph.items():
            self.rows_by_module[r["module"]].append(r)
            if r["kind"] == "ctor":
                parent = n.rsplit(".", 1)[0]
                assert self.graph[parent]["kind"] == "inductive" and parent in r["typeDeps"], n
                self.constructors[parent].append(n)
        self.participating = set()
        todo = [self.graph[n]["module"] for n in self.targets]
        while todo:
            m = todo.pop()
            if m in self.participating:
                continue
            self.participating.add(m)
            todo += [x for x in self.imports[m] if x.startswith("SingularityLab.")]
        self.instances = {n for n, r in self.graph.items()
                          if r["isInstance"] and r["module"] in self.participating}
        assert self.instances == set(self.prior["instanceRoots"])
        self.module_order, remaining = [], set(self.participating)
        while remaining:
            wave = sorted(m for m in remaining if not set(self.imports[m]) & remaining)
            assert wave, "Original module import cycle"
            self.module_order += wave
            remaining -= set(wave)
        self.ancestors = {}
        for m in self.module_order:
            self.ancestors[m] = set().union(*(self.ancestors[d] | {d}
                                             for d in self.imports[m]
                                             if d in self.participating))
        self.raw, self.facts, self.oracles, self.decls, self.commands, self.refs = {}, {}, {}, {}, {}, {}
        old_oracles = {r["module"]: ROOT / r["oracle_path"]
                       for r in load(BASE / "ORACLE_MANIFEST.json")["modules"]}
        missing = []
        for m in self.module_order:
            path = self.oracle_dir / (m.replace(".", "_") + ".jsonl")
            if not path.exists():
                path = old_oracles.get(m)
            if path is None or not path.exists():
                missing.append(m)
                continue
            source = ROOT / self.manifest[m]["path"]
            assert sha(source) == self.manifest[m]["sha256"], f"Source hash drift: {m}"
            try:
                facts = jsonl(path)
            except json.JSONDecodeError:
                if require_all:
                    raise
                missing.append(m)
                continue
            if len([f for f in facts if f["kind"] == "header"]) != 1:
                assert not require_all, (m, path, "Incomplete oracle")
                missing.append(m)
                continue
            self.oracles[m], self.facts[m], self.raw[m] = path, facts, source.read_bytes()
            self.decls[m] = [f for f in facts if f["kind"] == "decl"]
            self.commands[m] = [f for f in facts if f["kind"] == "command"]
            self.refs[m] = []
            for f in facts:
                if f["kind"] == "ref":
                    const = self.canonical_name(f["const"], m)
                    self.refs[m].append({**f, "originalConst": f["const"], "const": const})
        self.missing_oracle_modules = missing
        if require_all:
            assert not missing, f"Official Stage 2 missing for {len(missing)} modules; first {missing[:5]}"
        self.join_cache = {}
        self.command_ref_cache = {}
        self.command_rows_cache = {}
        self.scaffold_ref_cache = {}

    def canonical_name(self, name, module):
        if name in self.graph:
            return name
        if name.startswith("_private."):
            candidates = [r["name"] for r in self.rows_by_module[module]
                          if r["isPrivate"] and name.endswith("." + r["userName"])]
            assert len(candidates) <= 1, (module, name, candidates)
            if candidates:
                return candidates[0]
        return name

    def declaration(self, name):
        if name in self.join_cache:
            return self.join_cache[name]
        r = self.graph[name]
        assert r["startLine"] > 0, (name, "source-less declaration")
        assert r["module"] in self.decls, (name, "missing oracle")
        choices = [d for d in self.decls[r["module"]]
                   if d["declStart"]["line"] <= r["startLine"] <= d["declEnd"]["line"]]
        # A notation-generated constant is not an independently deletable decl.
        if not choices:
            commands = [d for d in self.commands[r["module"]]
                        if d["start"]["line"] <= r["startLine"] <= d["end"]["line"]]
            assert len(commands) == 1, (name, "no authoritative command", commands)
            self.join_cache[name] = None
            return None
        assert len(choices) == 1, (name, choices)
        self.join_cache[name] = choices[0]
        return choices[0]

    def command_key(self, name):
        d = self.declaration(name)
        return None if d is None else (self.graph[name]["module"], d["declStart"]["offset"])

    def command_rows(self, module, decl):
        key = (module, decl["declStart"]["offset"])
        if key not in self.command_rows_cache:
            self.command_rows_cache[key] = [r for r in self.rows_by_module[module] if r["startLine"] > 0
                                           and decl["declStart"]["line"] <= r["startLine"] <= decl["declEnd"]["line"]]
        return self.command_rows_cache[key]

    def command_refs(self, module, decl):
        a, b = decl["declStart"]["offset"], decl["declEnd"]["offset"]
        key = (module, a)
        if key not in self.command_ref_cache:
            self.command_ref_cache[key] = {r["const"] for r in self.refs[module]
                                           if a <= r["start"]["offset"] < r["end"]["offset"] <= b
                                           and r["const"] in self.graph}
        return self.command_ref_cache[key]

    def scaffolding_refs(self, module):
        if module in self.scaffold_ref_cache:
            return self.scaffold_ref_cache[module]
        declarations = self.decls[module]
        self.scaffold_ref_cache[module] = {r["const"] for r in self.refs[module] if r["const"] in self.graph
                                          and not any(d["declStart"]["offset"] <= r["start"]["offset"]
                                                      and r["end"]["offset"] <= d["declEnd"]["offset"]
                                                      for d in declarations)}
        return self.scaffold_ref_cache[module]

    def closure(self, seeds, extra_deps=None):
        found, stops, todo = set(), set(), list(seeds)
        while todo:
            n = todo.pop()
            if n in self.stops:
                stops.add(n)
                continue
            if n in found:
                continue
            assert n in self.graph, n
            found.add(n)
            r = self.graph[n]
            todo += r["typeDeps"] + r["valueDeps"] + self.constructors[n]
            if extra_deps:
                todo += list(extra_deps.get(n, ()))
        return found, stops


def ascii_name(name):
    # Names are semantic data, not source matching. Renames are subsequently
    # applied only at authoritative binding/ref byte ranges.
    replacements = {"'": "_prime", "₀": "_zero", "₁": "_one", "₂": "_two",
                    "₃": "_three", "₄": "_four", "₅": "_five", "₆": "_six",
                    "₇": "_seven", "₈": "_eight", "₉": "_nine",
                    "φ": "phi", "ψ": "psi", "θ": "theta", "ε": "eps",
                    "δ": "delta", "κ": "kappa", "γ": "gamma", "σ": "sigma"}
    out = "".join(c if c.isascii() and (c.isalnum() or c in "_.")
                  else replacements.get(c, "_u" + format(ord(c), "x") + "_") for c in name)
    assert all(c.isascii() and (c.isalnum() or c in "_.") for c in out)
    return out


def build_plan(sources):
    s, g = sources, sources.graph
    names, stopped = s.closure(s.targets | s.instances)
    initial_names = set(names)
    extra_deps = defaultdict(set)
    expansion = []
    # A retained whole command can provide additional projections / notation
    # companions; references in proof syntax and surviving scaffolding must
    # also be declared even when final kernel terms erased them.
    while True:
        modules = {g[n]["module"] for n in names if g[n]["startLine"]}
        seeds = set(names)
        for n in sorted(names):
            if not g[n]["startLine"]:
                continue
            d = s.declaration(n)
            if d is not None:
                rows = {r["name"] for r in s.command_rows(g[n]["module"], d)}
                refs = s.command_refs(g[n]["module"], d)
                extra_deps[n] |= refs - {n}
                seeds |= rows | refs
        scaffolding = set().union(*(s.scaffolding_refs(m) for m in modules))
        seeds |= scaffolding
        newer, more_stopped = s.closure(seeds, extra_deps)
        stopped |= more_stopped
        added = newer - names
        expansion.append({"iteration": len(expansion), "newConstants": sorted(added),
                          "survivingScaffoldingReferences": sorted(scaffolding)})
        names = newer
        if not added:
            break
    spanned = {n for n in names if g[n]["startLine"] > 0}
    # Reachability traverses source-less companions, but classification drops
    # them. In particular a match helper generated by a theorem is not an
    # independent data definition and must not seed a Definitions proof closure.
    data = {n for n in spanned if g[n]["kind"] != "theorem"}
    accessors, owners = set(), {}
    data_keys = {s.command_key(n) for n in data if n in spanned}
    data_keys.discard(None)
    for n in spanned:
        if g[n]["kind"] == "theorem" and s.command_key(n) in data_keys:
            accessors.add(n)
            owners[n] = [d for d in sorted(data & spanned) if s.command_key(d) == s.command_key(n)]
    type_edges = [{"user": n, "theorem": d} for n in sorted(names) for d in g[n]["typeDeps"]
                  if d not in s.stops and g[d]["kind"] == "theorem"]
    scaffolding_roots = set().union(*(s.scaffolding_refs(m) for m in {g[n]["module"] for n in spanned}))
    embedded_seeds = data | accessors | {e["theorem"] for e in type_edges} | scaffolding_roots
    embedded, _ = s.closure(embedded_seeds, extra_deps)
    assert not embedded & s.targets, "Retained scaffolding would hide a target proof in Definitions"
    # Any whole command selected on the definition side stays a single unit.
    while True:
        seeds = set(embedded)
        for n in embedded & spanned:
            d = s.declaration(n)
            if d is not None:
                seeds |= {r["name"] for r in s.command_rows(g[n]["module"], d)}
                seeds |= s.command_refs(g[n]["module"], d)
        newer, _ = s.closure(seeds, extra_deps)
        if newer == embedded:
            break
        embedded = newer
    assert embedded <= names
    assert not embedded & s.targets
    proof = spanned - embedded
    assert all(g[n]["kind"] == "theorem" for n in proof)
    reverse = defaultdict(set)
    for n in names:
        for dep in set(g[n]["typeDeps"] + g[n]["valueDeps"]) | extra_deps[n]:
            if dep in names:
                reverse[dep].add(n)
    facts = {}
    nested_companions = set()
    for n in sorted(proof):
        d = s.declaration(n)
        assert d is not None and d["valStart"] is not None, n
        binding_name = (d.get("nameText") or "").removeprefix("_root_.")
        if not binding_name or not g[n]["userName"].endswith(binding_name):
            # A theorem-local `where` lemma has its own source range but is
            # supplied only by its enclosing command. It cannot be published
            # by cutting the enclosing theorem's signature as if it were its own.
            nested_companions.add(n)
        facts[n] = {"proofLines": d["declEnd"]["line"] - d["valStart"]["line"],
                    "hasDocstring": d.get("docstring") is not None,
                    "isPrivate": g[n]["isPrivate"], "sourceModule": g[n]["module"],
                    "nestedWholeCommandCompanion": n in nested_companions}
    nodes, reasons = set(s.targets), {n: ["existing-public-mission-target"] for n in s.targets}
    for n, f in facts.items():
        if f["isPrivate"] or n in nested_companions:
            continue
        why = []
        if f["proofLines"] > 40:
            why.append("proof-over-40-lines")
        elif f["proofLines"] > 10:
            if f["hasDocstring"]:
                why.append("medium-proof-with-docstring")
            if any(g[u]["module"] != g[n]["module"] for u in reverse[n]):
                why.append("medium-proof-used-across-modules")
        if why:
            nodes.add(n)
            reasons[n] = why

    def consumed(node, current_nodes):
        dependencies, helpers, todo, visited = set(), set(), [], set()
        todo += g[node]["typeDeps"] + g[node]["valueDeps"] + list(extra_deps[node])
        while todo:
            n = todo.pop()
            if n == node or n in visited or n in s.stops or n in embedded:
                continue
            visited.add(n)
            if n in current_nodes:
                dependencies.add(n)
                continue
            if n not in names:
                continue
            helpers.add(n)
            todo += g[n]["typeDeps"] + g[n]["valueDeps"] + list(extra_deps[n]) + s.constructors[n]
        return dependencies, helpers

    while True:
        users = defaultdict(set)
        for node in nodes:
            _, helpers = consumed(node, nodes)
            for helper in helpers:
                users[helper].add(node)
        added = {n for n in proof - nodes if not g[n]["isPrivate"]
                 and n not in nested_companions
                 and 11 <= facts[n]["proofLines"] <= 40 and len(users[n]) >= 2}
        if not added:
            break
        for n in added:
            reasons[n] = ["medium-proof-used-by-at-least-two-nodes"]
        nodes |= added
    rename = {n: ascii_name(n) for n in nodes if ascii_name(n) != n}
    assert not set(rename) & s.targets
    node_names = {n: rename.get(n, n) for n in nodes}
    assert len(set(node_names.values())) == len(nodes), "ASCII rename collision"
    for old, new in rename.items():
        assert new not in g, (old, new, "source name collision")
    node_plan = {}
    for n in sorted(nodes):
        deps, helpers = consumed(n, nodes)
        hsp = helpers & spanned
        assert not (hsp - proof), (n, hsp - proof)
        node_plan[n] = {"source_name": n, "theorem_name": node_names[n],
                        "theorem_id": s.published[n]["id"] if n in s.targets else None,
                        "is_existing_target": n in s.targets,
                        "source_module": g[n]["module"], "classification": facts[n],
                        "promotion_reasons": reasons[n],
                        "dependency_nodes": sorted(deps), "inline_helpers": sorted(hsp),
                        "regenerated_helpers": sorted(helpers - spanned),
                        "source_modules": [m for m in s.module_order
                                           if m in {g[h]["module"] for h in hsp | {n}}]}
    node_order, remaining = [], set(nodes)
    while remaining:
        wave = sorted(n for n in remaining if not set(node_plan[n]["dependency_nodes"]) & remaining)
        assert wave, "Public theorem proof dependency cycle"
        node_order += wave
        remaining -= set(wave)
    modules = {g[n]["module"] for n in spanned}
    return {"status": "source-reference-fixpoint-planned-not-yet-generated-or-validated",
            "generatedAtUtc": datetime.now(timezone.utc).isoformat(),
            "sourceCommit": s.prior["sourceCommit"],
            "env": s.context["env"], "mathlibRev": s.context["env"],
            "counts": {"sourceParticipatingModules": len(s.participating),
                       "officialSourceOracles": len(s.facts), "sourceOwnerModules": len(modules),
                       "initialSemanticConstants": len(initial_names), "reachableConstants": len(names),
                       "spannedConstants": len(spanned), "spanlessConstants": len(names - spanned),
                       "referenceExpansionAddedConstants": len(names - initial_names),
                       "defEmbeddedConstants": len(embedded),
                       "defEmbeddedSourceModules": len({g[n]["module"] for n in embedded & spanned}),
                       "proofOnlySpannedTheorems": len(proof), "nodes": len(nodes),
                       "newNodes": len(nodes - s.targets), "existingTargets": len(s.targets),
                       "inlineHelpers": len(proof - nodes), "asciiRenames": len(rename),
                       "privateInlineHelpers": sum(g[n]["isPrivate"] for n in proof - nodes),
                       "nestedWholeCommandProofCompanions": len(nested_companions),
                       "proofLengthDistribution": dict(Counter(
                           "over40" if f["proofLines"] > 40 else "11to40" if f["proofLines"] > 10 else "atMost10"
                           for f in facts.values()))},
            "targetDeclarations": sorted(s.targets), "instanceRoots": sorted(s.instances),
            "publishedStopsActuallyUsed": sorted(stopped),
            "reachableDeclarations": [g[n] for n in sorted(names)],
            "definitionMaterialDeclarations": sorted(data),
            "defEmbeddedClosureDeclarations": sorted(embedded),
            "defEmbeddedSpannedProofHelpers": sorted(n for n in embedded & spanned
                                                    if g[n]["kind"] == "theorem" and n not in accessors),
            "provisionalAccessorOwners": owners, "theoremTypeEdges": type_edges,
            "sourceReferenceDependencies": {n: sorted(v) for n, v in extra_deps.items() if v},
            "retainedReferenceExpansion": expansion,
            "moduleOrderIncludingImportOnly": s.module_order,
            "moduleAncestors": {m: sorted(s.ancestors[m]) for m in modules},
            "nodeOrder": node_order, "nodePlan": node_plan, "renameMap": rename,
            "proofClassification": [{"name": n, **facts[n],
                                     "classification": "node" if n in nodes else "inline-helper"}
                                    for n in sorted(proof)],
            "oracleInputs": {m: {"path": str(s.oracles[m].relative_to(ROOT)),
                                  "sha256": sha(s.oracles[m]), "sourceSha256": s.manifest[m]["sha256"]}
                             for m in s.facts},
            "invariants": {"nineExistingTypesAndIdsImmutable": True,
                           "bothMissionStructuresImmutable": True,
                           "noHeadlineProofInDefinitions": True,
                           "noLeanOrApiRunByPlanner": True}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--oracles", type=Path, default=OUT / "oracles")
    parser.add_argument("--output", type=Path, default=OUT / "ACTIVE_FULLPROOF_PLAN.json")
    args = parser.parse_args()
    sources = Sources(args.oracles)
    plan = build_plan(sources)
    write_json(args.output, plan)
    print(json.dumps(plan["counts"], ensure_ascii=False))
    print(str(args.output), sha(args.output))


if __name__ == "__main__":
    main()
