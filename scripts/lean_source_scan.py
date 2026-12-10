#!/usr/bin/env python3
"""Comment- and string-aware forbidden-token scan for Lean sources.

Usage: python3 -I scripts/lean_source_scan.py FILE...
Blanks out (nested) block comments, doc comments, line comments and string literals while
preserving line numbers, then reports, per file and line:
  * forbidden tokens: sorry, admit, sorryAx, axiom (declaration keyword), opaque, unsafe,
    implemented_by, extern, native_decide, #exit;
  * any `set_option` whose option name ends in autoImplicit / relaxedAutoImplicit
    (whitespace and comments between the tokens are ignored).
Exit status 1 if anything is found, 0 otherwise.
"""
import re
import sys

FORBIDDEN = {"sorry", "admit", "sorryAx", "axiom", "opaque", "unsafe",
             "implemented_by", "extern", "native_decide", "#exit"}


def blank(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    in_str = False
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1; out.append("  "); i += 2; continue
            if c == "-" and nxt == "/":
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if in_str:
            if c == "\\" and i + 1 < n:
                out.append("  " if nxt != "\n" else " \n"); i += 2; continue
            if c == '"':
                in_str = False
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth = 1; out.append("  "); i += 2; continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
            continue
        if c == '"':
            in_str = True; out.append(" "); i += 1; continue
        out.append(c); i += 1
    return "".join(out)


TOKEN = re.compile(r"#?[^\W\d][\w'!?]*(?:\.[\w'!?]+)*")
OPTION = re.compile(r"\bset_option\s+([\w.]+)")


def scan(path: str):
    text = blank(open(path, encoding="utf-8").read())
    findings = []
    for m in TOKEN.finditer(text):
        parts = m.group(0).split(".")
        for p in parts:
            if p in FORBIDDEN:
                findings.append((text.count("\n", 0, m.start()) + 1, f"forbidden token `{p}`"))
    for m in OPTION.finditer(text):
        name = m.group(1)
        if name.endswith("autoImplicit") or name.endswith("relaxedAutoImplicit"):
            findings.append((text.count("\n", 0, m.start()) + 1, f"option override `set_option {name}`"))
    return findings


def main() -> int:
    total = 0
    for path in sys.argv[1:]:
        for line, msg in scan(path):
            print(f"{path}:{line}: {msg}")
            total += 1
    print(f"scanned {len(sys.argv) - 1} files; {total} findings")
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
