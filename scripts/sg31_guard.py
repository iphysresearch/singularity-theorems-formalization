#!/usr/bin/env python3
"""SG-31 pre-write guard for Lean-form content (new SG-31 file derived from the frozen previous-stage guard by label substitution sg30->sg31; older scripts untouched).

Every new Lean source or Lean-form fragment (including .txt / scratch drafts) is written ONLY
through this guard.  The complete resulting text is checked IN MEMORY before anything is
written; a rejected text is never written (no temp file, no log of its content).

Usage (content arrives on stdin, which must be a pipe -- a temp-file stdin is refused):
  python3 -I scripts/sg31_guard.py check  LABEL   < text
  python3 -I scripts/sg31_guard.py write  PATH    < text            (create or atomically replace)
  python3 -I scripts/sg31_guard.py append PATH    < text            (existing file + text)
  python3 -I scripts/sg31_guard.py edit   PATH    < old <SEP> new   (exactly one occurrence)
where <SEP> is a line consisting of `<<<SG31_GUARD_NEW>>>`.

Rejected (anywhere in the raw text, comments and strings included -- stricter than the
comment-aware frozen `lean_source_scan.py`): the identifier parts listed in FORBIDDEN, and any
`set_option` whose name ends in autoImplicit / relaxedAutoImplicit.  The token strings below are
checker data, not Lean text.  The guard does not prove anything about the mathematics; every
file is still type-checked by Lean.

Writes are atomic (temp file in the target directory, created only after the check passed, then
os.replace).  Paths must lie inside the repository and outside `.lake`.  A one-line record per
call (mode, path, verdict, bytes, sha256 / rejected token names and line numbers) is appended
to logs/sg31_dev/guard.log; rejected text itself is never recorded.
SG-31 deviation from the prior-stage guard (disclosed): empty content is rejected in ALL modes, including
`check` (the SG31 execution rule requires empty content to be refused, not only on write).

Exit status: 0 written/clean, 2 rejected, 3 usage/path/stdin error.

Audit-data mode (`write --audit-data audit/SG31Audit.lean`, accepted for that one generated file
only): the generated audit checker legitimately carries the words of ALWAYS_RAW-excluded tokens
(`axiom`, `opaque`) inside its documentation comment and its checker message strings.  In this mode
the tokens of AUDIT_BLANKED are searched after blanking comments and string literals (same rule as
the frozen comment-aware `lean_source_scan.py`), while the placeholder tokens of ALWAYS_RAW
(`sorry`, `admit`, `sorryAx`, `native_decide`, `#exit`, `ofReduceBool`, `skipKernelTC`) and the
autoImplicit option are still searched in the raw text.
"""
import datetime
import hashlib
import os
import re
import stat
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LOG = os.path.join(ROOT, "logs", "sg31_dev", "guard.log")
SEP = "<<<SG31_GUARD_NEW>>>"

# checker data (identifier parts that must never appear in Lean-form text)
FORBIDDEN = {"sorry", "admit", "sorryAx", "axiom", "opaque", "unsafe", "implemented_by",
             "extern", "native_decide", "#exit", "ofReduceBool", "skipKernelTC"}
ALWAYS_RAW = {"sorry", "admit", "sorryAx", "native_decide", "#exit", "ofReduceBool", "skipKernelTC"}
AUDIT_BLANKED = FORBIDDEN - ALWAYS_RAW
AUDIT_DATA_PATHS = {"audit/SG31Audit.lean", "audit/SG3107Audit.lean", "audit/SG30RAudit.lean"}
# SG-24 addition (kept in SG-30): identifier parts containing any of these substrings (case-insensitive) are
# rejected as proof-placeholder names (SG-23 review: an undefined `sorry_placeholder`-style name
# passed the purely token-equal check).  Lexical aid only; Lean still type-checks every file.
PLACEHOLDER_SUBSTR = ("sorry", "admit", "placeholder", "todo", "fixme", "tbd", "stub", "dummy",
                      "unproved", "unproven")
TOKEN = re.compile(r"#?[^\W\d][\w'!?]*(?:\.[\w'!?]+)*")
OPTION = re.compile(r"\bset_option\s+([\w.]+)")


def blank(src):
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


def token_hits(text, tokens):
    out = []
    for m in TOKEN.finditer(text):
        for p in m.group(0).split("."):
            if p in tokens:
                out.append((text.count("\n", 0, m.start()) + 1, p))
    return out


def placeholder_hits(text):
    out = []
    for m in TOKEN.finditer(text):
        for p in m.group(0).split("."):
            lp = p.lower()
            if p not in FORBIDDEN and any(w in lp for w in PLACEHOLDER_SUBSTR):
                out.append((text.count("\n", 0, m.start()) + 1, "placeholder-name:" + p))
    return out


def findings(text, audit_data=False):
    if audit_data:
        out = token_hits(text, ALWAYS_RAW) + token_hits(blank(text), AUDIT_BLANKED)
    else:
        out = token_hits(text, FORBIDDEN)
    out += placeholder_hits(text)
    for m in OPTION.finditer(text):
        n = m.group(1)
        if n.endswith("autoImplicit") or n.endswith("relaxedAutoImplicit"):
            out.append((text.count("\n", 0, m.start()) + 1, "set_option " + n))
    return out


def log(line):
    os.makedirs(os.path.dirname(LOG), exist_ok=True)
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(ts + "\t" + line + "\n")


def die(msg, code=3):
    print("SG31-GUARD ERROR: " + msg, file=sys.stderr)
    sys.exit(code)


def stdin_is_pipe():
    try:
        return stat.S_ISFIFO(os.fstat(0).st_mode) or stat.S_ISSOCK(os.fstat(0).st_mode)
    except OSError:
        return False


def resolve(path):
    ap = os.path.realpath(os.path.join(os.getcwd(), path))
    if not (ap == ROOT or ap.startswith(ROOT + os.sep)):
        die("path outside repository: " + path)
    rel = os.path.relpath(ap, ROOT)
    if rel.split(os.sep)[0] in (".lake", ".git"):
        die("path inside .lake/.git refused: " + rel)
    if os.path.isdir(ap):
        die("path is a directory: " + rel)
    return ap, rel


def atomic_write(ap, text):
    d = os.path.dirname(ap)
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".sg31guard.", dir=d)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, ap)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def main():
    args = sys.argv[1:]
    audit_data = False
    if len(args) == 3 and args[0] == "write" and args[1] == "--audit-data":
        audit_data = True
        args = [args[0], args[2]]
    if len(args) != 2 or args[0] not in ("check", "write", "append", "edit"):
        die("usage: sg31_guard.py check|write|append|edit PATH < text")
    mode, target = args
    if not stdin_is_pipe():
        die("stdin must be a pipe (here-doc under 64 KiB); refused")
    data = sys.stdin.read()
    if mode == "check":
        result, rel, ap = data, target, None
    else:
        ap, rel = resolve(target)
        if mode == "write":
            result = data
        elif mode == "append":
            if not os.path.exists(ap):
                die("append target missing: " + rel)
            result = open(ap, encoding="utf-8").read() + data
        else:
            if not os.path.exists(ap):
                die("edit target missing: " + rel)
            parts = data.split("\n" + SEP + "\n")
            if len(parts) != 2:
                die("edit input needs exactly one separator line")
            old, new = parts
            cur = open(ap, encoding="utf-8").read()
            k = cur.count(old)
            if k != 1 or not old:
                die("edit: old text occurs %d times in %s" % (k, rel))
            result = cur.replace(old, new, 1)
    if audit_data and rel not in AUDIT_DATA_PATHS:
        die("--audit-data is only accepted for " + ", ".join(sorted(AUDIT_DATA_PATHS)))
    if not result.strip():
        log("%s\t%s\tREJECTED\tempty-content" % (mode, rel))
        print("SG31-GUARD REJECTED %s (empty content); nothing written" % rel)
        sys.exit(2)
    bad = findings(result, audit_data)
    if bad:
        desc = ",".join("L%d:%s" % (ln, tok) for ln, tok in bad[:20])
        log("%s\t%s\tREJECTED\t%s" % (mode, rel, desc))
        print("SG31-GUARD REJECTED %s (%d findings: %s); nothing written" % (rel, len(bad), desc))
        sys.exit(2)
    raw = result.encode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()
    if mode == "check":
        log("check\t%s\tCLEAN\t%d\t%s" % (rel, len(raw), sha))
        print("SG31-GUARD CLEAN %s %d B sha256 %s" % (rel, len(raw), sha))
        return
    atomic_write(ap, result)
    log("%s%s\t%s\tWRITTEN\t%d\t%s" % (mode, "(audit-data)" if audit_data else "", rel,
                                        len(raw), sha))
    print("SG31-GUARD WRITTEN %s %d B sha256 %s" % (rel, len(raw), sha))


if __name__ == "__main__":
    main()
