#!/usr/bin/env bash
# SG-32 main-line expected-failure wrapper (new file; byte-for-byte the SG-32 P0 wrapper otherwise).
# Usage: scripts/sg32_expect_fail.sh <output file (created exclusively)> <required ERE> <command...>
# Exit 0 only if the command FAILS (non-zero), its output contains the required diagnostic, and it
# did not fail for an infrastructure reason (unknown identifier/namespace/module, unreadable object
# file, toolchain header mismatch).  The full command output stays in the output file; this wrapper
# prints only a summary (so a correct negative control does not put a diagnostic into the step log).
set -u
set -o noclobber
out="${1:?output}"; req="${2:?required pattern}"; shift 2
: > "$out" || { echo "EXPECTED-FAIL: cannot create $out exclusively"; exit 4; }
"$@" >> "$out" 2>&1
rc=$?
forb='[Uu]nknown (identifier|namespace|constant|module)|object file|failed to read|incompatible header'
echo "command_rc=$rc output=$out bytes=$(wc -c < "$out")"
if [ "$rc" = 0 ]; then echo "EXPECTED-FAIL VIOLATED (command succeeded)"; exit 1; fi
if ! grep -qE "$req" "$out"; then echo "EXPECTED-FAIL VIOLATED (required diagnostic absent)"; exit 1; fi
if grep -qE "$forb" "$out"; then echo "EXPECTED-FAIL VIOLATED (infrastructure failure)"; exit 1; fi
echo "EXPECTED-FAIL OK"
exit 0
