#!/usr/bin/env bash
# SG-29R review records against the accepted SG-29 delivery head D=6105cc1 (new file, derived from the
# frozen sg29_review_diffs.sh, which stays unchanged; `set -o pipefail` kept so a failing
# `git archive` in a pipeline cannot be masked).
# Writes the BASE->V source patch, the BASE->N notes/history patch, statistics, the git log and the
# complete BASE archives (review/SG29R_SOURCE_BASE.tar, review/SG29R_DOCS_BASE.tar) so that both replays can be repeated
# independently, and replays both patches on fresh extractions of the BASE archives (git apply) comparing
# byte-for-byte with the target trees.
# Usage: scripts/sg29r_review_diffs.sh <verified-commit V> <documentation-freeze commit N> <delivery-commit D>
set -eu
set -o pipefail
cd "$(dirname "$0")/.."
BASE=6105cc1d5741ad699cd1912accdce00aac5ae12b
V="$(git rev-parse "${1:?verified commit}")"
N="$(git rev-parse "${2:?documentation freeze commit}")"
D="$(git rev-parse "${3:?delivery commit}")"
CODE="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean SingularityLab audit scripts CLAUDE.md"
mkdir -p review
git diff --binary "$BASE" "$V" -- $CODE > review/SG29R_SOURCE_DIFF.patch
git diff --binary "$BASE" "$N" -- notes history > review/SG29R_DOCS_DIFF.patch
{
  echo "# SG-29R diff statistics"
  echo "## code/audit/scripts/config/CLAUDE.md: $BASE -> verification source point $V (review/SG29R_SOURCE_DIFF.patch)"
  git diff --stat=160 "$BASE" "$V" -- $CODE
  echo "## notes/history: $BASE -> documentation freeze point $N (review/SG29R_DOCS_DIFF.patch)"
  git diff --stat=160 "$BASE" "$N" -- notes history
  echo "## V -> D per-path classification (expect logs/notes/review/history only; no code, script or config)"
  git diff --name-status "$V" "$D" | while read -r st path; do
    case "$path" in
      logs/*|notes/*|review/*|history/*) echo "$st $path DOC_OR_EVIDENCE" ;;
      *) echo "$st $path NON_DOC_PATH_VIOLATION" ;;
    esac
  done
  echo "## code/script/config paths differing between V and D (expect none)"
  git diff --name-only "$V" "$D" -- $CODE | sed 's/^/VIOLATION /' 
  echo "## notes/history paths differing between N and D (expect none; D is review-only)"
  git diff --name-only "$N" "$D" -- notes history | sed 's/^/VIOLATION /'
} > review/SG29R_DIFF_STAT.txt
git log --format='%H %ad %s' --date=iso "$BASE..HEAD" > review/SG29R_GIT_LOG.txt
git archive --format=tar -o review/SG29R_SOURCE_BASE.tar "$BASE" $CODE
git archive --format=tar -o review/SG29R_DOCS_BASE.tar "$BASE" notes history
T="$(mktemp -d)"
mkdir "$T/base" "$T/target"
git archive "$BASE" $CODE | tar -x -C "$T/base"
git archive "$V" $CODE | tar -x -C "$T/target"
P="$(pwd -P)/review/SG29R_SOURCE_DIFF.patch"
(cd "$T/base" && git apply --binary "$P")
n_changed=$(grep -c '^diff --git' review/SG29R_SOURCE_DIFF.patch)
# paths of the replay tree that the package ships (compared outside this script by the packager)
git ls-tree -r --name-only "$V" -- $CODE > review/SG29R_REPLAY_PATHS.txt
n_files=$(find "$T/target" -type f | wc -l)
{
  echo "# SG-29R diff replay check ($(date -Is))"
  echo "base: $BASE (git archive of: $CODE)"
  echo "patch: review/SG29R_SOURCE_DIFF.patch sha256 $(sha256sum review/SG29R_SOURCE_DIFF.patch | cut -d' ' -f1)"
  echo "target: $V (verification source point; git archive of the same paths)"
  echo "base archive shipped: review/SG29R_SOURCE_BASE.tar sha256 $(sha256sum review/SG29R_SOURCE_BASE.tar | cut -d' ' -f1)"
  echo "command: (cd base && git apply --binary review/SG29R_SOURCE_DIFF.patch); diff -r base target"
  echo "changed paths in the patch: $n_changed"
  if diff -r "$T/base" "$T/target" > "$T/diff.txt"; then
    echo "RESULT: IDENTICAL (patched base tree == target tree, $n_files files, 0 differing paths)"
  else
    echo "RESULT: DIFFERENT"; cat "$T/diff.txt"
  fi
} > review/SG29R_DIFF_REPLAY_CHECK.txt
rm -rf "$T"
cat review/SG29R_DIFF_REPLAY_CHECK.txt
grep -q '^RESULT: IDENTICAL' review/SG29R_DIFF_REPLAY_CHECK.txt
# docs replay: BASE notes/history plus the docs patch must equal notes/history at the documentation freeze point N
T2="$(mktemp -d)"
mkdir "$T2/base" "$T2/target"
git archive "$BASE" notes history | tar -x -C "$T2/base"
git archive "$N" notes history | tar -x -C "$T2/target"
PD="$(pwd -P)/review/SG29R_DOCS_DIFF.patch"
(cd "$T2/base" && git apply --binary "$PD")
nd=$(grep -c '^diff --git' review/SG29R_DOCS_DIFF.patch)
nf=$(find "$T2/target" -type f | wc -l)
{
  echo "# SG-29R docs diff replay check ($(date -Is))"
  echo "base: $BASE (git archive of: notes history)"
  echo "patch: review/SG29R_DOCS_DIFF.patch sha256 $(sha256sum review/SG29R_DOCS_DIFF.patch | cut -d' ' -f1)"
  echo "base archive shipped: review/SG29R_DOCS_BASE.tar sha256 $(sha256sum review/SG29R_DOCS_BASE.tar | cut -d' ' -f1) (all BASE notes/history bytes; the replay covers every file)"
  echo "target: $N (documentation freeze point; git archive of the same paths)"
  echo "changed paths in the patch: $nd"
  if diff -r "$T2/base" "$T2/target" > "$T2/diff.txt"; then
    echo "RESULT: IDENTICAL (patched base tree == target tree, $nf files, 0 differing paths)"
  else
    echo "RESULT: DIFFERENT"; cat "$T2/diff.txt"
  fi
} > review/SG29R_DOCS_REPLAY_CHECK.txt
rm -rf "$T2"
cat review/SG29R_DOCS_REPLAY_CHECK.txt
grep -q '^RESULT: IDENTICAL' review/SG29R_DOCS_REPLAY_CHECK.txt

