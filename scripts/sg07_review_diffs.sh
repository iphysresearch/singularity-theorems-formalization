#!/usr/bin/env bash
# SG-07 review records against the SG-06 delivery head: code/audit/scripts/config/CLAUDE.md diff up to the
# verification source point (replayable), notes/history diff up to the current index (stage the final
# notes first), diff statistics, git log, and the replay check (patched base archive == target archive).
# Usage: scripts/sg07_review_diffs.sh <verified-commit>
set -eu
cd "$(dirname "$0")/.."
BASE=4aa74b1207f0aeda107d299f0fd869b310f654e8
V="$(git rev-parse "${1:?verified commit}")"
CODE="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean SingularityLab audit scripts CLAUDE.md"
mkdir -p review
git diff --binary "$BASE" "$V" -- $CODE > review/SG07_SOURCE_DIFF.patch
git diff --cached --binary "$BASE" -- notes history > review/SG07_DOCS_DIFF.patch
{
  echo "# SG-07 diff statistics"
  echo "## code/audit/scripts/config/CLAUDE.md: $BASE -> verification source point $V (review/SG07_SOURCE_DIFF.patch)"
  git diff --stat=160 "$BASE" "$V" -- $CODE
  echo "## notes/history: $BASE -> staged delivery tree (review/SG07_DOCS_DIFF.patch)"
  git diff --cached --stat=160 "$BASE" -- notes history
  echo "## files changed between the verification source point $V and the staged delivery tree (expect logs/notes/review/history only)"
  git diff --cached --name-status "$V"
} > review/SG07_DIFF_STAT.txt
git log --format='%H %ad %s' --date=iso "$BASE..HEAD" > review/SG07_GIT_LOG.txt
T="$(mktemp -d)"
mkdir "$T/base" "$T/target"
git archive "$BASE" $CODE | tar -x -C "$T/base"
git archive "$V" $CODE | tar -x -C "$T/target"
P="$(pwd -P)/review/SG07_SOURCE_DIFF.patch"
(cd "$T/base" && git apply --binary "$P")
n_changed=$(grep -c '^diff --git' review/SG07_SOURCE_DIFF.patch)
n_files=$(find "$T/target" -type f | wc -l)
{
  echo "# SG-07 diff replay check ($(date -Is))"
  echo "base: $BASE (git archive of: $CODE)"
  echo "patch: review/SG07_SOURCE_DIFF.patch sha256 $(sha256sum review/SG07_SOURCE_DIFF.patch | cut -d' ' -f1)"
  echo "target: $V (verification source point; git archive of the same paths)"
  echo "command: (cd base && git apply --binary review/SG07_SOURCE_DIFF.patch); diff -r base target"
  echo "changed paths in the patch: $n_changed"
  if diff -r "$T/base" "$T/target" > "$T/diff.txt"; then
    echo "RESULT: IDENTICAL (patched base tree == target tree, $n_files files)"
  else
    echo "RESULT: DIFFERENT"; cat "$T/diff.txt"
  fi
} > review/SG07_DIFF_REPLAY_CHECK.txt
rm -rf "$T"
cat review/SG07_DIFF_REPLAY_CHECK.txt
grep -q '^RESULT: IDENTICAL' review/SG07_DIFF_REPLAY_CHECK.txt
