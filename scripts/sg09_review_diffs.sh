#!/usr/bin/env bash
# SG-09 review records against the SG-07 delivery head df124d2.
#
# Difference from sg09_review_diffs.sh (fixed per SG09_CONTRACT §4): the SOURCE patch is taken at
# the verification point V (all tool scripts frozen before V), the DOC patch is BASE -> the final
# documentation tree (index), and a third record lists V -> D file by file and classifies every
# path.  The replay check patches a BASE archive with the source patch and compares it with the V
# archive (empty differences, exact file count, count of paths not shipped in the package).
# Usage: scripts/sg08r_review_diffs.sh <verified-commit> <delivery-commit>
set -eu
cd "$(dirname "$0")/.."
BASE=df124d210db1024f82228390d380dba67ebe9c3e
V="$(git rev-parse "${1:?verified commit}")"
D="$(git rev-parse "${2:?delivery commit}")"
CODE="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean SingularityLab audit scripts CLAUDE.md"
mkdir -p review
git diff --binary "$BASE" "$V" -- $CODE > review/SG09_SOURCE_DIFF.patch
git diff --binary "$BASE" "$D" -- notes history > review/SG09_DOCS_DIFF.patch
{
  echo "# SG-09 diff statistics"
  echo "## code/audit/scripts/config/CLAUDE.md: $BASE -> verification source point $V (review/SG09_SOURCE_DIFF.patch)"
  git diff --stat=160 "$BASE" "$V" -- $CODE
  echo "## notes/history: $BASE -> delivery commit $D (review/SG09_DOCS_DIFF.patch)"
  git diff --stat=160 "$BASE" "$D" -- notes history
  echo "## V -> D per-path classification (expect logs/notes/review/history only; no code, script or config)"
  git diff --name-status "$V" "$D" | while read -r st path; do
    case "$path" in
      logs/*|notes/*|review/*|history/*) echo "$st $path DOC_OR_EVIDENCE" ;;
      *) echo "$st $path NON_DOC_PATH_VIOLATION" ;;
    esac
  done
  echo "## code/script/config paths differing between V and D (expect none)"
  git diff --name-only "$V" "$D" -- $CODE | sed 's/^/VIOLATION /' 
} > review/SG09_DIFF_STAT.txt
git log --format='%H %ad %s' --date=iso "$BASE..HEAD" > review/SG09_GIT_LOG.txt
T="$(mktemp -d)"
mkdir "$T/base" "$T/target"
git archive "$BASE" $CODE | tar -x -C "$T/base"
git archive "$V" $CODE | tar -x -C "$T/target"
P="$(pwd -P)/review/SG09_SOURCE_DIFF.patch"
(cd "$T/base" && git apply --binary "$P")
n_changed=$(grep -c '^diff --git' review/SG09_SOURCE_DIFF.patch)
# paths of the replay tree that the package ships (compared outside this script by the packager)
git ls-tree -r --name-only "$V" -- $CODE > review/SG09_REPLAY_PATHS.txt
n_files=$(find "$T/target" -type f | wc -l)
{
  echo "# SG-09 diff replay check ($(date -Is))"
  echo "base: $BASE (git archive of: $CODE)"
  echo "patch: review/SG09_SOURCE_DIFF.patch sha256 $(sha256sum review/SG09_SOURCE_DIFF.patch | cut -d' ' -f1)"
  echo "target: $V (verification source point; git archive of the same paths)"
  echo "command: (cd base && git apply --binary review/SG09_SOURCE_DIFF.patch); diff -r base target"
  echo "changed paths in the patch: $n_changed"
  if diff -r "$T/base" "$T/target" > "$T/diff.txt"; then
    echo "RESULT: IDENTICAL (patched base tree == target tree, $n_files files, 0 differing paths)"
  else
    echo "RESULT: DIFFERENT"; cat "$T/diff.txt"
  fi
} > review/SG09_DIFF_REPLAY_CHECK.txt
rm -rf "$T"
cat review/SG09_DIFF_REPLAY_CHECK.txt
grep -q '^RESULT: IDENTICAL' review/SG09_DIFF_REPLAY_CHECK.txt
