#!/usr/bin/env bash
# SG-00 capability search (GNU grep -rlE over *.lean) of the locked Mathlib source and (read-only) Atlas library.
# Logs, per pattern: exact grep argv, exit code, number of matching files, first 15 file paths.
# Usage: scripts/sg00_capability_scan.sh > logs/SG00_capability_scan.log 2>&1
set -u
cd "$(dirname "$0")/.."
M=.lake/packages/mathlib/Mathlib
A=/home/disk/lean-work/Prove2Me-AtlasV/Atlas
echo "# date $(date -Is)"
echo "# mathlib rev $(git -C .lake/packages/mathlib rev-parse HEAD); files $(find $M -name '*.lean' | wc -l)"
echo "# atlas (read-only) $A; files $(find $A -name '*.lean' | wc -l)"
scan() {  # scan <root> <label> <rg args...>
  local root="$1" label="$2"; shift 2
  local out rc
  out=$(grep -rlE --include='*.lean' "$@" "$root"); rc=$?
  local n; n=$(printf '%s' "$out" | grep -c . || true)
  printf '\n## [%s] grep -rlE --include=*.lean' "$label"; printf ' %q' "$@" "$root"; printf '\n# exit=%s files=%s\n' "$rc" "$n"
  printf '%s\n' "$out" | head -n 15 | sed "s|^$root/||"
}
for root in "$M" "$A"; do
  if [ "$root" = "$M" ]; then lab=mathlib; else lab=atlas; fi
  scan "$root" $lab -i 'pseudo-?riemannian|semi-?riemannian'
  scan "$root" $lab -i 'lorentz'
  scan "$root" $lab -i 'minkowski'
  scan "$root" $lab -i 'spacetime|space-time'
  scan "$root" $lab -i 'curvature'
  scan "$root" $lab -i 'ricci'
  scan "$root" $lab 'Riemann[A-Z_ ]|riemannTensor|RiemannTensor|riemann_tensor'
  scan "$root" $lab -i 'sectional'
  scan "$root" $lab -i 'christoffel'
  scan "$root" $lab -i 'levi-?civita'
  scan "$root" $lab -i 'geodesic'
  scan "$root" $lab -i 'jacobi ?field|jacobiField'
  scan "$root" $lab -i 'conjugate point|conjugatePoint|focal point|focalPoint'
  scan "$root" $lab -i 'raychaudhuri'
  scan "$root" $lab -i 'riccati'
  scan "$root" $lab -i 'timelike|lightlike|null ?cone|light ?cone|causal ?curve|causalCurve'
  scan "$root" $lab -i 'achronal|horismos|cauchy surface|globally hyperbolic'
  scan "$root" $lab -i 'limit curve|limitCurve|inextendible|inextensible'
  scan "$root" $lab -i 'geodesically complete|geodesic completeness|incomplete'
done
