#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
cd lean
lake build Solution Challenge Erdos1176
result="$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms Erdos1176Registry.faithful
#print axioms Erdos1176Registry.both
#print axioms Erdos1176Registry.independence
LEAN
)"
printf '%s\n' "$result"
for target in faithful both independence; do
  grep -Fx "'Erdos1176Registry.$target' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$result" >/dev/null
done
