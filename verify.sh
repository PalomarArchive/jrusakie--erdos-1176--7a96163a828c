#!/usr/bin/env bash
# Run from any directory after preparing the pinned Lean dependencies.
# With --fresh the last step also replays Lean and all Mathlib dependencies.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
python3 checks/compare.py
cd lean
lean --version
lake build Erdos1176
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re,sys
data = open(sys.argv[1]).read()
got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]",data)
expected = {'Erdos1176.Main.'+k for k in ['faithful','small_forcing','exists_model','not_provable']}
expected.add('Erdos1176.Final.consistent_not_Q')
if {t for t,_ in got} != expected: raise SystemExit('Missing conclusion in axiom report')
for t, ax in got:
    if set(ax.split(', ')) != {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected axioms in '+t)
print('Axiom lists checked.')
PY
lake env leanchecker -v OAI.SetTheory.PartitionConsistency Erdos1176
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos1176
  echo "Transitive replay passed."
fi
