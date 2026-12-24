#!/usr/bin/env bash
# Run from a clean checkout after preparing the pinned Lean dependencies.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
root=$PWD
checks="$root/checks"
v="$checks/validar.py"
mode="${1:---default}"
case "$mode" in --default|--sources|--fresh|--dual) ;; *) echo 'Use --sources, --fresh, --dual or no option' >&2; exit 2;; esac
python3 "$v" manifest
python3 checks/compare.py
work=$(mktemp -d "${TMPDIR:-/tmp}/erdos1176.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT
(cd "$work"; python3 "$checks/check_fc.py" "$checks/upstream"; cmp Independent.lean "$checks/Independent.lean")
if [[ "$mode" == --sources ]]; then echo 'SOURCES OK'; exit 0; fi
cd lean
# Keep the pinned toolchain when the checks run outside the checkout.
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export ELAN_TOOLCHAIN
export PROJECT_LEAN="$PWD"
lean --version | grep -F 'version 4.34.1,'
lake build Erdos1176 Conjunta
python3 "$v" deps
(cd "$root"; python3 "$v" manifest)
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$lp"
lean -DautoImplicit=false Check.lean 2>&1 | tee "$work/Check.log"
python3 "$v" axioms Check "$work/Check.log"
lean -DautoImplicit=false "$checks/Joint.lean" 2>&1 | tee "$work/Joint.log"
python3 "$v" axioms Joint "$work/Joint.log"
source "$checks/raices.sh"
lean --run "$checks/ReplayCierre.lean" Conjunta "${roots[@]}" > "$work/cierre.log"
python3 "$v" replay "$work/cierre.log" "${roots[@]}"
grep -E '^(cierre transitivo|axiomas en el cierre|constantes unsafe|aceptado por|replay completo)' "$work/cierre.log"
leanchecker -v OAI.SetTheory.PartitionConsistency Erdos1176 Puente Positiva Interfaz Conjunta
(
  cd "$work"
  export LEAN_PATH="$PWD:$lp"
  cp "$checks"/{Independent,Semantica,Esquemas,Interna,Testigo,PrefixTests,Obstruccion,Audit,Transfer,Palette}.lean .
  cp "$checks"/c3/*.lean .
  modules=(Independent Semantica Esquemas Interna Testigo PrefixTests Obstruccion Audit Transfer Palette Especificacion Calculo SemanticaFinal)
  for n in "${modules[@]}"; do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$n.olean" "$n.lean" 2>&1 | tee "$n.log"
    python3 "$v" axioms "$n" "$n.log"
  done
  leanchecker -v "${modules[@]}"
  python3 "$checks/contrapruebas.py"
)
python3 "$checks/ordenes.py" | cmp - "$checks/ordenes.json"
if [[ "$mode" == --fresh ]]; then
  leanchecker -v --fresh Erdos1176
  leanchecker -v --fresh Conjunta
elif [[ "$mode" == --dual ]]; then
  cp -R "$checks/lean4lean" "$work/lean4lean"
  (unset LEAN_PATH; bash "$work/lean4lean/preparar.sh" Conjunta "${roots[@]}" > "$work/dual-run.log") || { tail -30 "$work/dual-run.log"; exit 1; }
  grep -E '^(BOTH|closure|Lean4Lean added)' "$work/dual-run.log"
  python3 "$checks/contraste.py" "$work/cierre.log" "$work/dual.log" "${roots[@]}"
  python3 -I "$checks/regression.py" "$work"
fi
echo 'Verification passed.'
