#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
cp Dual.lean l4l/Dual.lean
if ! grep -q '^name = "dual"' l4l/lakefile.toml; then
cat >> l4l/lakefile.toml <<'EOT'

[[lean_exe]]
name = "dual"
root = "Dual"
supportInterpreter = true
EOT
fi
(cd l4l && nice -n 10 lake build dual)
(cd l4l && lake env lean --run ../Control.lean)
base="$PWD"
cd "$PROJECT_LEAN"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 10 "$base/l4l/.lake/build/bin/dual" "$@" | tee "$base/../dual.log"
