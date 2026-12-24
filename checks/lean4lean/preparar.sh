#!/bin/bash
# Optional checker, independent of the Lake project under review.
set -euo pipefail
cd "$(dirname "$0")"
rev="$(cat checker.rev)"
test "$rev" = 0985461090fdbfc0d69aaf3454bbf9fc25679431
test ! -e l4l
if [[ -n "${LEAN4LEAN_ARCHIVE:-}" ]]; then
  cp "$LEAN4LEAN_ARCHIVE" codigo.tar.gz
else
  curl -fsS --proto '=https' "https://codeload.github.com/digama0/lean4lean/tar.gz/$rev" -o codigo.tar.gz
fi
python3 - <<'PY'
import hashlib,pathlib
if hashlib.sha256(pathlib.Path("codigo.tar.gz").read_bytes()).hexdigest() != "683b446613497752d15b9f99731306d4e5ed9fb427e0c9c763a5ae787a771423":
 raise SystemExit("Lean4Lean archive mismatch")
PY
mkdir l4l
tar -xzf codigo.tar.gz --strip-components=1 -C l4l
mkdir -p l4l/.lake/packages
cp -R "$PROJECT_LEAN/.lake/packages/batteries" l4l/.lake/packages/
test "$(git -C l4l/.lake/packages/batteries rev-parse HEAD)" = f2effa3d803fda822b1f97b806c47cf2adfbcbc2
bash ejecutar.sh "$@"
