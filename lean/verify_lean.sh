#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLCHAIN_BIN="${LEAN4_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin}"
if [[ -d "$TOOLCHAIN_BIN" ]]; then
  export PATH="$TOOLCHAIN_BIN:$PATH"
fi

mkdir -p "$SCRIPT_DIR/build"
cd "$SCRIPT_DIR"
export LEAN_PATH="$SCRIPT_DIR/build"

MODULES=(
  HenselObstruction4x4x4
  DyadicObstruction4x4x4
  SubspaceObstruction4x4x4
)

echo "=== Forbidden-token scan (excluding comments) ==="
python3 - <<'PY' "$SCRIPT_DIR"
import re, sys
from pathlib import Path

root = Path(sys.argv[1])
for mod in ["HenselObstruction4x4x4", "DyadicObstruction4x4x4", "SubspaceObstruction4x4x4"]:
    text = (root / f"{mod}.lean").read_text()
    # Strip block comments /- ... -/ and line comments -- ...
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--.*", " ", text)
    hits = re.findall(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)\b", text)
    if hits:
        print(f"FORBIDDEN_TOKEN_FOUND in {mod}.lean: {hits}")
        sys.exit(1)
    print(f"OK clean (code): {mod}.lean")
PY

echo "=== Compile & leanchecker -v ==="
for mod in "${MODULES[@]}"; do
  echo "--- Building ${mod} ---"
  lean -o "build/${mod}.olean" "${mod}.lean"
  echo "--- Checking ${mod} with leanchecker -v ---"
  leanchecker -v "$mod"
done

echo "LEAN_ALL_PASS modules=3"
