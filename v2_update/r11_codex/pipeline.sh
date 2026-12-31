#!/usr/bin/env bash
set -euo pipefail
bash r11_codex/initial.sh
bash r11_codex/second.sh
bash r11_codex/wrun.sh
if [[ -e r11_codex/slp_Z.json ]] || compgen -G 'r11_codex/factored_*.json' >/dev/null; then
  python3 -B r11_codex/audit.py
else
  echo "Search completed without an improvement"
fi
