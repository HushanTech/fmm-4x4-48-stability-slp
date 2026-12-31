#!/usr/bin/env bash
set -euo pipefail
names=(dyadic)
if test -e r12_codex/compact.json; then names+=(compact); fi
python3 -B r12_codex/lean_gamma.py "${names[@]}"
python3 -B r12_codex/audit.py
