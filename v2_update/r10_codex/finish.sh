#!/usr/bin/env bash
set -euo pipefail
cd r10_codex
shopt -s nullglob
args=()
best=204
for f in work/best_*.json; do
    rest=${f##*_}
    residual=${rest%.json}
    if ((residual<best)); then
        best=$residual
        args+=("${f##*/}")
    fi
done
test -s slp_Z.json
python3 -B prepare.py "${args[@]}"
cd ..
python3 -B r10_codex/audit.py
