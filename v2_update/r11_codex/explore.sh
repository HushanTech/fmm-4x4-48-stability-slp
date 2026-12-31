#!/usr/bin/env bash
set -euo pipefail
cd r11_codex
pids=()
for seed in 510 511 512 513; do
  work/bridge "$seed" 330 84 <../r10_codex/work/start >"work/g$seed.out" 2>"work/g$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
grep 'final' work/g*.log
if grep -qE '^NEW 3(0.|1[0-5])$|^NEW 2' work/g*.out; then
  candidates=(work/g*.out)
  cd ..
  bash r11_codex/sign.sh "${candidates[@]}"
  cd r11_codex
fi
if [[ -f stars.sh ]]; then cd ..; bash r11_codex/stars.sh; fi
