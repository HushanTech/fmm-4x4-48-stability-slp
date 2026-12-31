#!/usr/bin/env bash
set -euo pipefail
cd r11_codex
g++ -std=c++17 -O3 -march=native bridge.cpp -o work/bridge
pids=()
for seed in 311 312 313 314; do
  src=work/start
  if [[ -e work/best && $seed != 311 ]]; then src=work/best; fi
  work/bridge "$seed" 170 74 <"$src" >"work/b$seed.out" 2>"work/b$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
grep 'final' work/b*.log
if grep -q '^NEW ' work/b*.out work/q*.out; then
  candidates=(work/q*.out work/b*.out)
  cd ..
  bash r11_codex/sign.sh "${candidates[@]}"
fi
