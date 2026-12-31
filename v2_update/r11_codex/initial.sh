#!/usr/bin/env bash
set -euo pipefail
bash r11_codex/baseline.sh | tee r11_codex/work/baseline.log
cd r11_codex
python3 -B build.py init
g++ -march=native -O3 -std=c++17 initial.cpp -o work/initial
pids=()
for seed in 220 221 222 223; do
  work/initial "$seed" 75 <work/start >"work/q$seed.out" 2>"work/q$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
grep 'final' work/q*.log
if grep -q '^NEW ' work/q*.out; then
  candidates=(work/q*.out)
  cd ..
  bash r11_codex/sign.sh "${candidates[@]}"
fi
