#!/usr/bin/env bash
set -euo pipefail
cd r10_codex
sed '/^int main/,$d' ../r07_pi/slp_flip.cpp >work/pool.hpp
g++ -march=native -O3 -std=c++17 tunnel.cpp -o work/tunnel
pids=()
for seed in 110 111 112; do
  work/tunnel "$seed" 57 <work/start >"work/q$seed.out" 2>"work/q$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
grep 'final' work/q*.log
cd ..
bash r10_codex/sign.sh work/q110.out work/q111.out work/q112.out
