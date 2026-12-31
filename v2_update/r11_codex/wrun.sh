#!/usr/bin/env bash
set -euo pipefail
cd r11_codex
sat="${SAT_PY:-$HOME/Develop/research/schur6/.venv/bin/python}"
"$sat" -B wbuild.py init
g++ -std=c++17 -O3 -march=native wcut.cpp -o work/wcut
pids=()
for seed in 401 402 403; do
  work/wcut "$seed" 35 <work/w.in >"work/w$seed.out" 2>"work/w$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
tail -n 1 work/w4*.log
"$sat" -B wbuild.py finish
if [[ -f explore.sh && ! -f slp_Z.json ]]; then
  cd ..
  bash r11_codex/explore.sh
fi
