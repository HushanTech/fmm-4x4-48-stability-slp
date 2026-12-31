#!/usr/bin/env bash
set -euo pipefail
cd r11_codex
python3 -B seeds.py
g++ -std=c++17 -march=native -O3 stars.cpp -o work/stars
pids=()
for seed in 610 611 612 613; do
  case "$seed" in
    610) src=work/start110; if [[ -s work/best ]]; then src=work/best; fi ;;
    611) src=work/start ;;
    612) src=work/start112 ;;
    613) src=../r10_codex/work/start ;;
  esac
  work/stars "$seed" 87 <"$src" >"work/s$seed.out" 2>"work/s$seed.log" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  if wait "$pid"; then echo "finished $pid"; else failed=1; fi
done
if ((failed)); then exit 1; fi
grep 'final' work/s6*.log
if grep -qE '^NEW 3(0.|1[0-5])$|^NEW 2' work/s6*.out work/g5*.out; then
  candidates=(work/s6*.out work/g5*.out)
  cd ..
  bash r11_codex/sign.sh "${candidates[@]}"
fi
