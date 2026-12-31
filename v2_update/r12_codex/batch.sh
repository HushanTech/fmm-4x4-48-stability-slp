#!/usr/bin/env bash
# Launch only from run.sh after the baseline. Keep stdout as candidate graphs.
set -euo pipefail
cd "$(dirname "$0")"
solver="$1"
shift
g++ -std=c++17 -march=native -O3 "$solver.cpp" -o "work/$solver"
pids=()
out=()
logs=()
if (($#>4)); then echo 'too many search jobs' >&2; exit 1; fi
for item in "$@"; do
    IFS=: read -r seed src rounds secs <<< "$item"
    f="work/${solver}_${seed}"
    "work/$solver" "$seed" "$rounds" "$secs" <"$src" >"$f.out" 2>"$f.log" &
    pids+=("$!")
    out+=("$f.out")
    logs+=("$f.log")
done
status=0
for pid in "${pids[@]}"; do
    if wait "$pid"; then echo "$pid completed"; else status=1; fi
done
if ((status)); then tail -n 3 "${logs[@]}"; exit 1; fi
grep 'final ' "${logs[@]}"
if grep -Eq '^NEW (30[0-9]|31[0-4]|2[0-9][0-9])$' "${out[@]}"; then
    bash sign.sh "${out[@]}"
fi
