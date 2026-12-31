#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Independent objectives. If the basis scan fails, keep the SLP branch live
# and retry the failed step once after the bounded search.
failed=0
if bash r12_codex/derive.sh; then
    echo 'Dyadic tensor constructed'
    python3 -B r12_codex/probe.py >r12_codex/work/probe.log 2>&1 &
    probe=$!
else
    failed=$?
    echo "Basis stage failed, exit $failed" >&2
fi
python3 -B r12_codex/build.py init
bash r12_codex/batch.sh pilot 671:../r10_codex/work/start:220:54 672:../r10_codex/work/start:220:54 673:../r11_codex/work/start:220:54 674:work/start:220:54
if [[ -n ${probe:-} ]]; then
    if wait "$probe"; then echo 'Lean probe passed'
    else
        echo "Lean probe failed, exit $?, full replay must pass" >&2
        head -c 500 r12_codex/work/probe.log >&2
    fi
fi
if ! test -e r12_codex/slp_Z.json; then
    bash r12_codex/batch.sh jump 831:../r10_codex/work/start:180:52 832:../r10_codex/work/start:180:52 833:../r11_codex/work/start:180:52 834:work/start:180:52
fi
if ((failed)); then bash r12_codex/derive.sh; fi
bash r12_codex/finish.sh
