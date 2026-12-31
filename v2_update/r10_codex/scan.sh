#!/usr/bin/env bash
# Rebuild only the ranked SAT search and the feasible cuts.
set -euo pipefail
cd r10_codex
"${SAT_PY:-$HOME/Develop/research/schur6/.venv/bin/python}" -B sweep.py >work/sweep.log
"${SAT_PY:-$HOME/Develop/research/schur6/.venv/bin/python}" -B flowcut.py | tee work/flow.log
python3 -B test4.py
