#!/usr/bin/env bash
set -euo pipefail
cd r10_codex
"${SAT_PY:-$HOME/Develop/research/schur6/.venv/bin/python}" -B flowcut.py | tee work/flow.log
python3 -B test4.py
cd work
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
time timeout 80 lean -j1 -s32768 Draft.lean >draft.log
head -3 draft.log
