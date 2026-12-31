#!/usr/bin/env bash
set -euo pipefail
cd r10_codex
"${SAT_PY:-$HOME/Develop/research/schur6/.venv/bin/python}" -B build.py work/shear.out "$@"
python3 -B prepare.py
python3 -B ../verify.py --field Z tensor_Z.json
python3 -B ../r01/track_d_sat_cse/verify_slp.py --field Z slp_Z.json
