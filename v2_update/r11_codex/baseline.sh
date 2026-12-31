#!/usr/bin/env bash
set -euo pipefail
python3 -B r11_codex/freeze.py
python3 -B verify.py --self-test
python3 -B verify.py --field Z r10_codex/tensor_Z.json
python3 -B r01/track_d_sat_cse/verify_slp.py --field Z r10_codex/slp_Z.json
python3 -B r02/track_c_lp_postcse/verify_factored_slp.py --field Q r10_codex/factored_202_174.json
python3 -B r02/track_c_lp_postcse/verify_factored_slp.py --field Q r06/track_2_slp_frontier/r06_4x4x4_r48_Q_d16_factored_slp.json
