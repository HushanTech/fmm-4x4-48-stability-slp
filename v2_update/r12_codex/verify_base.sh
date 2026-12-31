#!/usr/bin/env bash
set -euo pipefail
python3 -B r12_codex/freeze.py
python3 -B verify.py --self-test
python3 -B verify.py --field Z r11_codex/tensor_Z.json
python3 -B r01/track_d_sat_cse/verify_slp.py --field Z r11_codex/slp_Z.json
python3 -B r02/track_c_lp_postcse/verify_factored_slp.py --field Q r10_codex/factored_202_174.json
python3 -B r02/track_c_lp_postcse/verify_factored_slp.py --field Q r06/track_2_slp_frontier/r06_4x4x4_r48_Q_d16_factored_slp.json
python3 -B verify.py --field Q r06/track_1a_gpu_homotopy_stability/r06_4x4x4_r48_gamma_120_dyadic_lcm4_Q.json
