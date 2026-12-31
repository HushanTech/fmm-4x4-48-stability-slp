#!/usr/bin/env bash
set -euo pipefail
python3 -B r12_codex/frame.py
python3 -B r12_codex/construct.py
python3 -B verify.py --field Q r12_codex/dyadic.json
